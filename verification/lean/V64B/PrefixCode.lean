import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Set.Image
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Prefix codes, longest-prefix match and predecessor
(v64 `explorer_notes/literature.md`, Lemmas A, A', B and C (ii); report `v64_rsuh_t_report.md` §5, §8)

Universe: `W`-bit words `x < 2 ^ W`, as natural numbers. A prefix (codeword) is a pair
`c = (value, length) : Pfx` with `length ≤ W`; it denotes the dyadic interval
`[lo W c, hi W c]`, `lo W c = value * 2 ^ (W - length)` (the zero-padded `W`-bit word, the left
endpoint `a_p`) and `hi W c = (value + 1) * 2 ^ (W - length) - 1` (`b_p`). `Matches W c x` says
that `x` has the prefix `c` (`x / 2 ^ (W - length) = value`), `IsPrefix c d` that the string `c`
is a prefix of the string `d`, `PrefixFree P` that no element of `P` is a proper prefix of another.
`LPMAns W P x r` and `PredAns W P x r` specify a correct longest-prefix-match answer and a correct
non-strict predecessor answer among the zero-padded codewords (`r : Option Pfx`; the predecessor
oracle returns the codeword, i.e. the identity/rank of the endpoint, as the skeptics required).

WHAT IS PROVED
* Fact 0: `matches_iff` (`x` has prefix `p` iff `x ∈ I(p)`), `interval_subset_of_isPrefix`,
  `isPrefix_of_interval_subset`, `nested_or_disjoint`, `disjoint_of_prefixFree`, `match_unique`,
  `lo_injOn`.
* Lemma A: `lemmaA_statement` (the statement of the note), `lemmaA_none`, `lemmaA` (algorithmic
  form: LPM = `lpmOfPred` of any predecessor answer, one comparison `x ≤ b_p`), `lemmaA_words`
  (in terms of the set of zero-padded words), `exists_predAns`. Skeptic fix on prefix lengths:
  `len_from_two_words`.
* Lemma A' (LPM from one predecessor query among at most `2m + 1` boundaries):
  `card_boundaries_le`, `exists_boundary_pred`, `lemmaA'_matches`, `lemmaA'`, `lemmaA'_table`.
* Lemma B (predecessor from one LPM query against at most `2m` prefixes): `card_PY_le`
  (`|P_Y| ≤ 2m` for `m ≥ 1`), `exists_lpm_PY`, `lemmaB` (the predecessor equals the output
  `predOfLPM` of the query algorithm: one comparison with a stored key), and the details of the
  note's query: `child_eq`, `belowSet_eq` ("the key before `min C`"),
  `cset_empty_only_at_sentinel`, `belowSet_sentinel`.
  Lemma A' and Lemma B together are the two directions of the equivalence "up to a factor 2".
* Lemma C (ii): `lemmaC_div`, `lemmaC` (abstract: from (H1), (H2) the unit prefixes form a
  prefix-free code with one codeword per unit and every key has exactly one of them as a prefix),
  `IsUnitCode.decode` (C + A), and `RS.lemmaC_RS`, `RS.lemmaC_RS_decode`: the same for every
  RS-type key set in the shift layout of `V63B/TailValidity.lean` (RSUH-T and RSUH included),
  where (H1), (H2) are proved from the layout (`RS.RS_H1`, `RS.RS_H2`).

NOT FORMALIZED: the cost model (word-RAM / cell-probe time and the `O(m)` words of space), hence
the Corollary "transfer of bounds"; the sweep that builds the table of Lemma A'; the index
representation `lo(v), hi(v), split(v)` of Lemma B (the stored values are given as functions of
the child prefix); Lemma C (i) (`d(x) = W - T(x)`) and the count `m = n / 2 ^ mu`; everything
probabilistic.
-/

namespace V64B.PrefixCode

/-- A prefix / codeword: `(value, length)`. -/
abbrev Pfx := ℕ × ℕ

theorem div_eq_iff_bounds {x k p : ℕ} (hk : 0 < k) : x / k = p ↔ p * k ≤ x ∧ x < (p + 1) * k := by
  rw [← Nat.le_div_iff_mul_le hk, ← Nat.div_lt_iff_lt_mul hk]
  omega

theorem div_pow_div_pow (x a b : ℕ) : x / 2 ^ a / 2 ^ b = x / 2 ^ (a + b) := by
  rw [Nat.div_div_eq_div_mul, ← pow_add]

/-- If `z ≤ x ≤ z'` and `z`, `z'` have the same quotient by `k`, so has `x`. -/
theorem div_eq_of_between {z x z' k : ℕ} (h1 : z ≤ x) (h2 : x ≤ z') (h : z / k = z' / k) :
    x / k = z / k := by
  have a := Nat.div_le_div_right (c := k) h1
  have b := Nat.div_le_div_right (c := k) h2
  omega

section Basic

variable (W : ℕ)

/-- Left endpoint `a_p` of the dyadic interval: the zero-padded `W`-bit word. -/
def lo (c : Pfx) : ℕ := c.1 * 2 ^ (W - c.2)

/-- Right endpoint `b_p` of the dyadic interval. -/
def hi (c : Pfx) : ℕ := (c.1 + 1) * 2 ^ (W - c.2) - 1

/-- The `W`-bit word `x` has the prefix `c`. -/
def Matches (c : Pfx) (x : ℕ) : Prop := x / 2 ^ (W - c.2) = c.1

instance (c : Pfx) : DecidablePred (Matches W c) := fun x =>
  inferInstanceAs (Decidable (x / 2 ^ (W - c.2) = c.1))

/-- The bit string `c` is a prefix of the bit string `d`. -/
def IsPrefix (c d : Pfx) : Prop := c.2 ≤ d.2 ∧ d.1 / 2 ^ (d.2 - c.2) = c.1

/-- No element is a proper prefix of another. -/
def PrefixFree (P : Set Pfx) : Prop := ∀ c ∈ P, ∀ d ∈ P, IsPrefix c d → c = d

/-! ## Fact 0: dyadic intervals -/

/-- `x` has prefix `p` iff `x ∈ I(p) = [a_p, b_p]`. -/
theorem matches_iff (c : Pfx) (x : ℕ) : Matches W c x ↔ lo W c ≤ x ∧ x ≤ hi W c := by
  unfold Matches lo hi
  rw [div_eq_iff_bounds (Nat.two_pow_pos _)]
  have h : 0 < (c.1 + 1) * 2 ^ (W - c.2) := Nat.mul_pos (Nat.succ_pos _) (Nat.two_pow_pos _)
  generalize (c.1 + 1) * 2 ^ (W - c.2) = B at *
  generalize c.1 * 2 ^ (W - c.2) = A at *
  omega

theorem matches_lo (c : Pfx) : Matches W c (lo W c) := by
  unfold Matches lo
  exact Nat.mul_div_cancel _ (Nat.two_pow_pos _)

theorem lo_le_hi (c : Pfx) : lo W c ≤ hi W c :=
  ((matches_iff W c _).1 (matches_lo W c)).2

theorem matches_hi (c : Pfx) : Matches W c (hi W c) :=
  (matches_iff W c _).2 ⟨lo_le_hi W c, le_rfl⟩

/-- A valid prefix (`length ≤ W`, `value < 2 ^ length`) has its interval inside `[0, 2 ^ W)`. -/
theorem hi_lt (c : Pfx) (h1 : c.2 ≤ W) (h2 : c.1 < 2 ^ c.2) : hi W c < 2 ^ W := by
  unfold hi
  have e : 2 ^ W = 2 ^ c.2 * 2 ^ (W - c.2) := by rw [← pow_add]; congr 1; omega
  have h3 : (c.1 + 1) * 2 ^ (W - c.2) ≤ 2 ^ c.2 * 2 ^ (W - c.2) := Nat.mul_le_mul_right _ h2
  have h4 : 0 < (c.1 + 1) * 2 ^ (W - c.2) := Nat.mul_pos (Nat.succ_pos _) (Nat.two_pow_pos _)
  omega

variable {W}

/-- If `c` is a prefix of `d`, every word with prefix `d` has prefix `c`. -/
theorem Matches.of_isPrefix {c d : Pfx} {x : ℕ} (h : IsPrefix c d) (hd : d.2 ≤ W)
    (hm : Matches W d x) : Matches W c x := by
  obtain ⟨h1, h2⟩ := h
  have e : W - c.2 = (W - d.2) + (d.2 - c.2) := by omega
  show x / 2 ^ (W - c.2) = c.1
  rw [e, ← div_pow_div_pow, show x / 2 ^ (W - d.2) = d.1 from hm, h2]

/-- Two prefixes of the same word are comparable: the shorter is a prefix of the longer. -/
theorem isPrefix_of_matches {c d : Pfx} {x : ℕ} (hcd : c.2 ≤ d.2) (hd : d.2 ≤ W)
    (hc : Matches W c x) (hd' : Matches W d x) : IsPrefix c d := by
  refine ⟨hcd, ?_⟩
  have e : W - c.2 = (W - d.2) + (d.2 - c.2) := by omega
  have hc' : x / 2 ^ (W - c.2) = c.1 := hc
  rw [e, ← div_pow_div_pow, show x / 2 ^ (W - d.2) = d.1 from hd'] at hc'
  exact hc'

/-- Fact 0, containment: if `p` is a prefix of `q` then `I(p)` contains `I(q)`. -/
theorem interval_subset_of_isPrefix {c d : Pfx} (h : IsPrefix c d) (hd : d.2 ≤ W) :
    lo W c ≤ lo W d ∧ hi W d ≤ hi W c :=
  ⟨((matches_iff W c _).1 (Matches.of_isPrefix h hd (matches_lo W d))).1,
    ((matches_iff W c _).1 (Matches.of_isPrefix h hd (matches_hi W d))).2⟩

/-- Fact 0, converse: if `I(p)` contains `I(q)` and `|p| ≤ |q|`, then `p` is a prefix of `q`. -/
theorem isPrefix_of_interval_subset {c d : Pfx} (hcd : c.2 ≤ d.2) (hd : d.2 ≤ W)
    (h : lo W c ≤ lo W d ∧ hi W d ≤ hi W c) : IsPrefix c d := by
  have := lo_le_hi W d
  exact isPrefix_of_matches hcd hd ((matches_iff W c _).2 ⟨h.1, by omega⟩) (matches_lo W d)

/-- Fact 0: two dyadic intervals are nested or disjoint. -/
theorem nested_or_disjoint {c d : Pfx} (hcd : c.2 ≤ d.2) (hd : d.2 ≤ W) :
    IsPrefix c d ∨ hi W d < lo W c ∨ hi W c < lo W d := by
  by_cases hp : IsPrefix c d
  · exact Or.inl hp
  right
  have key : ∀ x, Matches W d x → ¬ Matches W c x :=
    fun x hdx hcx => hp (isPrefix_of_matches hcd hd hcx hdx)
  have h1 := key _ (matches_lo W d)
  have h2 : ¬ Matches W d (lo W c) := fun h => key _ h (matches_lo W c)
  rw [matches_iff] at h1 h2
  have h3 := lo_le_hi W c
  have h4 := lo_le_hi W d
  omega

/-- In a prefix-free set the intervals are pairwise disjoint. -/
theorem disjoint_of_prefixFree {P : Set Pfx} (hV : ∀ c ∈ P, c.2 ≤ W) (hP : PrefixFree P)
    {c d : Pfx} (hc : c ∈ P) (hd : d ∈ P) (hne : c ≠ d) :
    hi W d < lo W c ∨ hi W c < lo W d := by
  rcases le_total c.2 d.2 with h | h
  · rcases nested_or_disjoint h (hV d hd) with h' | h'
    · exact absurd (hP c hc d hd h') hne
    · exact h'
  · rcases nested_or_disjoint h (hV c hc) with h' | h'
    · exact absurd (hP d hd c hc h').symm hne
    · exact h'.symm

/-- In a prefix-free set a word has at most one prefix. -/
theorem match_unique {P : Set Pfx} (hV : ∀ c ∈ P, c.2 ≤ W) (hP : PrefixFree P) {c d : Pfx}
    (hc : c ∈ P) (hd : d ∈ P) {x : ℕ} (hcx : Matches W c x) (hdx : Matches W d x) : c = d := by
  rcases le_total c.2 d.2 with h | h
  · exact hP c hc d hd (isPrefix_of_matches h (hV d hd) hcx hdx)
  · exact (hP d hd c hc (isPrefix_of_matches h (hV c hc) hdx hcx)).symm

/-- In a prefix-free set the zero-padded words are distinct. -/
theorem lo_injOn {P : Set Pfx} (hV : ∀ c ∈ P, c.2 ≤ W) (hP : PrefixFree P) :
    Set.InjOn (lo W) P := by
  intro c hc d hd h
  exact match_unique hV hP hc hd (matches_lo W c) (h ▸ matches_lo W d)

/-! ## Specifications of the two queries -/

variable (W)

/-- Specification of a longest-prefix-match answer for the query `x` against `P`. -/
def LPMAns (P : Set Pfx) (x : ℕ) : Option Pfx → Prop
  | none => ∀ d ∈ P, ¬ Matches W d x
  | some c => c ∈ P ∧ Matches W c x ∧ ∀ d ∈ P, Matches W d x → d.2 ≤ c.2

/-- Specification of a non-strict predecessor answer among the zero-padded codewords
(the answer is the codeword itself, i.e. the oracle returns the identity/rank of the endpoint). -/
def PredAns (P : Set Pfx) (x : ℕ) : Option Pfx → Prop
  | none => ∀ d ∈ P, ¬ lo W d ≤ x
  | some c => c ∈ P ∧ lo W c ≤ x ∧ ∀ d ∈ P, lo W d ≤ x → lo W d ≤ lo W c

variable {W}

/-- The longest-prefix-match answer is unique. -/
theorem LPMAns_unique {P : Set Pfx} {x : ℕ} {r r' : Option Pfx} (h : LPMAns W P x r)
    (h' : LPMAns W P x r') : r = r' := by
  cases r with
  | none =>
    cases r' with
    | none => rfl
    | some c' => exact absurd h'.2.1 (h c' h'.1)
  | some c =>
    cases r' with
    | none => exact absurd h.2.1 (h' c h.1)
    | some c' =>
      obtain ⟨h1, h2, h3⟩ := h
      obtain ⟨h1', h2', h3'⟩ := h'
      have e : c.2 = c'.2 := le_antisymm (h3' c h1 h2) (h3 c' h1' h2')
      have h4 : x / 2 ^ (W - c.2) = c.1 := h2
      have h5 : x / 2 ^ (W - c'.2) = c'.1 := h2'
      rw [← e, h4] at h5
      rw [Prod.ext h5 e]

/-- A predecessor answer exists for a finite set. -/
theorem exists_predAns (P : Finset Pfx) (x : ℕ) : ∃ r, PredAns W (↑P : Set Pfx) x r := by
  by_cases h : (P.filter (fun c => lo W c ≤ x)).Nonempty
  · obtain ⟨c, hc, hmax⟩ := Finset.exists_max_image _ (lo W) h
    rw [Finset.mem_filter] at hc
    exact ⟨some c, hc.1, hc.2, fun d hd hdx => hmax d (Finset.mem_filter.2 ⟨hd, hdx⟩)⟩
  · refine ⟨none, fun d hd hdx => h ⟨d, Finset.mem_filter.2 ⟨hd, hdx⟩⟩⟩

/-! ## Lemma A: prefix-free LPM = one predecessor query + one comparison -/

variable (W)

/-- The query algorithm of Lemma A: one comparison `x ≤ b_p` after the predecessor query. -/
def lpmOfPred (x : ℕ) : Option Pfx → Option Pfx
  | none => none
  | some c => if x ≤ hi W c then some c else none

variable {W}

/-- Core of Lemma A: if `c` is the predecessor codeword of `x`, every codeword of the prefix-free
set that is a prefix of `x` equals `c`. -/
theorem lemmaA_key {P : Set Pfx} (hV : ∀ c ∈ P, c.2 ≤ W) (hP : PrefixFree P) {x : ℕ} {c : Pfx}
    (hc : PredAns W P x (some c)) {d : Pfx} (hd : d ∈ P) (hdx : Matches W d x) : d = c := by
  obtain ⟨hcP, hcx, hmax⟩ := hc
  have h1 := (matches_iff W d x).1 hdx
  have h2 := hmax d hd h1.1
  exact match_unique hV hP hd hcP ((matches_iff W d _).2 ⟨h2, by omega⟩) (matches_lo W c)

/-- **Lemma A** (as stated in the note). Let `P` be prefix-free and `c` the codeword whose
zero-padded word is the non-strict predecessor of `x`. Then `x` has a prefix in `P` iff
`x ≤ b_c`, and then `c` is that prefix, and it is the only one. -/
theorem lemmaA_statement {P : Set Pfx} (hV : ∀ c ∈ P, c.2 ≤ W) (hP : PrefixFree P) {x : ℕ}
    {c : Pfx} (hc : PredAns W P x (some c)) :
    ((∃ d ∈ P, Matches W d x) ↔ x ≤ hi W c) ∧ (x ≤ hi W c → Matches W c x) ∧
      ∀ d ∈ P, Matches W d x → d = c := by
  have key := fun d hd hdx => lemmaA_key hV hP hc (d := d) hd hdx
  have hin : x ≤ hi W c → Matches W c x := fun h => (matches_iff W c x).2 ⟨hc.2.1, h⟩
  refine ⟨⟨?_, fun h => ⟨c, hc.1, hin h⟩⟩, hin, key⟩
  rintro ⟨d, hd, hdx⟩
  have := key d hd hdx
  subst this
  exact ((matches_iff W d x).1 hdx).2

/-- Lemma A, no predecessor: if no zero-padded codeword is `≤ x`, then `x` has no prefix in `P`
(no hypothesis on `P` is needed here). -/
theorem lemmaA_none {P : Set Pfx} {x : ℕ} (h : PredAns W P x none) : LPMAns W P x none :=
  fun d hd hm => h d hd ((matches_iff W d x).1 hm).1

/-- **Lemma A**, algorithmic form: for a prefix-free set, the longest-prefix match of `x` is
obtained from any correct non-strict predecessor answer by one comparison. -/
theorem lemmaA {P : Set Pfx} (hV : ∀ c ∈ P, c.2 ≤ W) (hP : PrefixFree P) {x : ℕ}
    {r : Option Pfx} (hr : PredAns W P x r) : LPMAns W P x (lpmOfPred W x r) := by
  cases r with
  | none => exact lemmaA_none hr
  | some c =>
    have key := fun d hd hdx => lemmaA_key hV hP hr (d := d) hd hdx
    obtain ⟨hcP, hcx, -⟩ := hr
    simp only [lpmOfPred]
    split_ifs with h
    · exact ⟨hcP, (matches_iff W c x).2 ⟨hcx, h⟩, fun d hd hm => by rw [key d hd hm]⟩
    · intro d hd hm
      have := key d hd hm
      subst this
      exact h ((matches_iff W d x).1 hm).2

/-- **Lemma A** on the zero-padded words themselves: if `a` is the largest element `≤ x` of the
set `A = {a_p : p ∈ P}`, then `a` identifies a unique codeword `c` of `P`, and the
longest-prefix match of `x` is `c` if `x ≤ b_c` and nothing otherwise. -/
theorem lemmaA_words {P : Set Pfx} (hV : ∀ c ∈ P, c.2 ≤ W) (hP : PrefixFree P) {x a : ℕ}
    (ha : a ∈ lo W '' P) (hax : a ≤ x) (hmax : ∀ b ∈ lo W '' P, b ≤ x → b ≤ a) :
    ∃ c, (c ∈ P ∧ lo W c = a) ∧ (∀ c' ∈ P, lo W c' = a → c' = c) ∧
      LPMAns W P x (if x ≤ hi W c then some c else none) := by
  obtain ⟨c, hcP, rfl⟩ := ha
  refine ⟨c, ⟨hcP, rfl⟩, fun c' hc' h => lo_injOn hV hP hc' hcP h, ?_⟩
  have hr : PredAns W P x (some c) :=
    ⟨hcP, hax, fun d hd hdx => hmax _ ⟨d, hd, rfl⟩ hdx⟩
  exact lemmaA hV hP hr

/-! ## Lemma A' (Lampson-Srinivasan-Varghese): a general LPM is one predecessor query among
at most `2m + 1` boundaries -/

variable (W)

/-- The boundaries `{0} ∪ {a_p} ∪ {b_p + 1 : b_p + 1 < 2 ^ W}`. -/
def boundaries (P : Finset Pfx) : Finset ℕ :=
  insert 0 (P.image (lo W) ∪ (P.image fun c => hi W c + 1).filter (· < 2 ^ W))

theorem card_boundaries_le (P : Finset Pfx) : (boundaries W P).card ≤ 2 * P.card + 1 := by
  have h1 := Finset.card_insert_le 0
    (P.image (lo W) ∪ (P.image fun c => hi W c + 1).filter (· < 2 ^ W))
  have h2 := Finset.card_union_le (P.image (lo W))
    ((P.image fun c => hi W c + 1).filter (· < 2 ^ W))
  have h3 : (P.image (lo W)).card ≤ P.card := Finset.card_image_le
  have h4 : ((P.image fun c => hi W c + 1).filter (· < 2 ^ W)).card ≤ P.card :=
    (Finset.card_filter_le _ _).trans Finset.card_image_le
  unfold boundaries
  omega

variable {W}

/-- The predecessor boundary of every query exists (`0` is a boundary). -/
theorem exists_boundary_pred (P : Finset Pfx) (x : ℕ) :
    ∃ β ∈ boundaries W P, β ≤ x ∧ ∀ b ∈ boundaries W P, b ≤ x → b ≤ β := by
  have hne : ((boundaries W P).filter (· ≤ x)).Nonempty :=
    ⟨0, Finset.mem_filter.2 ⟨Finset.mem_insert_self _ _, Nat.zero_le _⟩⟩
  have hm := Finset.max'_mem _ hne
  rw [Finset.mem_filter] at hm
  exact ⟨_, hm.1, hm.2, fun b hb hbx => Finset.le_max' _ b (Finset.mem_filter.2 ⟨hb, hbx⟩)⟩

/-- The set of prefixes of `x` in `P` is constant on each elementary interval. -/
theorem lemmaA'_matches {P : Finset Pfx} {x β : ℕ} (hx : x < 2 ^ W) (hβx : β ≤ x)
    (hmax : ∀ b ∈ boundaries W P, b ≤ x → b ≤ β) {c : Pfx} (hc : c ∈ P) :
    Matches W c x ↔ Matches W c β := by
  rw [matches_iff, matches_iff]
  have h1 : lo W c ∈ boundaries W P :=
    Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hc))
  have h2 : hi W c + 1 < 2 ^ W → hi W c + 1 ∈ boundaries W P := fun h =>
    Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem (fun c => hi W c + 1) hc, h⟩))
  constructor
  · rintro ⟨h3, h4⟩
    exact ⟨hmax _ h1 h3, by omega⟩
  · rintro ⟨h3, h4⟩
    refine ⟨by omega, ?_⟩
    by_contra h5
    have := hmax _ (h2 (by omega)) (by omega)
    omega

/-- **Lemma A'**: the LPM answer of `x` is the LPM answer of its predecessor boundary. -/
theorem lemmaA' {P : Finset Pfx} {x β : ℕ} (hx : x < 2 ^ W) (hβx : β ≤ x)
    (hmax : ∀ b ∈ boundaries W P, b ≤ x → b ≤ β) (r : Option Pfx) :
    LPMAns W (↑P : Set Pfx) x r ↔ LPMAns W (↑P : Set Pfx) β r := by
  have hm : ∀ c ∈ P, (Matches W c x ↔ Matches W c β) :=
    fun c hc => lemmaA'_matches hx hβx hmax hc
  cases r with
  | none =>
    exact ⟨fun h d hd hdβ => h d hd ((hm d hd).2 hdβ), fun h d hd hdx => h d hd ((hm d hd).1 hdx)⟩
  | some c =>
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, (hm c h1).1 h2, fun d hd hd' => h3 d hd ((hm d hd).2 hd')⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, (hm c h1).2 h2, fun d hd hd' => h3 d hd ((hm d hd).1 hd')⟩

/-- **Lemma A'**, table form: a table `ans` holding the LPM answer of each boundary answers every
query `x < 2 ^ W` by one predecessor search among the at most `2m + 1` boundaries. -/
theorem lemmaA'_table {P : Finset Pfx} {ans : ℕ → Option Pfx}
    (hans : ∀ b ∈ boundaries W P, LPMAns W (↑P : Set Pfx) b (ans b)) {x β : ℕ} (hx : x < 2 ^ W)
    (hβ : β ∈ boundaries W P) (hβx : β ≤ x) (hmax : ∀ b ∈ boundaries W P, b ≤ x → b ≤ β) :
    LPMAns W (↑P : Set Pfx) x (ans β) :=
  (lemmaA' hx hβx hmax _).2 (hans β hβ)

end Basic

/-! ## Lemma B: predecessor among `m` keys is one LPM against at most `2m` prefixes -/

/-- Bit length of `u XOR v`: the number of low bits to drop to make `u` and `v` equal. -/
def bl (u v : ℕ) : ℕ := Nat.size (u ^^^ v)

theorem bl_le_iff (u v j : ℕ) : bl u v ≤ j ↔ u / 2 ^ j = v / 2 ^ j := by
  unfold bl
  rw [Nat.size_le, ← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow,
    ← Nat.xor_eq_zero_iff, ← Nat.shiftRight_xor_distrib, Nat.shiftRight_eq_div_pow,
    Nat.div_eq_zero_iff_lt (Nat.two_pow_pos j)]

theorem div_bl (u v : ℕ) : u / 2 ^ bl u v = v / 2 ^ bl u v := (bl_le_iff u v _).1 le_rfl

section LemmaB

variable (W : ℕ)

/-- Label of the branching node of `u`, `v`: their longest common prefix,
of length `W - bitlen (u XOR v)`. -/
def cp (u v : ℕ) : Pfx := (u / 2 ^ bl u v, W - bl u v)

/-- Pairs of keys adjacent in the sorted order. -/
def adjPairs (Y : Finset ℕ) : Finset (ℕ × ℕ) :=
  (Y ×ˢ Y).filter fun p => p.1 < p.2 ∧ ∀ z ∈ Y, ¬ (p.1 < z ∧ z < p.2)

/-- The prefix set `P_Y`: the empty prefix, the keys (leaves, length `W`) and the labels of the
branching nodes of adjacent pairs. -/
def PY (Y : Finset ℕ) : Finset Pfx :=
  insert (0, 0) (Y.image (fun y => (y, W)) ∪ (adjPairs Y).image fun p => cp W p.1 p.2)

theorem mem_adjPairs {Y : Finset ℕ} {u v : ℕ} :
    (u, v) ∈ adjPairs Y ↔ (u ∈ Y ∧ v ∈ Y) ∧ u < v ∧ ∀ z ∈ Y, ¬ (u < z ∧ z < v) := by
  simp only [adjPairs, Finset.mem_filter, Finset.mem_product]

theorem card_adjPairs_le (Y : Finset ℕ) : (adjPairs Y).card ≤ Y.card - 1 := by
  rcases Y.eq_empty_or_nonempty with rfl | hne
  · simp [adjPairs]
  have hinj : Set.InjOn Prod.fst (↑(adjPairs Y) : Set (ℕ × ℕ)) := by
    rintro ⟨a, b⟩ hp ⟨a', b'⟩ hp' h
    have h : a = a' := h
    subst h
    rw [Finset.mem_coe, mem_adjPairs] at hp hp'
    obtain ⟨⟨-, hb⟩, hab, hnb⟩ := hp
    obtain ⟨⟨-, hb'⟩, hab', hnb'⟩ := hp'
    have h1 := hnb b' hb'
    have h2 := hnb' b hb
    have : b = b' := by omega
    rw [this]
  have hsub : (adjPairs Y).image Prod.fst ⊆ Y.erase (Y.max' hne) := by
    intro a ha
    rw [Finset.mem_image] at ha
    obtain ⟨⟨a', b⟩, hp, rfl⟩ := ha
    rw [mem_adjPairs] at hp
    obtain ⟨⟨ha, hb⟩, hab, -⟩ := hp
    have := Y.le_max' b hb
    exact Finset.mem_erase.2 ⟨by show a' ≠ _; omega, ha⟩
  calc (adjPairs Y).card = ((adjPairs Y).image Prod.fst).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Y.erase (Y.max' hne)).card := Finset.card_le_card hsub
    _ = Y.card - 1 := Finset.card_erase_of_mem (Y.max'_mem hne)

/-- `|P_Y| ≤ 2m` for `m ≥ 1` keys. -/
theorem card_PY_le {Y : Finset ℕ} (hne : Y.Nonempty) : (PY W Y).card ≤ 2 * Y.card := by
  have h1 := Finset.card_insert_le ((0, 0) : Pfx)
    (Y.image (fun y => ((y, W) : Pfx)) ∪ (adjPairs Y).image fun p => cp W p.1 p.2)
  have h2 := Finset.card_union_le (Y.image (fun y => ((y, W) : Pfx)))
    ((adjPairs Y).image fun p => cp W p.1 p.2)
  have h3 : (Y.image (fun y => ((y, W) : Pfx))).card ≤ Y.card := Finset.card_image_le
  have h4 : ((adjPairs Y).image fun p => cp W p.1 p.2).card ≤ (adjPairs Y).card :=
    Finset.card_image_le
  have h5 := card_adjPairs_le Y
  have h6 := hne.card_pos
  unfold PY
  omega

/-- For `m = 0` the set `P_Y` is the empty prefix alone (so the bound `2m` fails there). -/
theorem PY_empty : PY W ∅ = {((0, 0) : Pfx)} := by
  simp [PY, adjPairs]

theorem mem_PY {Y : Finset ℕ} {c : Pfx} :
    c ∈ PY W Y ↔ c = (0, 0) ∨ (∃ y ∈ Y, (y, W) = c) ∨ ∃ u v, (u, v) ∈ adjPairs Y ∧ cp W u v = c := by
  simp only [PY, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Prod.exists]

theorem len_le_of_mem_PY {Y : Finset ℕ} {c : Pfx} (hc : c ∈ PY W Y) : c.2 ≤ W := by
  rw [mem_PY] at hc
  rcases hc with rfl | ⟨y, -, rfl⟩ | ⟨u, v, -, rfl⟩
  · exact Nat.zero_le _
  · exact le_rfl
  · exact Nat.sub_le _ _

theorem bl_le_W {u v : ℕ} (hu : u < 2 ^ W) (hv : v < 2 ^ W) : bl u v ≤ W := by
  rw [bl_le_iff, Nat.div_eq_of_lt hu, Nat.div_eq_of_lt hv]

/-- The child of node `c` on the side of `x`: `c` extended by the next bit of `x`. -/
def child (c : Pfx) (x : ℕ) : Pfx := (x / 2 ^ (W - (c.2 + 1)), c.2 + 1)

/-- The keys under the prefix `q` (the leaf range `C` of the note, for `q = child c x`). -/
def cset (Y : Finset ℕ) (q : Pfx) : Finset ℕ := Y.filter (Matches W q)

/-- The keys to the left of the interval of `q`. -/
def belowSet (Y : Finset ℕ) (q : Pfx) : Finset ℕ := Y.filter (· < lo W q)

/-- The query algorithm of Lemma B. `c` is the LPM answer for `x` in `P_Y`. The three stored
values `min C`, `max C` and `max (belowSet)` depend only on the child prefix `child W c x`,
i.e. on the node `c` and one bit of `x`; the algorithm makes one comparison `min C < x`. -/
def predOfLPM (Y : Finset ℕ) (c : Pfx) (x : ℕ) : WithBot ℕ :=
  if c.2 = W then (x : WithBot ℕ)
  else if h : (cset W Y (child W c x)).Nonempty then
    if (cset W Y (child W c x)).min' h < x then
      (((cset W Y (child W c x)).max' h : ℕ) : WithBot ℕ)
    else (belowSet W Y (child W c x)).max
  else (belowSet W Y (child W c x)).max

variable {W}

theorem matches_child (c : Pfx) (x : ℕ) : Matches W (child W c x) x := rfl

/-- The child prefix is `c` followed by one bit of `x`. -/
theorem child_eq {c : Pfx} {x : ℕ} (hcW : c.2 < W) (hm : Matches W c x) :
    child W c x = (2 * c.1 + x / 2 ^ (W - (c.2 + 1)) % 2, c.2 + 1) := by
  have e : W - c.2 = (W - (c.2 + 1)) + 1 := by omega
  have hm' : x / 2 ^ (W - c.2) = c.1 := hm
  rw [e, ← div_pow_div_pow, pow_one] at hm'
  unfold child
  refine Prod.ext ?_ rfl
  show x / 2 ^ (W - (c.2 + 1)) = 2 * c.1 + x / 2 ^ (W - (c.2 + 1)) % 2
  omega

theorem mem_cset {Y : Finset ℕ} {c : Pfx} {x z : ℕ} :
    z ∈ cset W Y (child W c x) ↔
      z ∈ Y ∧ z / 2 ^ (W - (c.2 + 1)) = x / 2 ^ (W - (c.2 + 1)) := by
  unfold cset
  rw [Finset.mem_filter]
  exact Iff.rfl

theorem max_filter_le_eq {Y : Finset ℕ} {x y : ℕ} (hy : y ∈ Y) (hyx : y ≤ x)
    (hmax : ∀ z ∈ Y, z ≤ x → z ≤ y) : (Y.filter (· ≤ x)).max = (y : WithBot ℕ) := by
  apply le_antisymm
  · apply Finset.max_le
    intro z hz
    rw [Finset.mem_filter] at hz
    exact WithBot.coe_le_coe.2 (hmax z hz.1 hz.2)
  · exact Finset.le_max (Finset.mem_filter.2 ⟨hy, hyx⟩)

/-- Step (a) of the proof of Lemma B: `x` cannot lie strictly between two keys of `C`. -/
theorem no_straddle {Y : Finset ℕ} {x : ℕ} {c : Pfx} (hcW : c.2 < W)
    (hmax : ∀ d ∈ PY W Y, Matches W d x → d.2 ≤ c.2) (hxY : x ∉ Y) {z z' : ℕ}
    (hz : z ∈ cset W Y (child W c x)) (hz' : z' ∈ cset W Y (child W c x)) (h1 : z < x)
    (h2 : x < z') : False := by
  rw [mem_cset] at hz hz'
  obtain ⟨hzY, hzk⟩ := hz
  obtain ⟨hzY', hzk'⟩ := hz'
  generalize hk : W - (c.2 + 1) = k at hzk hzk'
  -- the neighbours of `x` in `Y`
  have hmem1 : ∀ w, w ∈ Y.filter (fun w => w < x) ↔ w ∈ Y ∧ w < x :=
    fun w => Finset.mem_filter
  have hmem2 : ∀ w, w ∈ Y.filter (fun w => x < w) ↔ w ∈ Y ∧ x < w :=
    fun w => Finset.mem_filter
  have hne1 : (Y.filter (fun w => w < x)).Nonempty := ⟨z, (hmem1 z).2 ⟨hzY, h1⟩⟩
  have hne2 : (Y.filter (fun w => x < w)).Nonempty := ⟨z', (hmem2 z').2 ⟨hzY', h2⟩⟩
  have hu := Finset.max'_mem _ hne1
  have hu' := Finset.min'_mem _ hne2
  have hzu := Finset.le_max' _ z ((hmem1 z).2 ⟨hzY, h1⟩)
  have hzu' := Finset.min'_le _ z' ((hmem2 z').2 ⟨hzY', h2⟩)
  have hadj1 : ∀ w ∈ Y, w < x → w ≤ (Y.filter (fun w => w < x)).max' hne1 :=
    fun w hw hwx => Finset.le_max' _ w ((hmem1 w).2 ⟨hw, hwx⟩)
  have hadj2 : ∀ w ∈ Y, x < w → (Y.filter (fun w => x < w)).min' hne2 ≤ w :=
    fun w hw hwx => Finset.min'_le _ w ((hmem2 w).2 ⟨hw, hwx⟩)
  generalize (Y.filter (fun w => w < x)).max' hne1 = u at hu hzu hadj1
  generalize (Y.filter (fun w => x < w)).min' hne2 = u' at hu' hzu' hadj2
  rw [hmem1] at hu
  rw [hmem2] at hu'
  have hp : (u, u') ∈ adjPairs Y := by
    rw [mem_adjPairs]
    refine ⟨⟨hu.1, hu'.1⟩, by omega, ?_⟩
    intro w hw hbetween
    rcases lt_trichotomy w x with h | h | h
    · have := hadj1 w hw h; omega
    · exact hxY (h ▸ hw)
    · have := hadj2 w hw h; omega
  have hcp : cp W u u' ∈ PY W Y := (mem_PY W).2 (Or.inr (Or.inr ⟨u, u', hp, rfl⟩))
  -- `u`, `u'` lie between `z` and `z'`, so they share the child prefix
  have huk : u / 2 ^ k = z / 2 ^ k :=
    div_eq_of_between hzu (by omega) (hzk.trans hzk'.symm)
  have huk' : u' / 2 ^ k = z / 2 ^ k :=
    div_eq_of_between (by omega) hzu' (hzk.trans hzk'.symm)
  have hj : bl u u' ≤ k := (bl_le_iff u u' k).2 (huk.trans huk'.symm)
  have hjj := div_bl u u'
  have hm : Matches W (cp W u u') x := by
    show x / 2 ^ (W - (W - bl u u')) = u / 2 ^ bl u u'
    have e : W - (W - bl u u') = bl u u' := by omega
    rw [e]
    exact div_eq_of_between (le_of_lt hu.2) (le_of_lt hu'.2) hjj
  have := hmax _ hcp hm
  have e2 : (cp W u u').2 = W - bl u u' := rfl
  omega

/-- Step (b) of the proof of Lemma B: a key outside `C` is `< x` iff it is left of `I(q)`. -/
theorem outside_iff {Y : Finset ℕ} {x : ℕ} {c : Pfx} {y : ℕ} (hy : y ∈ Y)
    (hyC : y ∉ cset W Y (child W c x)) : y < x ↔ y < lo W (child W c x) := by
  have h1 := (matches_iff W _ x).1 (matches_child (W := W) c x)
  have h2 : ¬ Matches W (child W c x) y := fun h => hyC (Finset.mem_filter.2 ⟨hy, h⟩)
  rw [matches_iff] at h2
  omega

/-- **Lemma B.** Let `Y` be a set of `W`-bit keys and `c` the longest-prefix match of `x` in
`P_Y`. Then the predecessor of `x` in `Y` (the maximum of `{y ∈ Y : y ≤ x}`, `⊥` if there is
none) is the output of the query algorithm `predOfLPM`. -/
theorem lemmaB {Y : Finset ℕ} (hY : ∀ y ∈ Y, y < 2 ^ W) (h0 : 0 < W ∨ Y.Nonempty) {x : ℕ}
    {c : Pfx} (hc : LPMAns W (↑(PY W Y) : Set Pfx) x (some c)) :
    (Y.filter (· ≤ x)).max = predOfLPM W Y c x := by
  obtain ⟨hcP, hcm, hmax⟩ := hc
  have hcP' : c ∈ PY W Y := hcP
  have hlen := len_le_of_mem_PY W hcP'
  have hmax' : ∀ d ∈ PY W Y, Matches W d x → d.2 ≤ c.2 := hmax
  unfold predOfLPM
  split_ifs with hW hne hlt
  · -- leaf: `x` is a key
    have hxc : x = c.1 := by
      have h : x / 2 ^ (W - c.2) = c.1 := hcm
      rw [hW, Nat.sub_self, pow_zero, Nat.div_one] at h
      exact h
    have hxY : x ∈ Y := by
      rw [mem_PY] at hcP'
      rcases hcP' with rfl | ⟨y, hy, rfl⟩ | ⟨u, v, hp, rfl⟩
      · have hW0 : W = 0 := hW.symm
        rcases h0 with h | ⟨y, hy⟩
        · omega
        · have := hY y hy
          rw [hW0, pow_zero] at this
          have hy0 : y = 0 := by omega
          rw [hxc]
          exact hy0 ▸ hy
      · rw [hxc]; exact hy
      · rw [mem_adjPairs] at hp
        obtain ⟨⟨hu, hv⟩, huv, -⟩ := hp
        have hb := bl_le_W W (hY u hu) (hY v hv)
        have hW' : W - bl u v = W := hW
        have hb0 : bl u v ≤ 0 := by omega
        rw [bl_le_iff, pow_zero, Nat.div_one, Nat.div_one] at hb0
        omega
    exact max_filter_le_eq hxY le_rfl (fun z _ hz => hz)
  all_goals
    have hcW : c.2 < W := by omega
    have hxY : x ∉ Y := by
      intro hx
      have h1 : ((x, W) : Pfx) ∈ PY W Y := (mem_PY W).2 (Or.inr (Or.inl ⟨x, hx, rfl⟩))
      have h2 : Matches W ((x, W) : Pfx) x := by
        show x / 2 ^ (W - W) = x
        rw [Nat.sub_self, pow_zero, Nat.div_one]
      have := hmax' _ h1 h2
      have e : ((x, W) : Pfx).2 = W := rfl
      omega
    have hq := (matches_iff W _ x).1 (matches_child (W := W) c x)
    have hbelow : (∀ z ∈ cset W Y (child W c x), x < z) →
        Y.filter (· ≤ x) = belowSet W Y (child W c x) := by
      intro hall
      ext y
      simp only [belowSet, Finset.mem_filter]
      constructor
      · rintro ⟨hy, hyx⟩
        have hne' : y ≠ x := fun h => hxY (h ▸ hy)
        have hnc : y ∉ cset W Y (child W c x) := fun h => by
          have := hall y h
          omega
        exact ⟨hy, (outside_iff hy hnc).1 (by omega)⟩
      · rintro ⟨hy, hylo⟩
        exact ⟨hy, by omega⟩
  · -- `min C < x`: all of `C` is below `x`, the answer is `max C`
    have hall : ∀ z ∈ cset W Y (child W c x), z < x := by
      intro z' hz'
      by_contra hcon
      have hz'Y : z' ∈ Y := (Finset.mem_filter.1 hz').1
      have hne' : z' ≠ x := fun h => hxY (h ▸ hz'Y)
      exact no_straddle hcW hmax' hxY (Finset.min'_mem _ hne) hz' hlt (by omega)
    have hM := Finset.max'_mem _ hne
    have hMx := hall _ hM
    have hMq := (matches_iff W _ _).1 (Finset.mem_filter.1 hM).2
    apply max_filter_le_eq (Finset.mem_filter.1 hM).1 (le_of_lt hMx)
    intro z hz hzx
    by_cases hzC : z ∈ cset W Y (child W c x)
    · exact Finset.le_max' _ z hzC
    · have hne' : z ≠ x := fun h => hxY (h ▸ hz)
      have := (outside_iff hz hzC).1 (by omega)
      omega
  · -- `x < min C`: the answer is the last key left of `I(q)`
    rw [hbelow]
    intro z hz
    have hm := Finset.min'_le _ z hz
    have hmY : (cset W Y (child W c x)).min' hne ∈ Y :=
      (Finset.mem_filter.1 (Finset.min'_mem _ hne)).1
    have hne' : (cset W Y (child W c x)).min' hne ≠ x := fun h => hxY (h ▸ hmY)
    omega
  · -- `C` empty
    rw [hbelow]
    intro z hz
    exact absurd ⟨z, hz⟩ hne

/-- The LPM answer against `P_Y` always exists for `x < 2 ^ W` (the empty prefix matches). -/
theorem exists_lpm_PY (Y : Finset ℕ) {x : ℕ} (hx : x < 2 ^ W) :
    ∃ c, LPMAns W (↑(PY W Y) : Set Pfx) x (some c) := by
  have hne : ((PY W Y).filter (Matches W · x)).Nonempty := by
    refine ⟨(0, 0), Finset.mem_filter.2 ⟨Finset.mem_insert_self _ _, ?_⟩⟩
    show x / 2 ^ (W - 0) = 0
    rw [Nat.sub_zero]
    exact Nat.div_eq_of_lt hx
  obtain ⟨c, hc, hmax⟩ := Finset.exists_max_image _ (fun c : Pfx => c.2) hne
  rw [Finset.mem_filter] at hc
  exact ⟨c, hc.1, hc.2, fun d hd hdx => hmax d (Finset.mem_filter.2 ⟨hd, hdx⟩)⟩

/-- "The key just before `min C`": the keys left of `I(q)` are the keys below `min C`. -/
theorem belowSet_eq {Y : Finset ℕ} {q : Pfx} (h : (cset W Y q).Nonempty) :
    belowSet W Y q = Y.filter (· < (cset W Y q).min' h) := by
  have hm := Finset.min'_mem _ h
  have hmq := (matches_iff W _ _).1 (Finset.mem_filter.1 hm).2
  ext y
  simp only [belowSet, Finset.mem_filter]
  constructor
  · rintro ⟨hy, hylo⟩
    exact ⟨hy, by omega⟩
  · rintro ⟨hy, hylt⟩
    refine ⟨hy, ?_⟩
    by_contra hcon
    have hyq : Matches W q y := (matches_iff W q y).2 ⟨by omega, by omega⟩
    have := Finset.min'_le (cset W Y q) y (Finset.mem_filter.2 ⟨hy, hyq⟩)
    omega

/-- At a branching node both children are non-empty: `C` can be empty only at the sentinel. -/
theorem cset_nonempty_of_branch {Y : Finset ℕ} (hY : ∀ y ∈ Y, y < 2 ^ W) {u v : ℕ}
    (hp : (u, v) ∈ adjPairs Y) {x : ℕ} (hm : Matches W (cp W u v) x) :
    (cset W Y (child W (cp W u v) x)).Nonempty := by
  rw [mem_adjPairs] at hp
  obtain ⟨⟨hu, hv⟩, huv, -⟩ := hp
  have hb := bl_le_W W (hY u hu) (hY v hv)
  have hb1 : ¬ bl u v ≤ bl u v - 1 := by
    intro h
    have h0 : bl u v ≤ 0 := by omega
    rw [bl_le_iff, pow_zero, Nat.div_one, Nat.div_one] at h0
    omega
  have hjj := div_bl u v
  have hm' : x / 2 ^ (W - (W - bl u v)) = u / 2 ^ bl u v := hm
  have e : W - (W - bl u v) = bl u v := by omega
  rw [e] at hm'
  have e2 : W - ((cp W u v).2 + 1) = bl u v - 1 := by
    show W - (W - bl u v + 1) = bl u v - 1
    omega
  have hne : u / 2 ^ (bl u v - 1) ≠ v / 2 ^ (bl u v - 1) := fun h => hb1 ((bl_le_iff u v _).2 h)
  have e3 : bl u v = (bl u v - 1) + 1 := by omega
  have hd : ∀ w, w / 2 ^ bl u v = w / 2 ^ (bl u v - 1) / 2 := by
    intro w
    conv_lhs => rw [e3]
    rw [← div_pow_div_pow, pow_one]
  rw [hd u, hd v] at hjj
  rw [hd x, hd u] at hm'
  have hcases : x / 2 ^ (bl u v - 1) = u / 2 ^ (bl u v - 1) ∨
      x / 2 ^ (bl u v - 1) = v / 2 ^ (bl u v - 1) := by omega
  rcases hcases with h | h
  · exact ⟨u, mem_cset.2 ⟨hu, by rw [e2]; exact h.symm⟩⟩
  · exact ⟨v, mem_cset.2 ⟨hv, by rw [e2]; exact h.symm⟩⟩

/-- In the query of Lemma B, an empty `C` occurs only when the LPM answer is the empty prefix. -/
theorem cset_empty_only_at_sentinel {Y : Finset ℕ} (hY : ∀ y ∈ Y, y < 2 ^ W) {x : ℕ} {c : Pfx}
    (hc : LPMAns W (↑(PY W Y) : Set Pfx) x (some c)) (hcW : c.2 ≠ W)
    (hC : ¬ (cset W Y (child W c x)).Nonempty) : c = (0, 0) := by
  obtain ⟨hcP, hcm, -⟩ := hc
  have hcP' : c ∈ PY W Y := hcP
  rw [mem_PY] at hcP'
  rcases hcP' with rfl | ⟨y, hy, rfl⟩ | ⟨u, v, hp, rfl⟩
  · rfl
  · exact absurd rfl hcW
  · exact absurd (cset_nonempty_of_branch hY hp hcm) hC

/-- The empty-`C` case of the note at the sentinel (`W ≥ 1`): if the next bit of `x` is `0`
there is no predecessor (`belowSet = ∅`), if it is `1` the predecessor is the largest key
(`belowSet = Y`). -/
theorem belowSet_sentinel {Y : Finset ℕ} (hY : ∀ y ∈ Y, y < 2 ^ W) (hW : 0 < W) {x : ℕ}
    (hC : ¬ (cset W Y (child W ((0, 0) : Pfx) x)).Nonempty) :
    (x / 2 ^ (W - 1) = 0 → belowSet W Y (child W ((0, 0) : Pfx) x) = ∅) ∧
    (x / 2 ^ (W - 1) = 1 → belowSet W Y (child W ((0, 0) : Pfx) x) = Y) := by
  have hchild : child W ((0, 0) : Pfx) x = (x / 2 ^ (W - 1), 1) := rfl
  constructor
  · intro hb
    rw [hchild, hb]
    ext y
    simp [belowSet, lo]
  · intro hb
    ext y
    simp only [belowSet, Finset.mem_filter, and_iff_left_iff_imp]
    intro hy
    rw [hchild, hb]
    show y < 1 * 2 ^ (W - 1)
    have hyC : ¬ y / 2 ^ (W - 1) = 1 := fun h =>
      hC ⟨y, mem_cset.2 ⟨hy, show y / 2 ^ (W - 1) = x / 2 ^ (W - 1) by rw [h, hb]⟩⟩
    have hk : 2 ^ W = 2 * 2 ^ (W - 1) := by
      obtain ⟨w, rfl⟩ : ∃ w, W = w + 1 := ⟨W - 1, by omega⟩
      rw [Nat.add_sub_cancel, pow_succ, Nat.mul_comm]
    have hy2 := hY y hy
    have hlt : y / 2 ^ (W - 1) < 2 := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
      omega
    have h0 : y / 2 ^ (W - 1) = 0 := by
      generalize y / 2 ^ (W - 1) = q at hyC hlt ⊢
      omega
    have := (div_eq_iff_bounds (Nat.two_pow_pos (W - 1))).1 h0
    omega

/-- Skeptic fix to the consequence of Lemma A: the length of a codeword `c` is recovered from
two words of its group lying under different children of `c` (in RSUH-T: the minimum and the
maximum of the group): `|c| = W - bitlen (x XOR y)`. -/
theorem len_from_two_words {c : Pfx} (hcW : c.2 < W) {x y : ℕ}
    (hx : Matches W ((2 * c.1, c.2 + 1) : Pfx) x)
    (hy : Matches W ((2 * c.1 + 1, c.2 + 1) : Pfx) y) : W - bl x y = c.2 := by
  have hx' : x / 2 ^ (W - (c.2 + 1)) = 2 * c.1 := hx
  have hy' : y / 2 ^ (W - (c.2 + 1)) = 2 * c.1 + 1 := hy
  have h1 : ¬ bl x y ≤ W - (c.2 + 1) := by
    rw [bl_le_iff]
    omega
  have h2 : bl x y ≤ W - (c.2 + 1) + 1 := by
    rw [bl_le_iff, ← div_pow_div_pow, ← div_pow_div_pow, hx', hy', pow_one]
    omega
  omega

end LemmaB

/-! ## Lemma C, deterministic part (ii), abstract form

`K` is the set of keys (indexed by an arbitrary type `κ`, `val k` is the `W`-bit word of the key
`k`), `unit k` the scale-1 unit of the key and `cut k = T(k) + mu` the number of bit positions at
or below its band 1, so that the unit prefix `P_{U(k)}` is the key with its `cut k` low bits
dropped, of length `W - cut k = W - T - mu`. The two hypotheses are what the note's proof derives
from the layout: (H1) the keys of one unit have the same `cut` and agree on every bit above
band 1; (H2) two keys of different units differ above band 1 of both (inside the band of their
smallest common ancestor unit). Both hypotheses are proved for the RS-type shift layout in the
section `RS` below. -/

section LemmaC

variable (W : ℕ) {κ ι : Type*} (val : κ → ℕ) (unit : κ → ι) (cut : κ → ℕ)

/-- The unit prefix `P_{U(k)}` of the key `k`. -/
def unitPfx (k : κ) : Pfx := (val k / 2 ^ cut k, W - cut k)

/-- The conclusion of Lemma C (ii): the unit prefixes form a prefix-free set; two keys have the
same unit prefix iff they have the same unit (one codeword per unit); every key has the prefix
of its unit, and no other unit prefix is a prefix of it. -/
def IsUnitCode (K : Set κ) : Prop :=
  PrefixFree (unitPfx W val cut '' K) ∧
  (∀ x ∈ K, ∀ y ∈ K, unitPfx W val cut x = unitPfx W val cut y ↔ unit x = unit y) ∧
  ∀ x ∈ K, Matches W (unitPfx W val cut x) (val x) ∧
    ∀ c ∈ unitPfx W val cut '' K, Matches W c (val x) → c = unitPfx W val cut x

variable {W val unit cut}

theorem testBit_eq_of_div_eq {x y t p : ℕ} (h : x / 2 ^ t = y / 2 ^ t) (htp : t ≤ p) :
    x.testBit p = y.testBit p := by
  have e : p = (p - t) + t := by omega
  rw [e, ← Nat.testBit_div_two_pow, ← Nat.testBit_div_two_pow, h]

/-- **Lemma C (ii)**, abstract form, with (H2) stated on quotients: keys of different units
have different quotients by `2 ^ t` for some `t` at or above both cuts. -/
theorem lemmaC_div {K : Set κ} (hcut : ∀ x ∈ K, cut x ≤ W)
    (H1 : ∀ x ∈ K, ∀ y ∈ K, unit x = unit y →
      cut x = cut y ∧ val x / 2 ^ cut x = val y / 2 ^ cut x)
    (H2 : ∀ x ∈ K, ∀ y ∈ K, unit x ≠ unit y →
      ∃ t, cut x ≤ t ∧ cut y ≤ t ∧ val x / 2 ^ t ≠ val y / 2 ^ t) :
    IsUnitCode W val unit cut K := by
  -- agreement above a threshold below one of the two cuts forces the same unit
  have key : ∀ x ∈ K, ∀ y ∈ K, ∀ t0, (t0 ≤ cut x ∨ t0 ≤ cut y) →
      val x / 2 ^ t0 = val y / 2 ^ t0 → unit x = unit y := by
    intro x hx y hy t0 ht h
    by_contra hne
    obtain ⟨t, hp1, hp2, hp3⟩ := H2 x hx y hy hne
    obtain ⟨r, rfl⟩ : ∃ r, t = t0 + r := ⟨t - t0, by omega⟩
    apply hp3
    rw [← div_pow_div_pow, ← div_pow_div_pow, h]
  have same : ∀ x ∈ K, ∀ y ∈ K, unit x = unit y →
      unitPfx W val cut x = unitPfx W val cut y := by
    intro x hx y hy h
    obtain ⟨hc, hv⟩ := H1 x hx y hy h
    unfold unitPfx
    rw [hv, hc]
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ ⟨h1, h2⟩
    have hcx := hcut x hx
    have hcy := hcut y hy
    have h1' : W - cut x ≤ W - cut y := h1
    have h2' : val y / 2 ^ cut y / 2 ^ (W - cut y - (W - cut x)) = val x / 2 ^ cut x := h2
    have e : cut y + (W - cut y - (W - cut x)) = cut x := by omega
    rw [div_pow_div_pow, e] at h2'
    exact same x hx y hy (key x hx y hy _ (Or.inl le_rfl) h2'.symm)
  · intro x hx y hy
    refine ⟨fun h => ?_, same x hx y hy⟩
    have hcx := hcut x hx
    have hcy := hcut y hy
    have h2 : W - cut x = W - cut y := congrArg Prod.snd h
    have h1 : val x / 2 ^ cut x = val y / 2 ^ cut y := congrArg Prod.fst h
    have e : cut y = cut x := by omega
    rw [e] at h1
    exact key x hx y hy _ (Or.inl le_rfl) h1
  · intro x hx
    have hcx := hcut x hx
    have hself : Matches W (unitPfx W val cut x) (val x) := by
      show val x / 2 ^ (W - (W - cut x)) = val x / 2 ^ cut x
      have e : W - (W - cut x) = cut x := by omega
      rw [e]
    refine ⟨hself, ?_⟩
    rintro _ ⟨y, hy, rfl⟩ hm
    have hcy := hcut y hy
    have hm' : val x / 2 ^ (W - (W - cut y)) = val y / 2 ^ cut y := hm
    have e : W - (W - cut y) = cut y := by omega
    rw [e] at hm'
    exact (same x hx y hy (key x hx y hy _ (Or.inr le_rfl) hm')).symm

/-- **Lemma C (ii)**, abstract form, with (H2) stated on bits as in the note: keys of different
units differ at a bit position at or above both cuts. -/
theorem lemmaC {K : Set κ} (hcut : ∀ x ∈ K, cut x ≤ W)
    (H1 : ∀ x ∈ K, ∀ y ∈ K, unit x = unit y →
      cut x = cut y ∧ val x / 2 ^ cut x = val y / 2 ^ cut x)
    (H2 : ∀ x ∈ K, ∀ y ∈ K, unit x ≠ unit y →
      ∃ p, cut x ≤ p ∧ cut y ≤ p ∧ (val x).testBit p ≠ (val y).testBit p) :
    IsUnitCode W val unit cut K := by
  refine lemmaC_div hcut H1 (fun x hx y hy hne => ?_)
  obtain ⟨p, h1, h2, h3⟩ := H2 x hx y hy hne
  exact ⟨p, h1, h2, fun h => h3 (testBit_eq_of_div_eq h le_rfl)⟩

/-- Lemma C (ii) + Lemma A: on a unit code, the unit prefix of a key is found by one non-strict
predecessor search among the zero-padded unit prefixes (the left endpoints `a_U`): any correct
predecessor answer for a key is the codeword of its unit, and the comparison of Lemma A
succeeds. -/
theorem IsUnitCode.decode {K : Set κ} (h : IsUnitCode W val unit cut K) {x : κ} (hx : x ∈ K)
    {r : Option Pfx} (hr : PredAns W (unitPfx W val cut '' K) (val x) r) :
    r = some (unitPfx W val cut x) ∧ val x ≤ hi W (unitPfx W val cut x) := by
  obtain ⟨hfree, -, hall⟩ := h
  have hV : ∀ c ∈ unitPfx W val cut '' K, c.2 ≤ W := by
    rintro _ ⟨y, -, rfl⟩
    exact Nat.sub_le _ _
  obtain ⟨hself, -⟩ := hall x hx
  refine ⟨?_, ((matches_iff W _ _).1 hself).2⟩
  cases r with
  | none =>
    exact absurd ((matches_iff W _ _).1 hself).1 (hr _ ⟨x, hx, rfl⟩)
  | some c =>
    rw [lemmaA_key hV hfree hr ⟨x, hx, rfl⟩ hself]

end LemmaC

/-! ## Lemma C (ii) for the RS-type shift layout

The model is that of `Sortproofs/V63B/TailValidity.lean` (v63 Proposition V / Lemma T0); the
definitions and the lemmas up to `band_bit` and `bv_testBit`, and `Inst`, `Inst.key`,
`PathValid`, are copied from that file (this project has no compiled `.olean` to import).
A key set `Inst mu L` gives for each path `g = (g_L, ..., g_1)` (each `g_s < 2 ^ mu`) a key of
`W = om mu L = mu (2^L - 1)` bits; offsets and ABOVE fills of the pair `(U_s, g_s)` depend only
on `g_L, ..., g_s`, the BELOW content is arbitrary per key (RSUH-T; RSUH is a special case).
The scale-1 unit of a key is `(g_L, ..., g_2)`; band 1 is `[T, T + mu)` with `T = T(x)`. -/

namespace RS

open Finset

/-! ### Copied from `V63B.TailValidity` -/

section Copied

set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

/-- omega(s) = mu (2^s - 1). -/
def om (mu s : ℕ) : ℕ := mu * (2 ^ s - 1)

theorem om_zero (mu : ℕ) : om mu 0 = 0 := by simp [om]

theorem om_succ (mu s : ℕ) : om mu (s + 1) = mu + 2 * om mu s := by
  unfold om
  have h := Nat.two_pow_pos s
  obtain ⟨t, ht⟩ : ∃ t, 2 ^ s = t + 1 := ⟨2 ^ s - 1, by omega⟩
  rw [pow_succ, ht]
  have e : (t + 1) * 2 - 1 = 2 * t + 1 := by omega
  rw [e, Nat.add_sub_cancel]
  ring

/-- The data of one key: path `g`, offsets `o`, ABOVE-part bits `ab`, BELOW-part bits `bl`. -/
structure Key where
  g : ℕ → ℕ
  o : ℕ → ℕ
  ab : ℕ → ℕ → Bool
  bl : ℕ → ℕ → Bool

/-- Bit at position `p` of the scale-`s` unit of `x` whose lowest position is `b`
(false outside the unit). -/
def unitBit (mu : ℕ) (x : Key) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | s + 1, b, p =>
    if b + 2 * om mu s ≤ p ∧ p < b + om mu (s + 1) then
      (x.g (s + 1)).testBit (p - (b + 2 * om mu s))
    else if b + 2 * om mu s - x.o (s + 1) ≤ p ∧ p < b + 2 * om mu s then x.ab (s + 1) p
    else if b + om mu s - x.o (s + 1) ≤ p ∧ p < b + 2 * om mu s - x.o (s + 1) then
      unitBit mu x s (b + om mu s - x.o (s + 1)) p
    else if b ≤ p ∧ p < b + om mu s - x.o (s + 1) then x.bl (s + 1) p
    else false

/-- Bit at position `p` of the key (top unit of scale `L` at position 0). -/
def keyBit (mu L : ℕ) (x : Key) (p : ℕ) : Bool := unitBit mu x L 0 p

/-- `D j k` = lowest position of the scale-`j` descendant relative to the scale-`k` unit. -/
def D (mu : ℕ) (x : Key) (j k : ℕ) : ℕ := ∑ i ∈ Ioc j k, (om mu (i - 1) - x.o i)

/-- Lowest position of the scale-`s` unit `U_s(x)` of the key. -/
def base (mu L : ℕ) (x : Key) (s : ℕ) : ℕ := D mu x s L

/-- Little-endian value of the first `n` bits of `f`. -/
def bv (f : ℕ → Bool) (n : ℕ) : ℕ := ∑ i ∈ range n, if f i then 2 ^ i else 0

/-- The key as a number in `[0, 2^W)`. -/
def value (mu L : ℕ) (x : Key) : ℕ := bv (keyBit mu L x) (om mu L)

/-- Offsets in range: `o_s ≤ om(s-1)` for `1 ≤ s ≤ L`. -/
def OffValid (mu L : ℕ) (x : Key) : Prop := ∀ i, 1 ≤ i → i ≤ L → x.o i ≤ om mu (i - 1)

/-- The tail length T(x) := number of positions below band_1(x) = lo(band_1(x)). -/
def T (mu L : ℕ) (x : Key) : ℕ := base mu L x 1 + 2 * om mu 0

variable {mu L : ℕ} {x : Key}

/-! ### Arithmetic of the offsets `D` -/

theorem D_self (k : ℕ) : D mu x k k = 0 := by simp [D]

theorem D_succ {j k : ℕ} (h : j ≤ k) :
    D mu x j (k + 1) = D mu x j k + (om mu k - x.o (k + 1)) := by
  unfold D
  rw [Finset.sum_Ioc_succ_top h]
  simp

theorem D_add {j k m : ℕ} (h1 : j ≤ k) (h2 : k ≤ m) : D mu x j m = D mu x j k + D mu x k m :=
  (Finset.sum_Ioc_consecutive _ h1 h2).symm

theorem D_congr {y : Key} {j k : ℕ} (h : ∀ i, j < i → i ≤ k → x.o i = y.o i) :
    D mu x j k = D mu y j k := by
  unfold D
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [Finset.mem_Ioc] at hi
  rw [h i hi.1 hi.2]

theorem off_le (hv : OffValid mu L x) {k : ℕ} (hk : k + 1 ≤ L) : x.o (k + 1) ≤ om mu k := by
  simpa using hv (k + 1) (by omega) hk

/-- The scale-`j` descendant fits in the scale-`k` unit. -/
theorem contain (hv : OffValid mu L x) (j : ℕ) :
    ∀ k, j ≤ k → k ≤ L → D mu x j k + om mu j ≤ om mu k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => intro _; simp [D_self]
  | succ k hk ih =>
    intro hkL
    have ho := off_le hv hkL
    have h1 := ih (by omega)
    rw [D_succ hk, om_succ]
    omega

/-! ### Basic facts on `unitBit` -/

theorem out_above (k b p : ℕ) (h : b + om mu k ≤ p) : unitBit mu x k b p = false := by
  cases k with
  | zero => rfl
  | succ k =>
    have h1 := om_succ mu k
    rw [unitBit, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

/-- Descent: inside the window of the scale-`s` descendant, the bit is that of the descendant. -/
theorem desc (hv : OffValid mu L x) (s : ℕ) :
    ∀ k, s ≤ k → k ≤ L → ∀ b p, b + D mu x s k ≤ p → p < b + D mu x s k + om mu s →
      unitBit mu x k b p = unitBit mu x s (b + D mu x s k) p := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => intro _ b p _ _; simp [D_self]
  | succ k hk ih =>
    intro hkL b p h1 h2
    have ho := off_le hv hkL
    have hc := contain hv s k hk (by omega)
    have h3 := om_succ mu k
    rw [D_succ hk] at h1 h2 ⊢
    rw [unitBit, if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    rw [ih (by omega) (b + om mu k - x.o (k + 1)) p (by omega) (by omega)]
    congr 1
    omega

/-- Two keys sharing the data of all scales `> s` agree at and above the top of the scale-`s`
descendant window. -/
theorem agree {y : Key} (hv : OffValid mu L x) (s : ℕ) :
    ∀ k, s ≤ k → k ≤ L →
      (∀ i, s < i → i ≤ k → x.g i = y.g i ∧ x.o i = y.o i ∧ x.ab i = y.ab i) →
      ∀ b p, b + D mu x s k + om mu s ≤ p → unitBit mu x k b p = unitBit mu y k b p := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro _ _ b p h
    rw [D_self] at h
    rw [out_above _ _ _ (by omega), out_above _ _ _ (by omega)]
  | succ k hk ih =>
    intro hkL hxy b p h
    have ho := off_le hv hkL
    obtain ⟨hg, hoo, hab⟩ := hxy (k + 1) (by omega) le_rfl
    rw [D_succ hk] at h
    rw [unitBit, unitBit, ← hg, ← hoo, ← hab]
    split_ifs with h1 h2 h3 h4
    · rfl
    · rfl
    · exact ih (by omega) (fun i hi1 hi2 => hxy i hi1 (by omega)) _ p (by omega)
    · omega
    · rfl

/-! ### Positions of the units -/

/-- The top unit sits at position 0. -/
theorem base_top : base mu L x L = 0 := D_self L

/-- `U_(s-1)(x)` sits at `base s + (om(s-1) - o_s)`, i.e. directly above the BELOW part of
`(U_s, g_s)`. -/
theorem base_pred {s : ℕ} (h2 : 2 ≤ s) (hL : s ≤ L) :
    base mu L x (s - 1) = base mu L x s + (om mu (s - 1) - x.o s) := by
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  unfold base
  simp only [Nat.add_sub_cancel]
  rw [D_add (show t ≤ t + 1 by omega) hL, D_succ (le_refl t), D_self]
  omega

/-- Window nesting: `[base j, base j + om j) ⊆ [base k, base k + om k)` for `j ≤ k ≤ L`. -/
theorem window_nested (hv : OffValid mu L x) {j k : ℕ} (hjk : j ≤ k) (hkL : k ≤ L) :
    base mu L x k ≤ base mu L x j ∧ base mu L x j + om mu j ≤ base mu L x k + om mu k := by
  unfold base
  rw [D_add hjk hkL]
  have := contain hv j k hjk hkL
  omega

/-- The unit `U_s(x)` lies inside `[0, W)`. -/
theorem window_in_W (hv : OffValid mu L x) {s : ℕ} (hsL : s ≤ L) :
    base mu L x s + om mu s ≤ om mu L := contain hv s L hsL le_rfl

/-- The band of `U_s(x)` carries `g_s(x)`: bit `i` at position `lo(band_s) + i`. -/
theorem band_bit (hv : OffValid mu L x) {s : ℕ} (h1 : 1 ≤ s) (hL : s ≤ L) {i : ℕ}
    (hi : i < mu) :
    keyBit mu L x (base mu L x s + 2 * om mu (s - 1) + i) = (x.g s).testBit i := by
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  have h3 := om_succ mu t
  simp only [Nat.add_sub_cancel] at *
  unfold keyBit base
  rw [desc hv (t + 1) L hL le_rfl 0 _ (by omega) (by omega), zero_add, unitBit, if_pos (by omega)]
  congr 1
  omega

/-! ### Bit vectors -/

theorem bv_succ (f : ℕ → Bool) (n : ℕ) : bv f (n + 1) = bv f n + (if f n then 2 ^ n else 0) :=
  Finset.sum_range_succ _ _

theorem bv_lt (f : ℕ → Bool) (n : ℕ) : bv f n < 2 ^ n := by
  induction n with
  | zero => simp [bv]
  | succ n ih => rw [bv_succ, pow_succ]; split <;> omega

theorem bv_add (f : ℕ → Bool) (n m : ℕ) :
    bv f (n + m) = bv f n + 2 ^ n * bv (fun i => f (n + i)) m := by
  induction m with
  | zero => simp [bv]
  | succ m ih =>
    rw [← add_assoc, bv_succ, ih, bv_succ]
    by_cases h : f (n + m) <;> simp [h, pow_add] <;> ring

theorem bv_congr {f f' : ℕ → Bool} {n : ℕ} (h : ∀ i < n, f i = f' i) : bv f n = bv f' n :=
  Finset.sum_congr rfl (fun i hi => by rw [h i (Finset.mem_range.mp hi)])

theorem bv_testBit (a n : ℕ) : bv (fun i => a.testBit i) n = a % 2 ^ n := by
  induction n generalizing a with
  | zero => simp [bv, Nat.mod_one]
  | succ n ih =>
    rw [Nat.add_comm n 1, bv_add, pow_add, pow_one, Nat.mod_mul]
    have e : (fun i => a.testBit (1 + i)) = (fun i => (a / 2).testBit i) := by
      funext i
      rw [Nat.add_comm 1 i, Nat.testBit_div_two]
    rw [e, ih]
    congr 1
    simp only [bv, Finset.sum_range_one, pow_zero, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one a with h | h <;> simp [h]


/-- An RS-type key set in the shift layout: offsets and ABOVE fills of the pair (U_s, g_s)
depend only on `g_L, ..., g_s`; the BELOW content `tail g` is arbitrary per key (RSUH-T). -/
structure Inst (mu L : ℕ) where
  off : ℕ → (ℕ → ℕ) → ℕ
  fill : ℕ → (ℕ → ℕ) → ℕ → Bool
  tail : (ℕ → ℕ) → ℕ → ℕ → Bool
  off_le : ∀ s g, 1 ≤ s → s ≤ L → off s g ≤ om mu (s - 1)
  off_dep : ∀ s g g', (∀ j, s ≤ j → j ≤ L → g j = g' j) → off s g = off s g'
  fill_dep : ∀ s g g', (∀ j, s ≤ j → j ≤ L → g j = g' j) → fill s g = fill s g'

/-- The key of path `g`. -/
def Inst.key (I : Inst mu L) (g : ℕ → ℕ) : Key :=
  ⟨g, fun s => I.off s g, fun s => I.fill s g, I.tail g⟩

def PathValid (mu L : ℕ) (g : ℕ → ℕ) : Prop := ∀ s, 1 ≤ s → s ≤ L → g s < 2 ^ mu

end Copied

/-! ### New: the unit prefixes of an RS-type key set -/

variable {mu L : ℕ}

theorem om_one (mu : ℕ) : om mu 1 = mu := by simp [om]

theorem band_bit' {x : Key} (hv : OffValid mu L x) {u : ℕ} (hL : u + 1 ≤ L) {i : ℕ}
    (hi : i < mu) :
    keyBit mu L x (base mu L x (u + 1) + 2 * om mu u + i) = (x.g (u + 1)).testBit i := by
  have := band_bit hv (s := u + 1) (by omega) hL hi
  simpa using this

theorem base_pred' {x : Key} {u : ℕ} (h1 : 1 ≤ u) (hL : u + 1 ≤ L) :
    base mu L x u = base mu L x (u + 1) + (om mu u - x.o (u + 1)) := by
  have := base_pred (mu := mu) (L := L) (x := x) (s := u + 1) (by omega) hL
  simpa using this

theorem bv_div (f : ℕ → Bool) (n m : ℕ) : bv f (n + m) / 2 ^ n = bv (fun i => f (n + i)) m := by
  rw [bv_add, Nat.add_mul_div_left _ _ (Nat.two_pow_pos n), Nat.div_eq_of_lt (bv_lt f n),
    zero_add]

/-- If the bits `t, ..., t + m - 1` of `f` spell `a < 2 ^ m`, the quotient by `2 ^ t` is
`a + 2 ^ m * (bits above)`. -/
theorem bv_band (f : ℕ → Bool) (t m R a : ℕ) (ha : a < 2 ^ m)
    (hf : ∀ i < m, f (t + i) = a.testBit i) :
    bv f (t + (m + R)) / 2 ^ t = a + 2 ^ m * bv (fun i => f (t + m + i)) R := by
  rw [bv_div, bv_add, bv_congr (f' := fun i => a.testBit i) hf, bv_testBit,
    Nat.mod_eq_of_lt ha]
  refine congrArg (fun z => a + 2 ^ m * z) (bv_congr (fun i _ => ?_))
  show f (t + (m + i)) = f (t + m + i)
  rw [Nat.add_assoc]

/-- The `W`-bit word of the key of path `g`. -/
def val (I : Inst mu L) (g : ℕ → ℕ) : ℕ := value mu L (I.key g)

/-- `cut = T(x) + mu`: the number of positions at or below band 1 of the key of path `g`. The
unit prefix has length `W - T(x) - mu`. -/
def cutOf (I : Inst mu L) (g : ℕ → ℕ) : ℕ := T mu L (I.key g) + mu

/-- The scale-1 unit of the key of path `g`: the path coordinates `g_L, ..., g_2`. -/
def unitOf (L : ℕ) (g : ℕ → ℕ) : ℕ → ℕ := fun s => if 2 ≤ s ∧ s ≤ L then g s else 0

theorem unitOf_eq_iff {g g' : ℕ → ℕ} :
    unitOf L g = unitOf L g' ↔ ∀ i, 1 < i → i ≤ L → g i = g' i := by
  constructor
  · intro h i h1 h2
    simpa [unitOf, show 2 ≤ i from h1, h2] using congrFun h i
  · intro h
    funext i
    unfold unitOf
    split_ifs with hi
    · exact h i hi.1 hi.2
    · rfl

theorem cutOf_eq (I : Inst mu L) (g : ℕ → ℕ) : cutOf I g = base mu L (I.key g) 1 + mu := by
  unfold cutOf T
  rw [om_zero]
  omega

theorem inst_valid (I : Inst mu L) (g : ℕ → ℕ) : OffValid mu L (I.key g) :=
  fun i h1 h2 => I.off_le i g h1 h2

theorem inst_hxy (I : Inst mu L) {g g' : ℕ → ℕ} {s : ℕ}
    (h : ∀ i, s < i → i ≤ L → g i = g' i) :
    ∀ i, s < i → i ≤ L → (I.key g).g i = (I.key g').g i ∧ (I.key g).o i = (I.key g').o i ∧
      (I.key g).ab i = (I.key g').ab i := by
  intro i hi1 hi2
  have hpre : ∀ j, i ≤ j → j ≤ L → g j = g' j := fun j h1 h2 => h j (by omega) h2
  exact ⟨h i hi1 hi2, I.off_dep i g g' hpre, I.fill_dep i g g' hpre⟩

theorem cutOf_le (I : Inst mu L) (hL : 1 ≤ L) (g : ℕ → ℕ) : cutOf I g ≤ om mu L := by
  have hW := window_in_W (inst_valid I g) hL
  rw [om_one] at hW
  rw [cutOf_eq]
  exact hW

theorem val_div (I : Inst mu L) (g : ℕ → ℕ) {t : ℕ} (ht : t ≤ om mu L) :
    val I g / 2 ^ t = bv (fun i => keyBit mu L (I.key g) (t + i)) (om mu L - t) := by
  unfold val value
  obtain ⟨R, hR⟩ : ∃ R, om mu L = t + R := ⟨om mu L - t, by omega⟩
  rw [hR, Nat.add_sub_cancel_left]
  exact bv_div _ _ _

/-- (H1) for the layout: two keys of the same scale-1 unit have the same `T` and agree on every
bit above band 1. -/
theorem RS_H1 (I : Inst mu L) (hL : 1 ≤ L) {g g' : ℕ → ℕ}
    (h : ∀ i, 1 < i → i ≤ L → g i = g' i) :
    cutOf I g = cutOf I g' ∧ val I g / 2 ^ cutOf I g = val I g' / 2 ^ cutOf I g := by
  have hxy := inst_hxy I h
  have hbase : base mu L (I.key g) 1 = base mu L (I.key g') 1 :=
    D_congr (fun i hi1 hi2 => (hxy i hi1 hi2).2.1)
  have hc : cutOf I g = cutOf I g' := by rw [cutOf_eq, cutOf_eq, hbase]
  refine ⟨hc, ?_⟩
  have ht := cutOf_le I hL g
  rw [val_div I g ht, val_div I g' ht]
  apply bv_congr
  intro i _
  have h1 := cutOf_eq I g
  have h2 := om_one mu
  exact agree (inst_valid I g) 1 L hL le_rfl hxy 0 (cutOf I g + i)
    (by unfold base at h1; omega)

/-- (H2) for the layout: two keys of different scale-1 units differ inside the band of their
smallest common ancestor unit, which lies above band 1 of both; so their quotients by `2 ^ t`,
`t` the lowest position of that band, differ. -/
theorem RS_H2 (I : Inst mu L) {g g' : ℕ → ℕ} (hg : PathValid mu L g)
    (hg' : PathValid mu L g') (hne : ∃ s, 2 ≤ s ∧ s ≤ L ∧ g s ≠ g' s) :
    ∃ t, cutOf I g ≤ t ∧ cutOf I g' ≤ t ∧ val I g / 2 ^ t ≠ val I g' / 2 ^ t := by
  obtain ⟨j0, hj2, hjL, hj⟩ := hne
  have hPs : g (Nat.findGreatest (fun j => g j ≠ g' j) L) ≠
      g' (Nat.findGreatest (fun j => g j ≠ g' j) L) :=
    Nat.findGreatest_spec (P := fun j => g j ≠ g' j) hjL hj
  have hsL : Nat.findGreatest (fun j => g j ≠ g' j) L ≤ L := Nat.findGreatest_le L
  have hs2 : 2 ≤ Nat.findGreatest (fun j => g j ≠ g' j) L :=
    le_trans hj2 (Nat.le_findGreatest hjL hj)
  have hmax : ∀ i, Nat.findGreatest (fun j => g j ≠ g' j) L < i → i ≤ L → g i = g' i := by
    intro i hi1 hi2
    have := Nat.findGreatest_is_greatest (P := fun j => g j ≠ g' j) hi1 hi2
    simpa using this
  generalize Nat.findGreatest (fun j => g j ≠ g' j) L = s at hPs hsL hs2 hmax
  obtain ⟨u, rfl⟩ : ∃ u, s = u + 1 := ⟨s - 1, by omega⟩
  have hvx := inst_valid I g
  have hvy := inst_valid I g'
  have hxy := inst_hxy I hmax
  have hbase : base mu L (I.key g) (u + 1) = base mu L (I.key g') (u + 1) :=
    D_congr (fun i hi1 hi2 => (hxy i hi1 hi2).2.1)
  have h3 := om_succ mu u
  have hW := window_in_W hvx hsL
  -- band 1 lies below the band of the scale-`u+1` unit
  have hcut : ∀ g'' : ℕ → ℕ, base mu L (I.key g'') 1 + mu ≤
      base mu L (I.key g'') (u + 1) + 2 * om mu u := by
    intro g''
    have hv := inst_valid I g''
    have hp := base_pred' (mu := mu) (L := L) (x := I.key g'') (u := u) (by omega) hsL
    have hn := window_nested hv (j := 1) (k := u) (by omega) (by omega)
    have ho := off_le hv hsL
    rw [om_one] at hn
    omega
  have hbx : ∀ i < mu, keyBit mu L (I.key g) (base mu L (I.key g) (u + 1) + 2 * om mu u + i) =
      (g (u + 1)).testBit i := fun i hi => band_bit' hvx hsL hi
  have hby : ∀ i < mu, keyBit mu L (I.key g') (base mu L (I.key g) (u + 1) + 2 * om mu u + i) =
      (g' (u + 1)).testBit i := fun i hi => by
    rw [hbase]
    exact band_bit' hvy hsL hi
  have hag : ∀ p, base mu L (I.key g) (u + 1) + 2 * om mu u + mu ≤ p →
      keyBit mu L (I.key g) p = keyBit mu L (I.key g') p := fun p hp =>
    agree hvx (u + 1) L hsL le_rfl hxy 0 p (by unfold base at hp; omega)
  have htW : base mu L (I.key g) (u + 1) + 2 * om mu u + mu ≤ om mu L := by omega
  refine ⟨base mu L (I.key g) (u + 1) + 2 * om mu u, by rw [cutOf_eq]; exact hcut g,
    by rw [cutOf_eq, hbase]; exact hcut g', ?_⟩
  generalize base mu L (I.key g) (u + 1) + 2 * om mu u = t at hbx hby hag htW ⊢
  obtain ⟨R, hR⟩ : ∃ R, om mu L = t + (mu + R) := ⟨om mu L - t - mu, by omega⟩
  unfold val value
  rw [hR, bv_band _ t mu R _ (hg _ (by omega) hsL) hbx,
    bv_band _ t mu R _ (hg' _ (by omega) hsL) hby,
    bv_congr (f := fun i => keyBit mu L (I.key g) (t + mu + i))
      (f' := fun i => keyBit mu L (I.key g') (t + mu + i)) (n := R)
      (fun i _ => hag _ (by omega))]
  intro h
  exact hPs (Nat.add_right_cancel h)

/-- **Lemma C (ii)** for every RS-type key set in the shift layout (RSUH-T and RSUH included),
`L ≥ 1`, and every set `K` of valid paths (the full instance is `K = {g | PathValid mu L g}`):
the unit prefixes `P_U` (the `W - T - mu` bits above band 1) of the keys form a prefix-free set,
with one codeword per scale-1 unit `(g_L, ..., g_2)`; every key has the prefix of its unit and
no other unit prefix. -/
theorem lemmaC_RS (I : Inst mu L) (hL : 1 ≤ L) {K : Set (ℕ → ℕ)}
    (hK : ∀ g ∈ K, PathValid mu L g) :
    IsUnitCode (om mu L) (val I) (unitOf L) (cutOf I) K := by
  refine lemmaC_div (fun g _ => cutOf_le I hL g) ?_ ?_
  · intro g _ g' _ h
    exact RS_H1 I hL (unitOf_eq_iff.1 h)
  · intro g hg g' hg' hne
    apply RS_H2 I (hK g hg) (hK g' hg')
    by_contra hcon
    apply hne
    rw [unitOf_eq_iff]
    intro i h1 h2
    by_contra h3
    exact hcon ⟨i, h1, h2, h3⟩

/-- Lemma C (ii) + Lemma A on an RS-type key set: one non-strict predecessor search among the
left endpoints `a_U` returns the unit of the key, and the comparison `x ≤ b_U` succeeds. -/
theorem lemmaC_RS_decode (I : Inst mu L) (hL : 1 ≤ L) {K : Set (ℕ → ℕ)}
    (hK : ∀ g ∈ K, PathValid mu L g) {g : ℕ → ℕ} (hg : g ∈ K) {r : Option Pfx}
    (hr : PredAns (om mu L) (unitPfx (om mu L) (val I) (cutOf I) '' K) (val I g) r) :
    r = some (unitPfx (om mu L) (val I) (cutOf I) g) ∧
      val I g ≤ hi (om mu L) (unitPfx (om mu L) (val I) (cutOf I) g) :=
  (lemmaC_RS I hL hK).decode hg hr

/-- The model is inhabited (all offsets `0`, all fills and tails `0`). -/
example : Inst mu L :=
  ⟨fun _ _ => 0, fun _ _ _ => false, fun _ _ _ => false, fun _ _ _ _ => Nat.zero_le _,
    fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩

end RS

/-! ## Sanity checks of the definitions (`W = 4`) -/

example : lo 4 ((2, 2) : Pfx) = 8 ∧ hi 4 ((2, 2) : Pfx) = 11 := by decide
example : Matches 4 ((2, 2) : Pfx) 11 ∧ ¬ Matches 4 ((2, 2) : Pfx) 12 := by decide
example : IsPrefix ((2, 2) : Pfx) (5, 3) ∧ ¬ IsPrefix ((2, 2) : Pfx) (7, 3) := by
  unfold IsPrefix; decide
example : bl 10 9 = 2 :=
  le_antisymm ((bl_le_iff 10 9 2).2 (by decide))
    (Nat.lt_of_not_le fun h => absurd ((bl_le_iff 10 9 1).1 h) (by decide))

end V64B.PrefixCode

#print axioms V64B.PrefixCode.nested_or_disjoint
#print axioms V64B.PrefixCode.lemmaA_statement
#print axioms V64B.PrefixCode.lemmaA
#print axioms V64B.PrefixCode.lemmaA_words
#print axioms V64B.PrefixCode.card_boundaries_le
#print axioms V64B.PrefixCode.lemmaA'
#print axioms V64B.PrefixCode.lemmaA'_table
#print axioms V64B.PrefixCode.card_PY_le
#print axioms V64B.PrefixCode.lemmaB
#print axioms V64B.PrefixCode.cset_empty_only_at_sentinel
#print axioms V64B.PrefixCode.belowSet_eq
#print axioms V64B.PrefixCode.belowSet_sentinel
#print axioms V64B.PrefixCode.len_from_two_words
#print axioms V64B.PrefixCode.lemmaC_div
#print axioms V64B.PrefixCode.lemmaC
#print axioms V64B.PrefixCode.IsUnitCode.decode
#print axioms V64B.PrefixCode.RS.lemmaC_RS
#print axioms V64B.PrefixCode.RS.lemmaC_RS_decode
