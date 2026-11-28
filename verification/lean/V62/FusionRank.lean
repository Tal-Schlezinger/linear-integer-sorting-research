/-
v48 Lemma 4 (batched fusion rank): correctness of the fusion-node rank query.

Model (same conventions as `V62/Projection.lean`, self-contained here):
* words are natural numbers (w-bit words are those below `2^w`; nothing needs the bound),
  bits are `Nat.testBit`, and `msb n = Nat.log 2 n`, so `δ(x, y) = msb (x ^^^ y)`;
* `R S` is the set of branching positions `{ msb (x ^^^ y) : x, y ∈ S, x ≠ y }`;
* `proj P x` is the code `π_P(x)`: the bits of `x` at the positions of `P`, packed
  in increasing order of position into a `|P|`-bit integer;
* `rank S x = #{ s ∈ S : s < x }`.

We prove the lemma for any position set `P ⊇ R(S)` (the note uses `P = R(S)`).
-/
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Monotone.Basic

namespace V62.FusionRank

open Finset

/-! ## Definitions -/

/-- Most significant bit position of a positive natural number. -/
def msb (n : ℕ) : ℕ := Nat.log 2 n

/-- Branching positions `R(S) = { msb (x xor y) : x, y ∈ S, x ≠ y }`. -/
def R (S : Finset ℕ) : Finset ℕ :=
  ((S ×ˢ S).filter (fun q => q.1 ≠ q.2)).image (fun q => msb (q.1 ^^^ q.2))

/-- Index of a position `p` inside `P` (number of positions of `P` below `p`). -/
def pos (P : Finset ℕ) (p : ℕ) : ℕ := (P.filter (· < p)).card

/-- The code `π_P(x)`: the bits of `x` at the positions of `P`, packed. -/
def proj (P : Finset ℕ) (x : ℕ) : ℕ :=
  ∑ p ∈ P.filter (fun p => x.testBit p), 2 ^ pos P p

/-- `rank(x) = #{ s ∈ S : s < x }`. -/
def rank (S : Finset ℕ) (x : ℕ) : ℕ := (S.filter (· < x)).card

/-- `d* = min_{s ∈ S} δ(x, s)`. -/
def dstar (S : Finset ℕ) (hS : S.Nonempty) (x : ℕ) : ℕ := S.inf' hS (fun s => msb (x ^^^ s))

/-- The probe word `e` of step 3: with `hi = (x >> (d+1)) << (d+1)`,
`e = hi | (2^d - 1)` if bit `d` of `x` is 1, and `e = hi | 2^d` otherwise. -/
def probe (x d : ℕ) : ℕ :=
  if x.testBit d then ((x >>> (d + 1)) <<< (d + 1)) ||| (2 ^ d - 1)
  else ((x >>> (d + 1)) <<< (d + 1)) ||| 2 ^ d

/-- The count of step 3: `#{t : c_t ≤ π(e)}` if `x_d = 1`, `#{t : c_t < π(e)}` if `x_d = 0`. -/
def fusionCount (S P : Finset ℕ) (x d : ℕ) : ℕ :=
  if x.testBit d then (S.filter (fun s => proj P s ≤ proj P (probe x d))).card
  else (S.filter (fun s => proj P s < proj P (probe x d))).card

/-- `y⁻`: an element of `S` with the largest code `≤ π(x)`. -/
def IsLowerNbr (S P : Finset ℕ) (x y : ℕ) : Prop :=
  y ∈ S ∧ proj P y ≤ proj P x ∧ ∀ s ∈ S, proj P s ≤ proj P x → proj P s ≤ proj P y

/-- `y⁺`: an element of `S` with the smallest code `> π(x)`. -/
def IsUpperNbr (S P : Finset ℕ) (x y : ℕ) : Prop :=
  y ∈ S ∧ proj P x < proj P y ∧ ∀ s ∈ S, proj P x < proj P s → proj P y ≤ proj P s

/-! ## Bit lemmas -/

lemma mem_R {A : Finset ℕ} {x y : ℕ} (hx : x ∈ A) (hy : y ∈ A) (hxy : x ≠ y) :
    msb (x ^^^ y) ∈ R A := by
  unfold R
  exact mem_image.2 ⟨(x, y), mem_filter.2 ⟨mem_product.2 ⟨hx, hy⟩, hxy⟩, rfl⟩

lemma xor_ne_zero {x y : ℕ} (h : x ≠ y) : x ^^^ y ≠ 0 := by
  intro h0
  apply h
  apply Nat.eq_of_testBit_eq
  intro i
  have := congrArg (fun n => n.testBit i) h0
  simp only [Nat.testBit_xor, Nat.zero_testBit] at this
  cases hx : x.testBit i <;> cases hy : y.testBit i <;> simp_all

lemma testBit_msb {n : ℕ} (hn : n ≠ 0) : n.testBit (msb n) = true := by
  by_contra h
  have h' : n.testBit (msb n) = false := by simpa using h
  have hlt : n < 2 ^ msb n := by
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h'
    · apply Nat.testBit_lt_two_pow
      calc n < 2 ^ (msb n).succ := Nat.lt_pow_succ_log_self Nat.one_lt_two n
        _ ≤ 2 ^ i := Nat.pow_le_pow_right Nat.two_pos hi
  exact absurd (Nat.pow_log_le_self 2 hn) (not_le.2 hlt)

lemma testBit_above_msb (n : ℕ) {i : ℕ} (hi : msb n < i) : n.testBit i = false := by
  apply Nat.testBit_lt_two_pow
  calc n < 2 ^ (msb n).succ := Nat.lt_pow_succ_log_self Nat.one_lt_two n
    _ ≤ 2 ^ i := Nat.pow_le_pow_right Nat.two_pos hi

/-- Two words agree on every bit above `msb (x xor y)`. -/
lemma agree_above_msb_xor (x y : ℕ) {i : ℕ} (hi : msb (x ^^^ y) < i) :
    x.testBit i = y.testBit i := by
  have := testBit_above_msb (x ^^^ y) hi
  rw [Nat.testBit_xor] at this
  cases hx : x.testBit i <;> cases hy : y.testBit i <;> simp_all

/-- Distinct words differ at `msb (x xor y)`. -/
lemma differ_at_msb_xor {x y : ℕ} (h : x ≠ y) :
    x.testBit (msb (x ^^^ y)) ≠ y.testBit (msb (x ^^^ y)) := by
  have hd := testBit_msb (xor_ne_zero h)
  rw [Nat.testBit_xor] at hd
  intro heq
  rw [heq] at hd
  simp at hd

/-- Characterisation of `δ`: if `x, y` differ at `d` and agree above `d`, then `δ(x,y) = d`. -/
lemma msb_xor_eq {x y d : ℕ} (hd : x.testBit d ≠ y.testBit d)
    (hag : ∀ j, d < j → x.testBit j = y.testBit j) : msb (x ^^^ y) = d := by
  have hne : x ≠ y := by rintro rfl; exact hd rfl
  rcases lt_trichotomy (msb (x ^^^ y)) d with h | h | h
  · exact absurd (agree_above_msb_xor x y h) hd
  · exact h
  · exact absurd (hag _ h) (differ_at_msb_xor hne)

/-- Comparison by the highest differing bit. -/
lemma lt_of_bits {x y d : ℕ} (hx : x.testBit d = false) (hy : y.testBit d = true)
    (hag : ∀ j, d < j → x.testBit j = y.testBit j) : x < y :=
  Nat.lt_of_testBit d hx hy hag

/-! ## Code lemmas -/

/-- Packing all of `Q` with weights `2 ^ pos` gives less than `2 ^ |Q|`. -/
lemma sum_two_pow_pos_lt (Q : Finset ℕ) : ∑ p ∈ Q, 2 ^ pos Q p < 2 ^ Q.card := by
  induction Q using Finset.induction_on_max with
  | empty => simp
  | insert a s hlt ih =>
    have ha : a ∉ s := fun h => lt_irrefl a (hlt a h)
    rw [sum_insert ha, card_insert_of_notMem ha]
    have hra : pos (insert a s) a = s.card := by
      unfold pos
      rw [filter_insert, ite_eq_right (lt_irrefl a), filter_true_of_mem hlt]
    have hrs : ∑ p ∈ s, 2 ^ pos (insert a s) p = ∑ p ∈ s, 2 ^ pos s p := by
      apply sum_congr rfl
      intro p hp
      unfold pos
      rw [filter_insert, ite_eq_right (not_lt.2 (hlt p hp).le)]
    rw [hra, hrs, pow_succ]
    omega

/-- **Code comparison at a position of `P`.** If `x` and `y` agree on all bits above `d`,
`d ∈ P`, `x_d = 0` and `y_d = 1`, then `π_P(x) < π_P(y)`. -/
theorem proj_lt_of_bits {P : Finset ℕ} {x y d : ℕ} (hd : d ∈ P)
    (hx0 : x.testBit d = false) (hy1 : y.testBit d = true)
    (hagree : ∀ i, d < i → x.testBit i = y.testBit i) :
    proj P x < proj P y := by
  let g : ℕ → ℕ → ℕ := fun z p => if z.testBit p then 2 ^ pos P p else 0
  have hproj : ∀ z, proj P z = ∑ p ∈ P, g z p := fun z => by
    unfold proj; rw [sum_filter]
  have hsplit : ∀ z, ∑ p ∈ P, g z p =
      ∑ p ∈ P.filter (· < d), g z p + ∑ p ∈ P.filter (fun p => ¬ p < d), g z p :=
    fun z => (sum_filter_add_sum_filter_not P (· < d) (g z)).symm
  have hdmem : d ∈ P.filter (fun p => ¬ p < d) := mem_filter.2 ⟨hd, lt_irrefl d⟩
  have hhigh : ∀ z, ∑ p ∈ P.filter (fun p => ¬ p < d), g z p =
      g z d + ∑ p ∈ (P.filter (fun p => ¬ p < d)).erase d, g z p :=
    fun z => (add_sum_erase _ _ hdmem).symm
  have hsame : ∑ p ∈ (P.filter (fun p => ¬ p < d)).erase d, g x p =
      ∑ p ∈ (P.filter (fun p => ¬ p < d)).erase d, g y p := by
    apply sum_congr rfl
    intro p hp
    have hp' := mem_erase.1 hp
    have hgt : d < p := lt_of_le_of_ne (not_lt.1 (mem_filter.1 hp'.2).2) (Ne.symm hp'.1)
    simp only [g, hagree p hgt]
  have hlow : ∑ p ∈ P.filter (· < d), g x p < 2 ^ pos P d := by
    set Q := P.filter (· < d)
    have h1 : ∑ p ∈ Q, g x p ≤ ∑ p ∈ Q, 2 ^ pos P p := by
      apply sum_le_sum
      intro p _
      simp only [g]
      split_ifs <;> simp
    have h2 : ∑ p ∈ Q, 2 ^ pos P p = ∑ p ∈ Q, 2 ^ pos Q p := by
      apply sum_congr rfl
      intro p hp
      have hpd : p < d := (mem_filter.1 hp).2
      unfold pos
      congr 2
      ext q
      simp only [Q, mem_filter]
      constructor
      · rintro ⟨hq, hqp⟩; exact ⟨⟨hq, lt_trans hqp hpd⟩, hqp⟩
      · rintro ⟨⟨hq, _⟩, hqp⟩; exact ⟨hq, hqp⟩
    have h3 := sum_two_pow_pos_lt Q
    exact lt_of_le_of_lt (h1.trans_eq h2) h3
  have hgx : g x d = 0 := by simp [g, hx0]
  have hgy : g y d = 2 ^ pos P d := by simp [g, hy1]
  rw [hproj, hproj, hsplit, hsplit, hhigh, hhigh, hgx, hgy, hsame]
  omega

/-- **Code monotonicity under bit inclusion on `P`.** -/
theorem proj_le_of_subset {P : Finset ℕ} {x y : ℕ}
    (h : ∀ i ∈ P, x.testBit i = true → y.testBit i = true) : proj P x ≤ proj P y := by
  unfold proj
  apply sum_le_sum_of_subset
  intro i hi
  rw [mem_filter] at hi ⊢
  exact ⟨hi.1, h i hi.1 hi.2⟩

/-- **v48 Lemma 2.** If `R(S) ⊆ P` then `π_P` is strictly increasing on `S`. -/
theorem proj_strictMonoOn {S P : Finset ℕ} (hR : R S ⊆ P) :
    StrictMonoOn (proj P) (S : Set ℕ) := by
  intro x hx y hy hxy
  have hne := hxy.ne
  have hdiff := differ_at_msb_xor hne
  have hag := fun i (hi : msb (x ^^^ y) < i) => agree_above_msb_xor x y hi
  have hmem := hR (mem_R hx hy hne)
  cases hxb : x.testBit (msb (x ^^^ y))
  · have hyb : y.testBit (msb (x ^^^ y)) = true := by
      cases h : y.testBit (msb (x ^^^ y)) <;> simp_all
    exact proj_lt_of_bits hmem hxb hyb hag
  · have hyb : y.testBit (msb (x ^^^ y)) = false := by
      cases h : y.testBit (msb (x ^^^ y)) <;> simp_all
    exact absurd (lt_of_bits hyb hxb (fun j hj => (hag j hj).symm)) (not_lt.2 hxy.le)

/-! ## The probe word -/

/-- Bits of the probe word: `x`'s bits above `d`, then `¬x_d` at `d`, then `x_d` below `d`. -/
theorem testBit_probe (x d j : ℕ) :
    (probe x d).testBit j =
      if d < j then x.testBit j else if j = d then !x.testBit d else x.testBit d := by
  unfold probe
  by_cases hxd : x.testBit d
  · simp only [hxd, if_true, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
      Nat.testBit_two_pow_sub_one, Bool.not_true]
    rcases lt_trichotomy d j with h | h | h
    · have h1 : j ≥ d + 1 := h
      have h2 : d + 1 + (j - (d + 1)) = j := by omega
      simp [h, h1, h2, show ¬ j < d by omega]
    · subst h; simp
    · simp [h, show ¬ d < j by omega, show j ≠ d by omega, show ¬ j ≥ d + 1 by omega]
  · simp only [Bool.not_eq_true] at hxd
    simp only [hxd, Bool.false_eq_true, if_false, Nat.testBit_or, Nat.testBit_shiftLeft,
      Nat.testBit_shiftRight, Nat.testBit_two_pow, Bool.not_false]
    rcases lt_trichotomy d j with h | h | h
    · have h1 : j ≥ d + 1 := h
      have h2 : d + 1 + (j - (d + 1)) = j := by omega
      simp [h, h1, h2, show d ≠ j by omega]
    · subst h; simp
    · simp [h, show ¬ d < j by omega, show j ≠ d by omega, show ¬ j ≥ d + 1 by omega,
        show d ≠ j by omega]

lemma probe_agree (x d : ℕ) : ∀ j, d < j → (probe x d).testBit j = x.testBit j := by
  intro j hj
  rw [testBit_probe, if_pos hj]

/-! ## Structure around `d*` (proof of Lemma 4, parts (a)-(c)) -/

section Main

variable {S P : Finset ℕ} {x : ℕ}

lemma dstar_le (hS : S.Nonempty) {s : ℕ} (hs : s ∈ S) : dstar S hS x ≤ msb (x ^^^ s) :=
  inf'_le _ hs

lemma exists_dstar (hS : S.Nonempty) : ∃ b ∈ S, msb (x ^^^ b) = dstar S hS x := by
  obtain ⟨b, hb, h⟩ := exists_mem_eq_inf' hS (fun s => msb (x ^^^ s))
  exact ⟨b, hb, h.symm⟩

/-- Elements of `S` agreeing with `x` above `d*` (the block `B`) differ from `x` at `d*`. -/
lemma block_differ (hx : x ∉ S) (hS : S.Nonempty) {s : ℕ} (hs : s ∈ S)
    (hag : ∀ j, dstar S hS x < j → s.testBit j = x.testBit j) :
    s.testBit (dstar S hS x) ≠ x.testBit (dstar S hS x) := by
  intro heq
  have hne : x ≠ s := fun h => hx (h ▸ hs)
  have hle := dstar_le (x := x) hS hs
  rcases Nat.eq_or_lt_of_le hle with h | h
  · exact differ_at_msb_xor hne (h ▸ heq.symm)
  · exact differ_at_msb_xor hne (hag _ h).symm

/-- An element of `S` lies in the block iff `δ(x, s) = d*`. -/
lemma msb_eq_dstar_of_block (hx : x ∉ S) (hS : S.Nonempty) {s : ℕ} (hs : s ∈ S)
    (hag : ∀ j, dstar S hS x < j → s.testBit j = x.testBit j) :
    msb (x ^^^ s) = dstar S hS x :=
  msb_xor_eq (fun h => block_differ hx hS hs hag h.symm) (fun j hj => (hag j hj).symm)

/-- **Part (a).** An element `s ∈ S` outside the block compares with every word `z`
that agrees with `x` above `d*` exactly as it compares with `x`, both as words and
as codes. -/
theorem outside_block (hR : R S ⊆ P) (hx : x ∉ S) (hS : S.Nonempty) {s : ℕ} (hs : s ∈ S)
    (hout : ∃ j, dstar S hS x < j ∧ s.testBit j ≠ x.testBit j)
    {z : ℕ} (hz : ∀ j, dstar S hS x < j → z.testBit j = x.testBit j) :
    (s < x ∧ proj P s < proj P z) ∨ (x < s ∧ proj P z < proj P s) := by
  set d := dstar S hS x with hd_def
  obtain ⟨j, hj, hsj⟩ := hout
  have hne : s ≠ x := fun h => hx (h ▸ hs)
  set e := msb (s ^^^ x) with he_def
  have hdiff : s.testBit e ≠ x.testBit e := differ_at_msb_xor hne
  have hag : ∀ i, e < i → s.testBit i = x.testBit i := fun i hi => agree_above_msb_xor s x hi
  have hje : j ≤ e := by
    by_contra h
    exact hsj (hag j (lt_of_not_ge h))
  have hde : d < e := lt_of_lt_of_le hj hje
  obtain ⟨b, hb, hbd⟩ := exists_dstar (x := x) hS
  have hbag : ∀ i, d < i → b.testBit i = x.testBit i := fun i hi =>
    (agree_above_msb_xor x b (by rw [hbd]; exact hi)).symm
  have hsb : msb (s ^^^ b) = e := by
    apply msb_xor_eq
    · rw [hbag e hde]; exact hdiff
    · intro i hi; rw [hbag i (lt_trans hde hi)]; exact hag i hi
  have hsb_ne : s ≠ b := by
    intro h
    apply hdiff
    rw [h, hbag e hde]
  have heP : e ∈ P := hR (hsb ▸ mem_R hs hb hsb_ne)
  have hze : z.testBit e = x.testBit e := hz e hde
  have hzag : ∀ i, e < i → s.testBit i = z.testBit i := fun i hi => by
    rw [hz i (lt_trans hde hi)]; exact hag i hi
  cases hse : s.testBit e
  · have hxe : x.testBit e = true := by
      cases h : x.testBit e <;> simp_all
    left
    exact ⟨lt_of_bits hse hxe hag, proj_lt_of_bits heP hse (hze.trans hxe) hzag⟩
  · have hxe : x.testBit e = false := by
      cases h : x.testBit e <;> simp_all
    right
    exact ⟨lt_of_bits hxe hse (fun i hi => (hag i hi).symm),
      proj_lt_of_bits heP (hze.trans hxe) hse (fun i hi => (hzag i hi).symm)⟩

/-- **Part (c): the count.** For `x ∉ S`, with `d = d*`, the procedure's count is `rank(x)`. -/
theorem rank_eq_fusionCount_dstar (hR : R S ⊆ P) (hx : x ∉ S) (hS : S.Nonempty) :
    rank S x = fusionCount S P x (dstar S hS x) := by
  set d := dstar S hS x with hd_def
  have hpz := probe_agree x d
  unfold rank fusionCount
  by_cases hxd : x.testBit d
  · rw [if_pos hxd]
    congr 1
    apply filter_congr
    intro s hs
    by_cases hin : ∀ j, d < j → s.testBit j = x.testBit j
    · have hsd : s.testBit d = false := by
        have := block_differ hx hS hs hin
        cases h : s.testBit d <;> simp_all
      have hlt : s < x := lt_of_bits hsd hxd hin
      have hle : proj P s ≤ proj P (probe x d) := by
        apply proj_le_of_subset
        intro i _ hi
        rw [testBit_probe]
        rcases lt_trichotomy d i with h | h | h
        · rw [if_pos h, ← hin i h]; exact hi
        · subst h; simp_all
        · rw [if_neg (by omega), if_neg (by omega)]; exact hxd
      exact ⟨fun _ => hle, fun _ => hlt⟩
    · push_neg at hin
      rcases outside_block (P := P) hR hx hS hs hin hpz with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨fun _ => h2.le, fun _ => h1⟩
      · exact ⟨fun h => absurd (lt_trans h h1) (lt_irrefl _),
          fun h => absurd (lt_of_le_of_lt h h2) (lt_irrefl _)⟩
  · rw [if_neg hxd]
    simp only [Bool.not_eq_true] at hxd
    congr 1
    apply filter_congr
    intro s hs
    by_cases hin : ∀ j, d < j → s.testBit j = x.testBit j
    · have hsd : s.testBit d = true := by
        have := block_differ hx hS hs hin
        cases h : s.testBit d <;> simp_all
      have hgt : x < s := lt_of_bits hxd hsd (fun j hj => (hin j hj).symm)
      have hle : proj P (probe x d) ≤ proj P s := by
        apply proj_le_of_subset
        intro i _ hi
        rw [testBit_probe] at hi
        rcases lt_trichotomy d i with h | h | h
        · rw [if_pos h] at hi; rw [hin i h]; exact hi
        · subst h; exact hsd
        · rw [if_neg (by omega), if_neg (by omega)] at hi; simp_all
      exact ⟨fun h => absurd (lt_trans h hgt) (lt_irrefl _),
        fun h => absurd (lt_of_lt_of_le h hle) (lt_irrefl _)⟩
    · push_neg at hin
      rcases outside_block (P := P) hR hx hS hs hin hpz with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨fun _ => h2, fun _ => h1⟩
      · exact ⟨fun h => absurd (lt_trans h h1) (lt_irrefl _),
          fun h => absurd (lt_trans h h2) (lt_irrefl _)⟩

/-- **Part (b).** For `x ∉ S`, one of the code-neighbours `y⁻`, `y⁺` exists and has
`δ(x, y) = d*`. -/
theorem exists_nbr_dstar (hR : R S ⊆ P) (hx : x ∉ S) (hS : S.Nonempty) :
    ∃ y, (IsLowerNbr S P x y ∨ IsUpperNbr S P x y) ∧ msb (x ^^^ y) = dstar S hS x := by
  set d := dstar S hS x with hd_def
  obtain ⟨b, hb, hbd⟩ := exists_dstar (x := x) hS
  have hbag : ∀ i, d < i → b.testBit i = x.testBit i := fun i hi =>
    (agree_above_msb_xor x b (by rw [hbd]; exact hi)).symm
  have hxag : ∀ i, d < i → x.testBit i = x.testBit i := fun _ _ => rfl
  by_cases hlow : ∃ c ∈ S, (∀ j, d < j → c.testBit j = x.testBit j) ∧ proj P c ≤ proj P x
  · obtain ⟨c, hc, hcag, hcx⟩ := hlow
    have hne : (S.filter (fun s => proj P s ≤ proj P x)).Nonempty :=
      ⟨c, mem_filter.2 ⟨hc, hcx⟩⟩
    obtain ⟨y, hyL, hymax⟩ := exists_max_image _ (proj P) hne
    obtain ⟨hy, hyx⟩ := mem_filter.1 hyL
    have hnbr : IsLowerNbr S P x y :=
      ⟨hy, hyx, fun s hs hsx => hymax s (mem_filter.2 ⟨hs, hsx⟩)⟩
    refine ⟨y, Or.inl hnbr, ?_⟩
    by_cases hin : ∀ j, d < j → y.testBit j = x.testBit j
    · exact msb_eq_dstar_of_block hx hS hy hin
    · exfalso
      push_neg at hin
      have hcy := hymax c (mem_filter.2 ⟨hc, hcx⟩)
      rcases outside_block (P := P) hR hx hS hy hin hcag with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact absurd (lt_of_lt_of_le h2 hcy) (lt_irrefl _)
      · rcases outside_block (P := P) hR hx hS hy hin hxag with ⟨h1', _⟩ | ⟨_, h2'⟩
        · exact absurd (lt_trans h1 h1') (lt_irrefl _)
        · exact absurd (lt_of_lt_of_le h2' hyx) (lt_irrefl _)
  · push_neg at hlow
    have hbx : proj P x < proj P b := hlow b hb hbag
    have hne : (S.filter (fun s => proj P x < proj P s)).Nonempty :=
      ⟨b, mem_filter.2 ⟨hb, hbx⟩⟩
    obtain ⟨y, hyU, hymin⟩ := exists_min_image _ (proj P) hne
    obtain ⟨hy, hyx⟩ := mem_filter.1 hyU
    have hnbr : IsUpperNbr S P x y :=
      ⟨hy, hyx, fun s hs hsx => hymin s (mem_filter.2 ⟨hs, hsx⟩)⟩
    refine ⟨y, Or.inr hnbr, ?_⟩
    by_cases hin : ∀ j, d < j → y.testBit j = x.testBit j
    · exact msb_eq_dstar_of_block hx hS hy hin
    · exfalso
      push_neg at hin
      have hyb := hymin b (mem_filter.2 ⟨hb, hbx⟩)
      rcases outside_block (P := P) hR hx hS hy hin hbag with ⟨h1, _⟩ | ⟨_, h2⟩
      · rcases outside_block (P := P) hR hx hS hy hin hxag with ⟨_, h2'⟩ | ⟨h1', _⟩
        · exact absurd (lt_trans h2' hyx) (lt_irrefl _)
        · exact absurd (lt_trans h1 h1') (lt_irrefl _)
      · exact absurd (lt_of_lt_of_le h2 hyb) (lt_irrefl _)

/-- **v48 Lemma 4, steps 2-3 (x ∉ S).** If `d` is the minimum of `δ(x, y)` over the existing
code-neighbours `y ∈ {y⁻, y⁺}` of `x`, then `rank(x)` equals the step-3 count
`fusionCount S P x d`, which uses only `π_P(probe x d)` and the codes of `S`. -/
theorem fusion_rank (hR : R S ⊆ P) (hx : x ∉ S) (d : ℕ)
    (hd : ∃ y, (IsLowerNbr S P x y ∨ IsUpperNbr S P x y) ∧ msb (x ^^^ y) = d)
    (hmin : ∀ y, (IsLowerNbr S P x y ∨ IsUpperNbr S P x y) → d ≤ msb (x ^^^ y)) :
    rank S x = fusionCount S P x d := by
  obtain ⟨y0, hy0, rfl⟩ := hd
  have hy0S : y0 ∈ S := by rcases hy0 with h | h <;> exact h.1
  have hS : S.Nonempty := ⟨y0, hy0S⟩
  have heq : msb (x ^^^ y0) = dstar S hS x := by
    apply le_antisymm
    · obtain ⟨y, hy, hyd⟩ := exists_nbr_dstar (P := P) hR hx hS
      exact hyd ▸ hmin y hy
    · exact dstar_le hS hy0S
  rw [heq]
  exact rank_eq_fusionCount_dstar hR hx hS

/-- **v48 Lemma 4, step 1 (x ∈ S).** If `x ∈ S` then `x` is its own lower code-neighbour
`y⁻` (it is the unique one), and `rank(x)` is the number of codes below `π_P(x)`. -/
theorem fusion_rank_mem (hR : R S ⊆ P) (hx : x ∈ S) :
    IsLowerNbr S P x x ∧ (∀ y, IsLowerNbr S P x y → y = x) ∧
      rank S x = (S.filter (fun s => proj P s < proj P x)).card := by
  have hmono := proj_strictMonoOn (S := S) hR
  refine ⟨⟨hx, le_rfl, fun _ _ h => h⟩, ?_, ?_⟩
  · rintro y ⟨hy, hyx, hmax⟩
    exact hmono.injOn hy hx (le_antisymm hyx (hmax x hx le_rfl))
  · unfold rank
    congr 1
    apply filter_congr
    intro s hs
    exact (hmono.lt_iff_lt hs hx).symm

/-- Step 1's test is exact: if `x ∉ S` then no code-neighbour equals `x`. -/
theorem nbr_ne_of_not_mem (hx : x ∉ S) {y : ℕ}
    (hy : IsLowerNbr S P x y ∨ IsUpperNbr S P x y) : y ≠ x := by
  rintro rfl
  rcases hy with h | h <;> exact hx h.1

end Main

end V62.FusionRank

#print axioms V62.FusionRank.proj_strictMonoOn
#print axioms V62.FusionRank.testBit_probe
#print axioms V62.FusionRank.outside_block
#print axioms V62.FusionRank.rank_eq_fusionCount_dstar
#print axioms V62.FusionRank.exists_nbr_dstar
#print axioms V62.FusionRank.fusion_rank
#print axioms V62.FusionRank.fusion_rank_mem
#print axioms V62.FusionRank.nbr_ne_of_not_mem
