import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.ENat.Basic

/-!
# Lemma REAL (v65, explorer "gap_ht_deep_split_check"): the median-pass invariant

Deterministic core of the claim about the pass of Han-Thorup Lemma 13 (d) => (a).

## Model

Keys are distinct natural numbers.  A *part* (`Cell`) is the set of keys seen so far that lie in
a half-open interval `[lo, hi)` between two consecutive splitters (`hi = ⊤` for the last part).
The state is the list of parts in increasing order; it starts as the single part `[0, ⊤)` with
no keys.

* `InsertStep x`: a key `x` that is not yet present arrives and is put in a part whose interval
  contains it.
* `SplitStep θ`: a part with `S ≥ θ` keys is split at its median `z` (the key with exactly
  `⌊S/2⌋` keys of the part below it, i.e. 0-based rank `⌊S/2⌋`); `z` and `z+1` become splitters,
  so the part `[lo, hi)` is replaced by `[lo, z)`, the *median part* `[z, z+1) = {z}` and
  `[z+1, hi)`.

`Run θ n k s`: `s` is reachable by `n` insertions and `k` splits, in **any** interleaving.
`Pass θ B bs k s`: the batch discipline of the paper (the keys of the batches `bs`, each of at
most `B` keys, are inserted batch by batch; after each batch parts are split until none has
`θ` or more keys).  Every `Pass` is a `Run` whose final state has no part with `θ` or more keys.

## Results (`h = ⌈θ/2⌉ - 1 = (θ+1)/2 - 1`)

For `3 ≤ θ ≤ n` (so in particular for the claim's `5 ≤ θ ≤ n`), at the end of a pass, for all
key values, all arrival orders and all batch sizes:

* (i)  every part is a median part `{z}` or has between `h` and `θ - 1` keys;
* (ii) between two median parts there is a non-median part (with at least `h` keys);
* (iii) the number of splits `k` satisfies `(k+1) * h + k ≤ n`, hence `k ≤ n / h`.

(`final_part_sizes`, `between_medians`, `split_count` need only `θ ≥ 2`; `split_count_div`
needs `θ ≥ 3` so that `h ≥ 1`.  `lemma_REAL` is the claim as stated, for `θ ≥ 5`, where `h ≥ 2`.
The bound `B ≤ θ` on the batch size is not used.)

Also: the intervals of the parts tile `[0, ∞)` and every key lies in the interval of its part
(`Run.wf`); a pass exists for every sequence of batches of distinct keys (`pass_exists`), so the
statements are not vacuous; and with `θ = ⌈4 n^(5/6)⌉`, `n ≥ 4096`, written without real numbers,
every non-median part size `S` satisfies `2 n^(5/6) ≤ S + 1` and `S < 4 n^(5/6)`
(`corollary_PASS`).  The log-size reformulation with `o(1)` is not formalized.
-/

namespace V65.REAL

/-- A part: the keys seen so far in the interval `[lo, hi)`; `med` marks a median part. -/
structure Cell where
  lo : ℕ
  hi : ℕ∞
  keys : Finset ℕ
  med : Bool

/-- The initial part `[0, ∞)` with no keys. -/
def Cell.init : Cell := ⟨0, ⊤, ∅, false⟩

/-- Left part of a split at `z`. -/
def Cell.left (c : Cell) (z : ℕ) : Cell := ⟨c.lo, (z : ℕ), c.keys.filter (· < z), false⟩

/-- The median part `[z, z+1) = {z}`. -/
def Cell.mid (z : ℕ) : Cell := ⟨z, ((z + 1 : ℕ) : ℕ∞), {z}, true⟩

/-- Right part of a split at `z`. -/
def Cell.right (c : Cell) (z : ℕ) : Cell := ⟨z + 1, c.hi, c.keys.filter (z < ·), false⟩

/-- `z` is the median of `P` in the sense of the pass: the key of 0-based rank `⌊|P|/2⌋`. -/
def IsMedian (P : Finset ℕ) (z : ℕ) : Prop :=
  z ∈ P ∧ (P.filter (· < z)).card = P.card / 2

/-- A new key `x` (not present in any part) is put in a part whose interval contains it. -/
def InsertStep (x : ℕ) (s s' : List Cell) : Prop :=
  ∃ pre c post, s = pre ++ c :: post ∧ (∀ d ∈ s, x ∉ d.keys) ∧ c.lo ≤ x ∧ (x : ℕ∞) < c.hi ∧
    s' = pre ++ ⟨c.lo, c.hi, insert x c.keys, c.med⟩ :: post

/-- A part with at least `θ` keys is split at its median `z`; `z`, `z+1` become splitters. -/
def SplitStep (θ : ℕ) (s s' : List Cell) : Prop :=
  ∃ pre c post z, s = pre ++ c :: post ∧ θ ≤ c.keys.card ∧ IsMedian c.keys z ∧
    s' = pre ++ c.left z :: Cell.mid z :: c.right z :: post

/-- States reachable by `n` insertions and `k` splits, in any interleaving. -/
inductive Run (θ : ℕ) : ℕ → ℕ → List Cell → Prop
  | init : Run θ 0 0 [Cell.init]
  | insert {n k s s'} (x : ℕ) : Run θ n k s → InsertStep x s s' → Run θ (n + 1) k s'
  | split {n k s s'} : Run θ n k s → SplitStep θ s s' → Run θ n (k + 1) s'

/-- No part has `θ` or more keys. -/
def NoBig (θ : ℕ) (s : List Cell) : Prop := ∀ c ∈ s, c.keys.card < θ

/-! ### Finset facts -/

theorem card_split {P : Finset ℕ} {z : ℕ} (hz : z ∈ P) :
    (P.filter (· < z)).card + 1 + (P.filter (z < ·)).card = P.card := by
  have h1 := Finset.card_filter_add_card_filter_not (s := P) (fun y => y < z)
  have h2 : P.filter (fun y => ¬ y < z) = insert z (P.filter (z < ·)) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hy, h⟩
      rcases Nat.lt_or_ge z y with h' | h'
      · exact Or.inr ⟨hy, h'⟩
      · exact Or.inl (by omega)
    · rintro (rfl | ⟨hy, h⟩)
      · exact ⟨hz, by omega⟩
      · exact ⟨hy, by omega⟩
  have h3 : z ∉ P.filter (z < ·) := by simp
  rw [h2, Finset.card_insert_of_notMem h3] at h1
  omega

/-! ### Alternation of non-median and median parts -/

/-- `Alt false s`: the parts are alternately non-median, median, ..., non-median. -/
def Alt : Bool → List Cell → Prop
  | e, [] => e = true
  | e, c :: l => c.med = e ∧ Alt (!e) l

theorem Alt.replace {c c' : Cell} {post : List Cell} (hc : c'.med = c.med) :
    ∀ {e : Bool} {pre : List Cell}, Alt e (pre ++ c :: post) → Alt e (pre ++ c' :: post)
  | _, [], h => ⟨hc.trans h.1, h.2⟩
  | _, _ :: _, h => ⟨h.1, Alt.replace hc h.2⟩

theorem Alt.split {c l m r : Cell} {post : List Cell} (hc : c.med = false)
    (hl : l.med = false) (hm : m.med = true) (hr : r.med = false) :
    ∀ {e : Bool} {pre : List Cell}, Alt e (pre ++ c :: post) → Alt e (pre ++ l :: m :: r :: post)
  | e, [], h => by
    have h1 : c.med = e := h.1
    have h2 : Alt (!e) post := h.2
    have he : e = false := by rw [← h1, hc]
    subst he
    exact ⟨hl, hm, hr, h2⟩
  | _, _ :: _, h => ⟨h.1, Alt.split hc hl hm hr h.2⟩

theorem Alt.drop : ∀ {e : Bool} {pre l : List Cell}, Alt e (pre ++ l) → ∃ e', Alt e' l
  | e, [], _, h => ⟨e, h⟩
  | _, _ :: _, _, h => Alt.drop h.2

/-! ### Counting -/

theorem count_add (s : List Cell) :
    s.countP (fun c => c.med) + s.countP (fun c => !c.med) = s.length := by
  induction s with
  | nil => rfl
  | cons c s ih =>
    cases hm : c.med <;> simp [hm] <;> omega

theorem sum_lower {h : ℕ} : ∀ s : List Cell,
    (∀ c ∈ s, c.med = true → c.keys.card = 1) →
    (∀ c ∈ s, c.med = false → h ≤ c.keys.card) →
    s.countP (fun c => c.med) + s.countP (fun c => !c.med) * h ≤
      (s.map fun c => c.keys.card).sum
  | [], _, _ => by simp
  | c :: s, h1, h2 => by
    have ih := sum_lower s (fun d hd => h1 d (List.mem_cons_of_mem _ hd))
      (fun d hd => h2 d (List.mem_cons_of_mem _ hd))
    cases hm : c.med
    · have := h2 c List.mem_cons_self hm
      simp only [List.countP_cons, hm, List.map_cons, List.sum_cons, Bool.not_false,
        Bool.false_eq_true, ite_false, ite_true, Nat.add_zero, Nat.add_mul, Nat.one_mul]
      omega
    · have := h1 c List.mem_cons_self hm
      simp only [List.countP_cons, hm, List.map_cons, List.sum_cons, Bool.not_true,
        Bool.false_eq_true, ite_false, ite_true, Nat.add_zero]
      omega

/-! ### The invariant -/

/-- Invariant of every reachable state. -/
structure Inv (θ n k : ℕ) (s : List Cell) : Prop where
  alt : Alt false s
  med : ∀ c ∈ s, c.med = true → ∃ z : ℕ, c.lo = z ∧ c.hi = ((z + 1 : ℕ) : ℕ∞) ∧ c.keys = {z}
  sum : (s.map fun c => c.keys.card).sum = n
  cmed : s.countP (fun c => c.med) = k
  creg : s.countP (fun c => !c.med) = k + 1
  low : k = 0 ∨ ∀ c ∈ s, c.med = false → (θ + 1) / 2 - 1 ≤ c.keys.card

theorem Inv.init (θ : ℕ) : Inv θ 0 0 [Cell.init] where
  alt := ⟨rfl, rfl⟩
  med := by
    intro c hc hm
    rw [List.mem_singleton] at hc
    subst hc
    cases hm
  sum := by simp [Cell.init]
  cmed := by simp [Cell.init]
  creg := by simp [Cell.init]
  low := Or.inl rfl

theorem Inv.insertStep {θ n k : ℕ} {s s' : List Cell} {x : ℕ} (inv : Inv θ n k s)
    (st : InsertStep x s s') : Inv θ (n + 1) k s' := by
  obtain ⟨pre, c, post, rfl, hfresh, hlo, hhi, rfl⟩ := st
  have hcx : x ∉ c.keys := hfresh c (by simp)
  have hcm : c.med = false := by
    cases hm : c.med
    · rfl
    · exfalso
      obtain ⟨z, h1, h2, h3⟩ := inv.med c (by simp) hm
      rw [h2] at hhi
      have : x < z + 1 := by exact_mod_cast hhi
      have : x = z := by omega
      exact hcx (by rw [h3, this]; exact Finset.mem_singleton_self z)
  refine ⟨Alt.replace (c := c) (c' := ⟨c.lo, c.hi, Insert.insert x c.keys, c.med⟩) rfl inv.alt, ?_, ?_, ?_, ?_, ?_⟩
  · intro d hd hm
    simp only [List.mem_append, List.mem_cons] at hd
    rcases hd with hd | rfl | hd
    · exact inv.med d (by simp [hd]) hm
    · rw [show (Cell.mk c.lo c.hi (Insert.insert x c.keys) c.med).med = c.med from rfl, hcm] at hm
      cases hm
    · exact inv.med d (by simp [hd]) hm
  · have := inv.sum
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at this ⊢
    rw [Finset.card_insert_of_notMem hcx]
    omega
  · have := inv.cmed
    simp only [List.countP_append, List.countP_cons] at this ⊢
    exact this
  · have := inv.creg
    simp only [List.countP_append, List.countP_cons] at this ⊢
    exact this
  · rcases inv.low with h | h
    · exact Or.inl h
    · right
      intro d hd hm
      simp only [List.mem_append, List.mem_cons] at hd
      rcases hd with hd | rfl | hd
      · exact h d (by simp [hd]) hm
      · exact (h c (by simp) hcm).trans (Finset.card_le_card (Finset.subset_insert x c.keys))
      · exact h d (by simp [hd]) hm

theorem Inv.splitStep {θ n k : ℕ} {s s' : List Cell} (hθ : 2 ≤ θ) (inv : Inv θ n k s)
    (st : SplitStep θ s s') : Inv θ n (k + 1) s' := by
  obtain ⟨pre, c, post, z, rfl, hbig, ⟨hz, hmed⟩, rfl⟩ := st
  have hcm : c.med = false := by
    cases hm : c.med
    · rfl
    · exfalso
      obtain ⟨z', -, -, h3⟩ := inv.med c (by simp) hm
      rw [h3, Finset.card_singleton] at hbig
      omega
  have hcard := card_split hz
  refine ⟨inv.alt.split hcm rfl rfl rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro d hd hm
    simp only [List.mem_append, List.mem_cons] at hd
    rcases hd with hd | rfl | rfl | rfl | hd
    · exact inv.med d (by simp [hd]) hm
    · cases hm
    · exact ⟨z, rfl, rfl, rfl⟩
    · cases hm
    · exact inv.med d (by simp [hd]) hm
  · have := inv.sum
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, Cell.left,
      Cell.mid, Cell.right, Finset.card_singleton] at this ⊢
    omega
  · have := inv.cmed
    simp only [List.countP_append, List.countP_cons, Cell.left, Cell.mid, Cell.right, hcm,
      Bool.false_eq_true, ite_false, ite_true] at this ⊢
    omega
  · have := inv.creg
    simp only [List.countP_append, List.countP_cons, Cell.left, Cell.mid, Cell.right, hcm,
      Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_false, ite_true] at this ⊢
    omega
  · right
    have hpp : k = 0 → pre = [] ∧ post = [] := by
      intro hk
      have h1 := count_add (pre ++ c :: post)
      rw [inv.cmed, inv.creg, hk] at h1
      simp only [List.length_append, List.length_cons] at h1
      exact ⟨List.length_eq_zero_iff.mp (by omega), List.length_eq_zero_iff.mp (by omega)⟩
    have hold : ∀ d, d ∈ pre ∨ d ∈ post → d.med = false → (θ + 1) / 2 - 1 ≤ d.keys.card := by
      intro d hd hm
      rcases inv.low with h | h
      · obtain ⟨rfl, rfl⟩ := hpp h
        simp at hd
      · exact h d (by simp only [List.mem_append, List.mem_cons]; tauto) hm
    intro d hd hm
    simp only [List.mem_append, List.mem_cons] at hd
    rcases hd with hd | rfl | rfl | rfl | hd
    · exact hold d (Or.inl hd) hm
    · show (θ + 1) / 2 - 1 ≤ (c.keys.filter (· < z)).card
      omega
    · cases hm
    · show (θ + 1) / 2 - 1 ≤ (c.keys.filter (z < ·)).card
      omega
    · exact hold d (Or.inr hd) hm

theorem Run.inv {θ n k : ℕ} {s : List Cell} (hθ : 2 ≤ θ) (run : Run θ n k s) : Inv θ n k s := by
  induction run with
  | init => exact Inv.init θ
  | insert x _ st ih => exact ih.insertStep st
  | split _ st ih => exact ih.splitStep hθ st

/-! ### Lemma REAL for arbitrary interleavings of insertions and splits -/

section Final

variable {θ n k : ℕ} {s : List Cell}

theorem Run.med_card (hθ : 2 ≤ θ) (run : Run θ n k s) :
    ∀ c ∈ s, c.med = true → c.keys.card = 1 := by
  intro c hc hm
  obtain ⟨z, -, -, h3⟩ := (run.inv hθ).med c hc hm
  rw [h3, Finset.card_singleton]

/-- The number of splits never exceeds the number of keys (every split makes a median part). -/
theorem Run.splits_le (hθ : 2 ≤ θ) (run : Run θ n k s) : k ≤ n := by
  have inv := run.inv hθ
  have h := sum_lower (h := 0) s (run.med_card hθ) (fun _ _ _ => Nat.zero_le _)
  rw [inv.sum, inv.cmed] at h
  omega

/-- The parts are `k + 1` non-median parts alternating with `k` median parts. -/
theorem Run.shape (hθ : 2 ≤ θ) (run : Run θ n k s) :
    s.length = 2 * k + 1 ∧ s.countP (fun c => c.med) = k ∧ Alt false s := by
  have inv := run.inv hθ
  have h1 := count_add s
  rw [inv.cmed, inv.creg] at h1
  exact ⟨by omega, inv.cmed, inv.alt⟩

/-- If `n ≥ θ` and no part has `θ` or more keys, the initial part has been split. -/
theorem Run.splits_pos (hθ : 2 ≤ θ) (hn : θ ≤ n) (run : Run θ n k s) (hfin : NoBig θ s) :
    0 < k := by
  have inv := run.inv hθ
  rcases Nat.eq_zero_or_pos k with hk | hk
  · exfalso
    have hl := (run.shape hθ).1
    rw [hk] at hl
    obtain ⟨c, rfl⟩ := List.length_eq_one_iff.mp hl
    have h2 := inv.sum
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h2
    have := hfin c (by simp)
    omega
  · exact hk

theorem Run.low (hθ : 2 ≤ θ) (hn : θ ≤ n) (run : Run θ n k s) (hfin : NoBig θ s) :
    ∀ c ∈ s, c.med = false → (θ + 1) / 2 - 1 ≤ c.keys.card :=
  (run.inv hθ).low.resolve_left (by have := run.splits_pos hθ hn hfin; omega)

/-- **(i)** Every final part is a one-key median part `[z, z+1) = {z}` or a non-median part with
between `⌈θ/2⌉ - 1` and `θ - 1` keys. -/
theorem final_part_sizes (hθ : 2 ≤ θ) (hn : θ ≤ n) (run : Run θ n k s) (hfin : NoBig θ s) :
    ∀ c ∈ s,
      (c.med = true ∧ ∃ z : ℕ, c.lo = z ∧ c.hi = ((z + 1 : ℕ) : ℕ∞) ∧ c.keys = {z}) ∨
      (c.med = false ∧ (θ + 1) / 2 - 1 ≤ c.keys.card ∧ c.keys.card ≤ θ - 1) := by
  intro c hc
  cases hm : c.med
  · right
    have := hfin c hc
    exact ⟨rfl, run.low hθ hn hfin c hc hm, by omega⟩
  · left
    exact ⟨rfl, (run.inv hθ).med c hc hm⟩

/-- **(ii)** Between two median parts there is a non-median part with at least `⌈θ/2⌉ - 1` keys
(indeed the part right after the first of them). -/
theorem between_medians (hθ : 2 ≤ θ) (hn : θ ≤ n) (run : Run θ n k s) (hfin : NoBig θ s)
    {a mid b : List Cell} {m₁ m₂ : Cell} (hs : s = a ++ m₁ :: (mid ++ m₂ :: b))
    (h₁ : m₁.med = true) (h₂ : m₂.med = true) :
    ∃ c ∈ mid, c.med = false ∧ (θ + 1) / 2 - 1 ≤ c.keys.card := by
  have inv := run.inv hθ
  have low := run.low hθ hn hfin
  subst hs
  obtain ⟨e, he⟩ := Alt.drop inv.alt
  have he1 : m₁.med = e := he.1
  have he2 : Alt (!e) (mid ++ m₂ :: b) := he.2
  rw [← he1, h₁] at he2
  cases mid with
  | nil =>
    have : m₂.med = !true := he2.1
    rw [h₂] at this
    cases this
  | cons c mid =>
    have hc : c.med = false := he2.1
    exact ⟨c, by simp, hc, low c (by simp) hc⟩

/-- **(iii)**, sharp form: the `k + 1` non-median parts have at least `⌈θ/2⌉ - 1` keys each and
the `k` median parts one key each. -/
theorem split_count (hθ : 2 ≤ θ) (hn : θ ≤ n) (run : Run θ n k s) (hfin : NoBig θ s) :
    (k + 1) * ((θ + 1) / 2 - 1) + k ≤ n := by
  have inv := run.inv hθ
  have h := sum_lower s (run.med_card hθ) (run.low hθ hn hfin)
  rw [inv.sum, inv.cmed, inv.creg] at h
  omega

/-- **(iii)** At most `n / (⌈θ/2⌉ - 1)` splits. -/
theorem split_count_div (hθ : 3 ≤ θ) (hn : θ ≤ n) (run : Run θ n k s) (hfin : NoBig θ s) :
    k ≤ n / ((θ + 1) / 2 - 1) := by
  have h := split_count (by omega) hn run hfin
  have hpos : 0 < (θ + 1) / 2 - 1 := by omega
  rw [Nat.le_div_iff_mul_le hpos]
  have h' : k * ((θ + 1) / 2 - 1) ≤ (k + 1) * ((θ + 1) / 2 - 1) :=
    Nat.mul_le_mul_right _ (Nat.le_succ k)
  omega

end Final

/-! ### Well-formedness: the parts tile `[0, ∞)` and hold their keys -/

/-- The intervals of the parts tile `[a, ∞)`. -/
def Tile : ℕ∞ → List Cell → Prop
  | a, [] => a = ⊤
  | a, c :: l => (c.lo : ℕ∞) = a ∧ Tile c.hi l

theorem Tile.replace {c c' : Cell} {post : List Cell} (h1 : c'.lo = c.lo) (h2 : c'.hi = c.hi) :
    ∀ {a : ℕ∞} {pre : List Cell}, Tile a (pre ++ c :: post) → Tile a (pre ++ c' :: post)
  | _, [], h => ⟨by rw [h1]; exact h.1, by rw [h2]; exact h.2⟩
  | _, _ :: _, h => ⟨h.1, Tile.replace h1 h2 h.2⟩

theorem Tile.split {c l m r : Cell} {post : List Cell} (h1 : l.lo = c.lo)
    (h2 : (m.lo : ℕ∞) = l.hi) (h3 : (r.lo : ℕ∞) = m.hi) (h4 : r.hi = c.hi) :
    ∀ {a : ℕ∞} {pre : List Cell}, Tile a (pre ++ c :: post) →
      Tile a (pre ++ l :: m :: r :: post)
  | _, [], h => ⟨by rw [h1]; exact h.1, h2, h3, by rw [h4]; exact h.2⟩
  | _, _ :: _, h => ⟨h.1, Tile.split h1 h2 h3 h4 h.2⟩

/-- In a tiling of `[a, ∞)` every `x ≥ a` lies in the interval of some part. -/
theorem Tile.exists_cell : ∀ {a : ℕ∞} {s : List Cell} {x : ℕ}, Tile a s → a ≤ (x : ℕ∞) →
    ∃ pre c post, s = pre ++ c :: post ∧ c.lo ≤ x ∧ (x : ℕ∞) < c.hi
  | a, [], x, h, hx => by
    have h' : a = ⊤ := h
    rw [h'] at hx
    exact absurd hx (by simp)
  | a, c :: l, x, h, hx => by
    have h1 : (c.lo : ℕ∞) = a := h.1
    have h2 : Tile c.hi l := h.2
    by_cases hc : (x : ℕ∞) < c.hi
    · rw [← h1] at hx
      exact ⟨[], c, l, rfl, by exact_mod_cast hx, hc⟩
    · obtain ⟨pre, d, post, rfl, h3, h4⟩ := Tile.exists_cell h2 (not_lt.mp hc)
      exact ⟨c :: pre, d, post, rfl, h3, h4⟩

/-- Well-formed state: the intervals tile `[0, ∞)` and every key lies in the interval of its
part. -/
structure WF (s : List Cell) : Prop where
  tile : Tile 0 s
  range : ∀ c ∈ s, ∀ y ∈ c.keys, c.lo ≤ y ∧ (y : ℕ∞) < c.hi

theorem WF.init : WF [Cell.init] where
  tile := ⟨show ((0 : ℕ) : ℕ∞) = 0 from rfl, rfl⟩
  range := by
    intro c hc y hy
    rw [List.mem_singleton] at hc
    subst hc
    simp [Cell.init] at hy

theorem WF.insertStep {s s' : List Cell} {x : ℕ} (wf : WF s) (st : InsertStep x s s') :
    WF s' := by
  obtain ⟨pre, c, post, rfl, -, hlo, hhi, rfl⟩ := st
  refine ⟨Tile.replace (c := c) (c' := ⟨c.lo, c.hi, Insert.insert x c.keys, c.med⟩) rfl rfl
    wf.tile, ?_⟩
  intro d hd y hy
  simp only [List.mem_append, List.mem_cons] at hd
  rcases hd with hd | rfl | hd
  · exact wf.range d (by simp [hd]) y hy
  · rcases Finset.mem_insert.mp hy with rfl | hy
    · exact ⟨hlo, hhi⟩
    · exact wf.range c (by simp) y hy
  · exact wf.range d (by simp [hd]) y hy

theorem WF.splitStep {θ : ℕ} {s s' : List Cell} (wf : WF s) (st : SplitStep θ s s') :
    WF s' := by
  obtain ⟨pre, c, post, z, rfl, -, ⟨hz, -⟩, rfl⟩ := st
  have hc := wf.range c (by simp)
  refine ⟨Tile.split (c := c) (l := c.left z) (m := Cell.mid z) (r := c.right z) rfl rfl rfl rfl
    wf.tile, ?_⟩
  intro d hd y hy
  simp only [List.mem_append, List.mem_cons] at hd
  rcases hd with hd | rfl | rfl | rfl | hd
  · exact wf.range d (by simp [hd]) y hy
  · obtain ⟨hy1, hy2⟩ := Finset.mem_filter.mp hy
    exact ⟨(hc y hy1).1, show (y : ℕ∞) < (z : ℕ∞) by exact_mod_cast hy2⟩
  · rw [Finset.mem_singleton.mp hy]
    exact ⟨le_refl z, show (z : ℕ∞) < ((z + 1 : ℕ) : ℕ∞) by exact_mod_cast Nat.lt_succ_self z⟩
  · obtain ⟨hy1, hy2⟩ := Finset.mem_filter.mp hy
    exact ⟨hy2, (hc y hy1).2⟩
  · exact wf.range d (by simp [hd]) y hy

theorem Run.wf {θ n k : ℕ} {s : List Cell} (run : Run θ n k s) : WF s := by
  induction run with
  | init => exact WF.init
  | insert x _ st ih => exact ih.insertStep st
  | split _ st ih => exact ih.splitStep st

/-! ### The batch discipline of the paper -/

/-- The keys of a batch are inserted one after the other. -/
inductive InsertMany : List Cell → List ℕ → List Cell → Prop
  | nil {s} : InsertMany s [] s
  | cons {s s₁ s₂ x xs} : InsertStep x s s₁ → InsertMany s₁ xs s₂ → InsertMany s (x :: xs) s₂

/-- `j` successive splits. -/
inductive SplitMany (θ : ℕ) : List Cell → ℕ → List Cell → Prop
  | nil {s} : SplitMany θ s 0 s
  | cons {s s₁ s₂ j} : SplitStep θ s s₁ → SplitMany θ s₁ j s₂ → SplitMany θ s (j + 1) s₂

/-- The pass `P(θ, B)`: the batches `bs` (each of at most `B` keys) arrive in order; after each
batch, parts with `θ` or more keys are split until none is left.  `k` counts the splits. -/
inductive Pass (θ B : ℕ) : List (List ℕ) → ℕ → List Cell → Prop
  | init : Pass θ B [] 0 [Cell.init]
  | batch {bs k s b s₁ j s₂} : Pass θ B bs k s → b.length ≤ B → InsertMany s b s₁ →
      SplitMany θ s₁ j s₂ → NoBig θ s₂ → Pass θ B (bs ++ [b]) (k + j) s₂

theorem Run.insertMany {θ k : ℕ} {s s' : List Cell} {xs : List ℕ} (im : InsertMany s xs s') :
    ∀ {n : ℕ}, Run θ n k s → Run θ (n + xs.length) k s' := by
  induction im with
  | nil => intro n run; exact run
  | @cons s s₁ s₂ x xs st _ ih =>
    intro n run
    have := ih (run.insert x st)
    rw [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm]
    exact this

theorem Run.splitMany {θ n j : ℕ} {s s' : List Cell} (sm : SplitMany θ s j s') :
    ∀ {k : ℕ}, Run θ n k s → Run θ n (k + j) s' := by
  induction sm with
  | nil => intro k run; exact run
  | @cons s s₁ s₂ j st _ ih =>
    intro k run
    have := ih (run.split st)
    rw [← Nat.add_assoc, Nat.add_right_comm]
    exact this

/-- A pass is a run with as many insertions as there are keys in the batches. -/
theorem Pass.run {θ B k : ℕ} {bs : List (List ℕ)} {s : List Cell} (p : Pass θ B bs k s) :
    Run θ bs.flatten.length k s := by
  induction p with
  | init => exact Run.init
  | batch _ _ im sm _ ih =>
    rw [List.flatten_append, List.length_append, List.flatten_singleton]
    exact Run.splitMany sm (Run.insertMany im ih)

/-- At the end of a pass no part has `θ` or more keys. -/
theorem Pass.noBig {θ B k : ℕ} {bs : List (List ℕ)} {s : List Cell} (hθ : 0 < θ)
    (p : Pass θ B bs k s) : NoBig θ s := by
  cases p with
  | init =>
    intro c hc
    rw [List.mem_singleton] at hc
    subst hc
    simpa [Cell.init] using hθ
  | batch _ _ _ _ h => exact h

/-- **Lemma REAL** (median-pass invariant).  Let `n ≥ θ ≥ 5` distinct keys arrive in batches
`bs` (any key values, any order, any batch size `B`).  At the end of the pass, with
`h = ⌈θ/2⌉ - 1 = (θ+1)/2 - 1 ≥ 2`:

* (i) every part is a median part `{z}` or has between `h` and `θ - 1` keys;
* (ii) between two median parts there is a non-median part with at least `h` keys;
* (iii) the number `k` of splits satisfies `(k+1) h + k ≤ n` and `k ≤ n / h`. -/
theorem lemma_REAL {θ B k : ℕ} {bs : List (List ℕ)} {s : List Cell} (hθ : 5 ≤ θ)
    (hn : θ ≤ bs.flatten.length) (p : Pass θ B bs k s) :
    2 ≤ (θ + 1) / 2 - 1 ∧
    (∀ c ∈ s,
      (c.med = true ∧ ∃ z : ℕ, c.lo = z ∧ c.hi = ((z + 1 : ℕ) : ℕ∞) ∧ c.keys = {z}) ∨
      (c.med = false ∧ (θ + 1) / 2 - 1 ≤ c.keys.card ∧ c.keys.card ≤ θ - 1)) ∧
    (∀ (a mid b : List Cell) (m₁ m₂ : Cell), s = a ++ m₁ :: (mid ++ m₂ :: b) →
      m₁.med = true → m₂.med = true →
      ∃ c ∈ mid, c.med = false ∧ (θ + 1) / 2 - 1 ≤ c.keys.card) ∧
    (k + 1) * ((θ + 1) / 2 - 1) + k ≤ bs.flatten.length ∧
    k ≤ bs.flatten.length / ((θ + 1) / 2 - 1) := by
  have run := p.run
  have nb := p.noBig (by omega)
  exact ⟨by omega, final_part_sizes (by omega) hn run nb,
    fun a mid b m₁ m₂ hs h₁ h₂ => between_medians (by omega) hn run nb hs h₁ h₂,
    split_count (by omega) hn run nb, split_count_div (by omega) hn run nb⟩

/-! ### Han-Thorup's parameters: `θ = ⌈4 n^(5/6)⌉`

`θ = ⌈4 n^(5/6)⌉` is expressed without real numbers as `(θ-1)^6 < 4^6 n^5 ≤ θ^6`.  The bounds
`2 n^(5/6) - 1 ≤ S < 4 n^(5/6)` on a part size `S` are expressed as
`64 n^5 ≤ (S+1)^6` and `S^6 < 4096 n^5`. -/

theorem ht_threshold {θ n : ℕ} (hn : 4096 ≤ n) (h1 : 4096 * n ^ 5 ≤ θ ^ 6)
    (h2 : (θ - 1) ^ 6 < 4096 * n ^ 5) : 5 ≤ θ ∧ θ ≤ n := by
  constructor
  · by_contra hlt
    have h4 : θ ^ 6 ≤ 4 ^ 6 := Nat.pow_le_pow_left (by omega) 6
    have h5 : 1 < n ^ 5 := Nat.one_lt_pow (by omega) (by omega)
    have e : (4 : ℕ) ^ 6 = 4096 := by decide
    rw [e] at h4
    omega
  · by_contra hlt
    have h3 : n ^ 6 ≤ (θ - 1) ^ 6 := Nat.pow_le_pow_left (by omega) 6
    have h4 : 4096 * n ^ 5 ≤ n * n ^ 5 := Nat.mul_le_mul_right _ hn
    have h5 : n * n ^ 5 = n ^ 6 := Nat.pow_succ'.symm
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h2 (Nat.le_trans h4 (h5 ▸ h3)))

theorem ht_sizes {θ n S : ℕ} (h1 : 4096 * n ^ 5 ≤ θ ^ 6) (h2 : (θ - 1) ^ 6 < 4096 * n ^ 5)
    (hS : (θ + 1) / 2 - 1 ≤ S) (hS' : S ≤ θ - 1) :
    64 * n ^ 5 ≤ (S + 1) ^ 6 ∧ S ^ 6 < 4096 * n ^ 5 := by
  constructor
  · have h3 : θ ^ 6 ≤ (2 * (S + 1)) ^ 6 := Nat.pow_le_pow_left (by omega) 6
    have e : (2 : ℕ) ^ 6 = 64 := by decide
    rw [Nat.mul_pow, e] at h3
    omega
  · exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_left hS' 6) h2

/-- **Corollary PASS.**  For `n ≥ 4096` distinct keys, the pass with `θ = ⌈4 n^(5/6)⌉`
returns median parts and parts whose size `S` satisfies `2 n^(5/6) ≤ S + 1` and
`S < 4 n^(5/6)`. -/
theorem corollary_PASS {θ B k n : ℕ} {bs : List (List ℕ)} {s : List Cell} (hn : 4096 ≤ n)
    (h1 : 4096 * n ^ 5 ≤ θ ^ 6) (h2 : (θ - 1) ^ 6 < 4096 * n ^ 5)
    (hlen : bs.flatten.length = n) (p : Pass θ B bs k s) :
    ∀ c ∈ s, c.med = true ∨
      (64 * n ^ 5 ≤ (c.keys.card + 1) ^ 6 ∧ c.keys.card ^ 6 < 4096 * n ^ 5) := by
  obtain ⟨h5, hle⟩ := ht_threshold hn h1 h2
  intro c hc
  rcases (lemma_REAL h5 (by rw [hlen]; exact hle) p).2.1 c hc with h | ⟨-, ha, hb⟩
  · exact Or.inl h.1
  · exact Or.inr (ht_sizes h1 h2 ha hb)

/-! ### Non-vacuity: a pass exists for every sequence of batches of distinct keys -/

/-- A finite set of naturals has an element of every rank below its size. -/
theorem exists_rank (P : Finset ℕ) :
    ∀ r, r < P.card → ∃ z ∈ P, (P.filter (· < z)).card = r := by
  intro r
  induction r with
  | zero =>
    intro h
    have hne : P.Nonempty := Finset.card_pos.mp h
    refine ⟨P.min' hne, Finset.min'_mem P hne, ?_⟩
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro y hy
    exact not_lt.mpr (Finset.min'_le P y hy)
  | succ r ih =>
    intro h
    obtain ⟨z, hz, hr⟩ := ih (by omega)
    have hc := card_split hz
    have hne : (P.filter (z < ·)).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨z', hz'⟩ : ∃ z', z' = (P.filter (z < ·)).min' hne := ⟨_, rfl⟩
    have hmem : z' ∈ P.filter (z < ·) := hz' ▸ Finset.min'_mem _ hne
    have hmin : ∀ y ∈ P.filter (z < ·), z' ≤ y := fun y hy => hz' ▸ Finset.min'_le _ y hy
    obtain ⟨hz'P, hzz'⟩ := Finset.mem_filter.mp hmem
    refine ⟨z', hz'P, ?_⟩
    have hset : P.filter (· < z') = insert z (P.filter (· < z)) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hy, hlt⟩
        rcases Nat.lt_trichotomy y z with h1 | h1 | h1
        · exact Or.inr ⟨hy, h1⟩
        · exact Or.inl h1
        · exfalso
          have := hmin y (Finset.mem_filter.mpr ⟨hy, h1⟩)
          omega
      · rintro (h1 | ⟨hy, hlt⟩)
        · rw [h1]
          exact ⟨hz, hzz'⟩
        · exact ⟨hy, by omega⟩
    have hnot : z ∉ P.filter (· < z) := by simp
    rw [hset, Finset.card_insert_of_notMem hnot, hr]

/-- Every nonempty part has a median. -/
theorem exists_isMedian {P : Finset ℕ} (hP : 0 < P.card) : ∃ z, IsMedian P z := by
  obtain ⟨z, hz, h⟩ := exists_rank P (P.card / 2) (Nat.div_lt_self hP (by decide))
  exact ⟨z, hz, h⟩

/-- A split is possible whenever some part has `θ` or more keys. -/
theorem exists_splitStep {θ : ℕ} {s : List Cell} (hθ : 0 < θ) (h : ¬ NoBig θ s) :
    ∃ s', SplitStep θ s s' := by
  simp only [NoBig, not_forall, not_lt] at h
  obtain ⟨c, hc, hbig⟩ := h
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hc
  obtain ⟨z, hz⟩ := exists_isMedian (P := c.keys) (by omega)
  exact ⟨_, pre, c, post, z, rfl, hbig, hz, rfl⟩

/-- Splitting terminates: from every reachable state, finitely many splits lead to a state
with no part of `θ` or more keys. -/
theorem exists_splitMany {θ : ℕ} (hθ : 2 ≤ θ) :
    ∀ (d n k : ℕ) (s : List Cell), n - k ≤ d → Run θ n k s →
      ∃ j s', SplitMany θ s j s' ∧ NoBig θ s' := by
  intro d
  induction d with
  | zero =>
    intro n k s hd run
    by_cases nb : NoBig θ s
    · exact ⟨0, s, .nil, nb⟩
    · obtain ⟨s₁, st⟩ := exists_splitStep (by omega) nb
      have := (run.split st).splits_le hθ
      omega
  | succ d ih =>
    intro n k s hd run
    by_cases nb : NoBig θ s
    · exact ⟨0, s, .nil, nb⟩
    · obtain ⟨s₁, st⟩ := exists_splitStep (by omega) nb
      obtain ⟨j, s', sm, nb'⟩ := ih n (k + 1) s₁ (by omega) (run.split st)
      exact ⟨j + 1, s', .cons st sm, nb'⟩

/-- `y` is a key of some part. -/
def HasKey (s : List Cell) (y : ℕ) : Prop := ∃ c ∈ s, y ∈ c.keys

theorem InsertStep.hasKey {x y : ℕ} {s s' : List Cell} (st : InsertStep x s s')
    (h : HasKey s' y) : y = x ∨ HasKey s y := by
  obtain ⟨pre, c, post, rfl, -, -, -, rfl⟩ := st
  obtain ⟨d, hd, hy⟩ := h
  simp only [List.mem_append, List.mem_cons] at hd
  rcases hd with hd | rfl | hd
  · exact Or.inr ⟨d, by simp [hd], hy⟩
  · rcases Finset.mem_insert.mp hy with h | h
    · exact Or.inl h
    · exact Or.inr ⟨c, by simp, h⟩
  · exact Or.inr ⟨d, by simp [hd], hy⟩

theorem SplitStep.hasKey {θ y : ℕ} {s s' : List Cell} (st : SplitStep θ s s')
    (h : HasKey s' y) : HasKey s y := by
  obtain ⟨pre, c, post, z, rfl, -, ⟨hz, -⟩, rfl⟩ := st
  obtain ⟨d, hd, hy⟩ := h
  simp only [List.mem_append, List.mem_cons] at hd
  rcases hd with hd | rfl | rfl | rfl | hd
  · exact ⟨d, by simp [hd], hy⟩
  · exact ⟨c, by simp, (Finset.mem_filter.mp hy).1⟩
  · exact ⟨c, by simp, by rw [Finset.mem_singleton.mp hy]; exact hz⟩
  · exact ⟨c, by simp, (Finset.mem_filter.mp hy).1⟩
  · exact ⟨d, by simp [hd], hy⟩

theorem SplitMany.hasKey {θ j y : ℕ} {s s' : List Cell} (sm : SplitMany θ s j s') :
    HasKey s' y → HasKey s y := by
  induction sm with
  | nil => exact id
  | cons st _ ih => exact fun h => st.hasKey (ih h)

/-- A key that is not present can always be inserted. -/
theorem exists_insertStep {s : List Cell} (wf : WF s) {x : ℕ} (hx : ¬ HasKey s x) :
    ∃ s', InsertStep x s s' := by
  have h0 : (0 : ℕ∞) ≤ (x : ℕ∞) :=
    show ((0 : ℕ) : ℕ∞) ≤ (x : ℕ∞) by exact_mod_cast Nat.zero_le x
  obtain ⟨pre, c, post, hs, h1, h2⟩ := wf.tile.exists_cell h0
  exact ⟨_, pre, c, post, hs, fun d hd hxd => hx ⟨d, hd, hxd⟩, h1, h2, rfl⟩

theorem exists_insertMany {θ k : ℕ} : ∀ (xs : List ℕ) {n : ℕ} {s : List Cell} (K : ℕ → Prop),
    Run θ n k s → (∀ y, HasKey s y → K y) → xs.Nodup → (∀ x ∈ xs, ¬ K x) →
    ∃ s', InsertMany s xs s' ∧ ∀ y, HasKey s' y → K y ∨ y ∈ xs
  | [], _, s, _, _, hK, _, _ => ⟨s, .nil, fun y hy => Or.inl (hK y hy)⟩
  | x :: xs, _, s, K, run, hK, hnd, hfr => by
    obtain ⟨s₁, st⟩ := exists_insertStep run.wf (x := x)
      (fun h => hfr x List.mem_cons_self (hK x h))
    have hnd' := List.nodup_cons.mp hnd
    obtain ⟨s', im, hk'⟩ := exists_insertMany xs (fun y => K y ∨ y = x) (run.insert x st)
      (fun y hy => (st.hasKey hy).elim (fun h => Or.inr h) (fun h => Or.inl (hK y h)))
      hnd'.2
      (fun x' hx' h => h.elim (hfr x' (List.mem_cons_of_mem _ hx')) (fun e => hnd'.1 (e ▸ hx')))
    refine ⟨s', .cons st im, fun y hy => ?_⟩
    rcases hk' y hy with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (h ▸ List.mem_cons_self)
    · exact Or.inr (List.mem_cons_of_mem _ h)

/-- **Non-vacuity.**  For every sequence of batches of pairwise distinct keys (each batch of
at most `B` keys) and every threshold `θ ≥ 2` the pass can be carried out to the end. -/
theorem pass_exists {θ B : ℕ} (hθ : 2 ≤ θ) (bs : List (List ℕ)) (hd : bs.flatten.Nodup)
    (hB : ∀ b ∈ bs, b.length ≤ B) : ∃ k s, Pass θ B bs k s := by
  suffices h : ∃ k s, Pass θ B bs k s ∧ ∀ y, HasKey s y → y ∈ bs.flatten from
    let ⟨k, s, p, _⟩ := h; ⟨k, s, p⟩
  induction bs using List.reverseRecOn with
  | nil =>
    refine ⟨0, _, Pass.init, ?_⟩
    rintro y ⟨c, hc, hy⟩
    rw [List.mem_singleton] at hc
    subst hc
    simp [Cell.init] at hy
  | append_singleton bs b ih =>
    rw [List.flatten_append, List.flatten_singleton] at hd ⊢
    obtain ⟨hd1, hd2, hdisj⟩ := List.nodup_append.mp hd
    obtain ⟨k, s, p, hk⟩ := ih hd1 (fun b' hb' => hB b' (by simp [hb']))
    obtain ⟨s₁, im, hk₁⟩ := exists_insertMany b (fun y => y ∈ bs.flatten) p.run hk hd2
      (fun x hx hx' => hdisj x hx' x hx rfl)
    have run₁ := Run.insertMany im p.run
    obtain ⟨j, s₂, sm, nb⟩ := exists_splitMany hθ _ _ _ _ (le_refl _) run₁
    refine ⟨k + j, s₂, Pass.batch p (hB b (by simp)) im sm nb, fun y hy => ?_⟩
    rcases hk₁ y (sm.hasKey hy) with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ h

end V65.REAL

#print axioms V65.REAL.lemma_REAL
#print axioms V65.REAL.final_part_sizes
#print axioms V65.REAL.between_medians
#print axioms V65.REAL.split_count
#print axioms V65.REAL.split_count_div
#print axioms V65.REAL.Run.shape
#print axioms V65.REAL.Run.wf
#print axioms V65.REAL.corollary_PASS
#print axioms V65.REAL.pass_exists
