/-
v62 Lemma F (flag word), `gap_peeler_attack.md`, section 2.2.

Let `f ≥ 2`, `B ≥ 0` (the case `B = 0` is trivial and allowed),
  LOW  = ∑_{i<B} (2^(f-1) - 1) 2^(f i),
  HIGH = ∑_{i<B} 2^(f i + f - 1),
  F(x) = (x ∨ ((x ∧ LOW) + LOW)) ∧ HIGH.
For every `x < 2^(f B)`, bit `f i + f - 1` of `F x` (for `i < B`) is set iff block `i` of `x`
is nonzero, and every other bit of `F x` is zero.

The proof peels off the lowest block: writing `x = 2^f y + a` with `a < 2^f`, all three
masks split the same way, and `(a ∧ c) + c < 2^f` (with `c = 2^(f-1) - 1`) shows that no carry
leaves the block, so `F (2^f y + a) = 2^f F'(y) + Fblock(a)`.
-/
import Mathlib.Data.Nat.Bitwise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace V62.FlagWord

open Finset Nat

/-- The low mask: in every block of width `f`, the bits `0 .. f-2`. -/
def LOW (f B : ℕ) : ℕ := ∑ i ∈ range B, (2 ^ (f - 1) - 1) * 2 ^ (f * i)

/-- The high mask: in every block of width `f`, the top bit `f-1`. -/
def HIGH (f B : ℕ) : ℕ := ∑ i ∈ range B, 2 ^ (f * i + f - 1)

/-- The generic flag-word expression for arbitrary masks. -/
def Fgen (low high x : ℕ) : ℕ := (x ||| ((x &&& low) + low)) &&& high

/-- The flag word `F(x) = (x lor ((x land LOW) + LOW)) land HIGH`. -/
def flagWord (f B x : ℕ) : ℕ := Fgen (LOW f B) (HIGH f B) x

/-- Block `i` of `x` (width `f`, counted from the bottom). -/
def block (f i x : ℕ) : ℕ := x / 2 ^ (f * i) % 2 ^ f

/-! ### The masks peel off one block -/

theorem LOW_succ (f B : ℕ) : LOW f (B + 1) = 2 ^ f * LOW f B + (2 ^ (f - 1) - 1) := by
  unfold LOW
  rw [sum_range_succ', mul_sum]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    rw [Nat.mul_succ, pow_add]; ring
  · simp

theorem HIGH_succ (f B : ℕ) : HIGH f (B + 1) = 2 ^ f * HIGH f B + 2 ^ (f - 1) := by
  unfold HIGH
  rw [sum_range_succ', mul_sum]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    rw [show f * (i + 1) + f - 1 = f + (f * i + f - 1) by rw [Nat.mul_succ]; omega, pow_add]
  · simp

/-! ### Bitwise operations split at a block boundary -/

theorem and_split {f a b : ℕ} (ha : a < 2 ^ f) (hb : b < 2 ^ f) (y z : ℕ) :
    (2 ^ f * y + a) &&& (2 ^ f * z + b) = 2 ^ f * (y &&& z) + (a &&& b) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [testBit_and, testBit_two_pow_mul_add _ ha, testBit_two_pow_mul_add _ hb,
    testBit_two_pow_mul_add _ (and_lt_two_pow _ hb)]
  split_ifs <;> simp [testBit_and]

theorem or_split {f a b : ℕ} (ha : a < 2 ^ f) (hb : b < 2 ^ f) (y z : ℕ) :
    (2 ^ f * y + a) ||| (2 ^ f * z + b) = 2 ^ f * (y ||| z) + (a ||| b) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [testBit_or, testBit_two_pow_mul_add _ ha, testBit_two_pow_mul_add _ hb,
    testBit_two_pow_mul_add _ (or_lt_two_pow ha hb)]
  split_ifs <;> simp [testBit_or]

/-- The generic flag word splits at a block boundary, provided no carry leaves the low block. -/
theorem Fgen_split {f a c h : ℕ} (ha : a < 2 ^ f) (hc : c < 2 ^ f) (hh : h < 2 ^ f)
    (hcarry : (a &&& c) + c < 2 ^ f) (y L H : ℕ) :
    Fgen (2 ^ f * L + c) (2 ^ f * H + h) (2 ^ f * y + a) = 2 ^ f * Fgen L H y + Fgen c h a := by
  unfold Fgen
  rw [and_split ha hc,
    show 2 ^ f * (y &&& L) + (a &&& c) + (2 ^ f * L + c)
      = 2 ^ f * ((y &&& L) + L) + ((a &&& c) + c) by ring,
    or_split ha hcarry, and_split (or_lt_two_pow ha hcarry) hh]

/-! ### One block -/

theorem testBit_eq_decide_le {x k : ℕ} (hx : x < 2 ^ (k + 1)) :
    x.testBit k = decide (2 ^ k ≤ x) := by
  by_cases h : 2 ^ k ≤ x
  · simp [h, testBit_of_two_pow_le_and_two_pow_add_one_gt h hx]
  · simp [h, testBit_lt_two_pow (Nat.lt_of_not_le h)]

/-- No carry leaves a block: `(a land c) + c < 2^f` for `c = 2^(f-1) - 1`. -/
theorem carry_bound (f a : ℕ) (hf : 1 ≤ f) :
    (a &&& (2 ^ (f - 1) - 1)) + (2 ^ (f - 1) - 1) < 2 ^ f := by
  obtain ⟨k, rfl⟩ : ∃ k, f = k + 1 := ⟨f - 1, by omega⟩
  simp only [Nat.add_sub_cancel, and_two_pow_sub_one_eq_mod]
  have h1 : a % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
  have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
  omega

/-- The flag of a single block: only bit `f-1` can be set, and it is set iff the block is
nonzero. -/
theorem testBit_Fgen_block {f a : ℕ} (hf : 2 ≤ f) (ha : a < 2 ^ f) (j : ℕ) :
    (Fgen (2 ^ (f - 1) - 1) (2 ^ (f - 1)) a).testBit j = decide (j = f - 1 ∧ a ≠ 0) := by
  obtain ⟨k, rfl⟩ : ∃ k, f = k + 1 := ⟨f - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at *
  unfold Fgen
  rw [testBit_and, testBit_two_pow]
  by_cases hj : j = k
  · subst hj
    simp only [decide_true, Bool.and_true, testBit_or, and_two_pow_sub_one_eq_mod, true_and]
    have hk : 0 < 2 ^ j := Nat.two_pow_pos j
    have h1 : a % 2 ^ j < 2 ^ j := Nat.mod_lt _ hk
    have h2 : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
    have hdm := Nat.mod_add_div a (2 ^ j)
    rw [testBit_eq_decide_le ha, testBit_eq_decide_le (by omega)]
    by_cases hm : a % 2 ^ j = 0
    · rw [hm] at hdm
      by_cases hq : a / 2 ^ j = 0
      · rw [hq] at hdm; simp at hdm; subst hdm; simp
      · have : 2 ^ j ≤ 2 ^ j * (a / 2 ^ j) := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hq)
        have hpos : a ≠ 0 := by omega
        simp [hpos]; omega
    · have hpos : a ≠ 0 := by rintro rfl; simp at hm
      simp [hpos]; omega
  · have hkj : k ≠ j := Ne.symm hj
    simp [hkj, hj]

/-! ### The main induction -/

theorem block_zero (f a y : ℕ) (ha : a < 2 ^ f) : block f 0 (2 ^ f * y + a) = a := by
  simp [block, Nat.add_mod, Nat.mod_eq_of_lt ha]

theorem block_succ (f i a y : ℕ) (ha : a < 2 ^ f) :
    block f (i + 1) (2 ^ f * y + a) = block f i y := by
  unfold block
  have hdiv : (2 ^ f * y + a) / 2 ^ f = y := by
    rw [add_comm, Nat.add_mul_div_left _ _ (Nat.two_pow_pos f), Nat.div_eq_of_lt ha, zero_add]
  rw [Nat.mul_succ, add_comm (f * i) f, pow_add, ← Nat.div_div_eq_div_mul, hdiv]

/-- Main statement in iff form: bit `j` of `F x` is set iff `j = f i + f - 1` for some `i < B`
whose block is nonzero. -/
theorem testBit_flagWord_iff {f : ℕ} (hf : 2 ≤ f) :
    ∀ (B x : ℕ), x < 2 ^ (f * B) → ∀ j : ℕ,
      (flagWord f B x).testBit j = true ↔ ∃ i < B, j = f * i + f - 1 ∧ block f i x ≠ 0 := by
  intro B
  induction B with
  | zero =>
    intro x _ j
    simp [flagWord, Fgen, HIGH]
  | succ B ih =>
    intro x hx j
    have hpos : 0 < 2 ^ f := Nat.two_pow_pos f
    obtain ⟨a, y, ha, rfl⟩ : ∃ a y, a < 2 ^ f ∧ x = 2 ^ f * y + a :=
      ⟨x % 2 ^ f, x / 2 ^ f, Nat.mod_lt _ hpos, (Nat.div_add_mod x (2 ^ f)).symm⟩
    have hy : y < 2 ^ (f * B) := by
      rw [Nat.mul_succ, pow_add] at hx
      by_contra hc
      have : 2 ^ (f * B) * 2 ^ f ≤ 2 ^ f * y := by
        rw [mul_comm]; exact Nat.mul_le_mul_left _ (Nat.le_of_not_lt hc)
      omega
    have hc : 2 ^ (f - 1) - 1 < 2 ^ f :=
      lt_of_le_of_lt (Nat.sub_le _ _) (Nat.pow_lt_pow_right (by norm_num) (by omega))
    have hh : 2 ^ (f - 1) < 2 ^ f := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have hFb : Fgen (2 ^ (f - 1) - 1) (2 ^ (f - 1)) a < 2 ^ f :=
      Nat.lt_of_le_of_lt Nat.and_le_right hh
    unfold flagWord
    rw [LOW_succ, HIGH_succ, Fgen_split ha hc hh (carry_bound f a (by omega)),
      testBit_two_pow_mul_add _ hFb]
    split_ifs with hjf
    · rw [testBit_Fgen_block hf ha, decide_eq_true_iff]
      constructor
      · rintro ⟨rfl, ha0⟩
        exact ⟨0, Nat.succ_pos _, by simp, by rwa [block_zero f a y ha]⟩
      · rintro ⟨i, _, rfl, hb⟩
        rcases i with _ | i
        · rw [block_zero f a y ha] at hb; exact ⟨by simp, hb⟩
        · rw [Nat.mul_succ] at hjf; omega
    · have := ih y hy (j - f)
      unfold flagWord at this
      rw [this]
      constructor
      · rintro ⟨i, hi, hji, hb⟩
        refine ⟨i + 1, by omega, ?_, by rwa [block_succ f i a y ha]⟩
        rw [Nat.mul_succ]; omega
      · rintro ⟨i, hi, rfl, hb⟩
        rcases i with _ | i
        · simp at hjf; omega
        · rw [block_succ f i a y ha] at hb
          refine ⟨i, by omega, ?_, hb⟩
          rw [Nat.mul_succ]; omega

/-! ### Lemma F -/

/-- Lemma F, flag bits: for `i < B`, bit `f i + f - 1` of `F x` is `block_i(x) ≠ 0`. -/
theorem flagWord_testBit_flag {f B x i : ℕ} (hf : 2 ≤ f) (hx : x < 2 ^ (f * B)) (hi : i < B) :
    (flagWord f B x).testBit (f * i + f - 1) = decide (block f i x ≠ 0) := by
  have key := testBit_flagWord_iff hf B x hx (f * i + f - 1)
  by_cases hb : block f i x ≠ 0
  · rw [decide_eq_true hb, key]; exact ⟨i, hi, rfl, hb⟩
  · rw [decide_eq_false hb, Bool.eq_false_iff, ne_eq, key]
    rintro ⟨i', _, he, hb'⟩
    have : i' = i := by
      rcases Nat.lt_trichotomy i' i with h | h | h
      · have : f * i' + f ≤ f * i := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h
        omega
      · exact h
      · have : f * i + f ≤ f * i' := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h
        omega
    subst this; exact hb hb'

/-- Lemma F, other bits: every bit of `F x` not of the form `f i + f - 1` with `i < B` is 0. -/
theorem flagWord_testBit_other {f B x j : ℕ} (hf : 2 ≤ f) (hx : x < 2 ^ (f * B))
    (hj : ∀ i < B, j ≠ f * i + f - 1) : (flagWord f B x).testBit j = false := by
  rw [Bool.eq_false_iff, ne_eq, testBit_flagWord_iff hf B x hx j]
  rintro ⟨i, hi, he, _⟩
  exact hj i hi he

/-- Lemma F, as stated: `F x` is the literal formula with the literal sums. -/
theorem flagWord_spec {f B x : ℕ} (hf : 2 ≤ f) (hx : x < 2 ^ (f * B)) :
    let LOW' := ∑ i ∈ range B, (2 ^ (f - 1) - 1) * 2 ^ (f * i)
    let HIGH' := ∑ i ∈ range B, 2 ^ (f * i + f - 1)
    let F := (x ||| ((x &&& LOW') + LOW')) &&& HIGH'
    (∀ i < B, F.testBit (f * i + f - 1) = decide (x / 2 ^ (f * i) % 2 ^ f ≠ 0)) ∧
    (∀ j, (∀ i < B, j ≠ f * i + f - 1) → F.testBit j = false) :=
  ⟨fun _ hi => flagWord_testBit_flag hf hx hi, fun _ hj => flagWord_testBit_other hf hx hj⟩

end V62.FlagWord

#print axioms V62.FlagWord.flagWord_testBit_flag
#print axioms V62.FlagWord.flagWord_testBit_other
#print axioms V62.FlagWord.flagWord_spec
#print axioms V62.FlagWord.testBit_flagWord_iff
