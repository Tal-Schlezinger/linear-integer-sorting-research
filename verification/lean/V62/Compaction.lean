/-
v62 Lemma C' (compaction into slots by two multiplications), `gap_peeler_attack.md`, section 2.2.

Blocks have width `f` and are counted from the bottom: block `p` of `x` is
`blk f p x = (x / 2^(f p)) % 2^f`.

Let `f ≥ 1`, `m ≥ 1`, `k ≥ 1`, and let `P 1 > P 2 > ... > P k` be block indices.  Let
`q ≥ k m + 1` satisfy condition (D): the `k^2` integers `P j - P i + (k - i) q` (`1 ≤ i, j ≤ k`)
are pairwise distinct.  With
  c    = P 1,
  e i  = c + (k - i) q - P i,
  M    = ∑ i, (2^f - 1) 2^(f P i),
  K1   = ∑ i, 2^(f e i),
  TM   = ∑ i, (2^f - 1) 2^(f (c + (k - i) q)),
  K2   = ∑_{u < k} 2^(f u (q - m)),
  sh   = f (c + (k - 1)(q - m)),
we prove, for every `x`,
  ((((x ∧ M) K1) ∧ TM) K2 >> sh) mod 2^(f (m (k-1) + 1)) = ∑ i, x_{P i} 2^(f m (k - i)).

The proof rests on one general no-carry lemma (`blk_sum`): if `a t < 2^f` and the `b t` are
pairwise distinct, then block `p` of `∑ t, a t 2^(f b t)` is `a t` when `b t = p` and `0` when no
`b t` equals `p`.  It is applied to `x ∧ M`, to `M`, to the product `(x ∧ M) K1`, to `TM`, and to the
product `y K2`.
-/
import Mathlib.Data.Nat.Bitwise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Zify
import Mathlib.Tactic.LinearCombination

namespace V62.Compaction

open Finset Nat

/-! ### Blocks -/

/-- Block `p` (width `f`, counted from the bottom) of `n`. -/
def blk (f p n : ℕ) : ℕ := n / 2 ^ (f * p) % 2 ^ f

theorem blk_lt (f p n : ℕ) : blk f p n < 2 ^ f := Nat.mod_lt _ (Nat.two_pow_pos f)

theorem testBit_blk (f p n j : ℕ) :
    (blk f p n).testBit j = (decide (j < f) && n.testBit (f * p + j)) := by
  simp [blk, Nat.testBit_div_two_pow, Nat.add_comm]

@[simp] theorem blk_zero (f p : ℕ) : blk f p 0 = 0 := by simp [blk]

/-- Two numbers with the same blocks are equal (`f ≥ 1`). -/
theorem blk_ext {f x y : ℕ} (hf : 0 < f) (h : ∀ p, blk f p x = blk f p y) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  have h1 := congrArg (fun n => n.testBit (i % f)) (h (i / f))
  simp only [testBit_blk, Nat.mod_lt _ hf, decide_true, Bool.true_and] at h1
  rwa [Nat.div_add_mod] at h1

theorem blk_and (f p x y : ℕ) : blk f p (x &&& y) = blk f p x &&& blk f p y := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [testBit_blk, Nat.testBit_and]
  cases decide (j < f) <;> simp

theorem blk_shiftRight (f p a n : ℕ) : blk f p (n >>> (f * a)) = blk f (p + a) n := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [testBit_blk, Nat.testBit_shiftRight]
  rw [show f * a + (f * p + j) = f * (p + a) + j by ring]

theorem blk_mod (f p L n : ℕ) :
    blk f p (n % 2 ^ (f * L)) = if p < L then blk f p n else 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [testBit_blk, Nat.testBit_mod_two_pow]
  split_ifs with hp
  · simp only [testBit_blk]
    by_cases hj : j < f
    · have : f * p + j < f * L := by
        have := Nat.mul_le_mul_left f (show p + 1 ≤ L by omega)
        rw [Nat.mul_add, Nat.mul_one] at this
        omega
      simp [hj, this]
    · simp [hj]
  · have : ¬ f * p + j < f * L := by
      have := Nat.mul_le_mul_left f (show L ≤ p by omega)
      omega
    simp [this]

/-! ### The no-carry lemma -/

/-- Adding a value `a < 2^f` in an empty block `b` changes block `b` only. -/
theorem blk_insert {f a b S : ℕ} (ha : a < 2 ^ f) (hS : blk f b S = 0) (p : ℕ) :
    blk f p (a * 2 ^ (f * b) + S) = (if p = b then a else 0) + blk f p S := by
  obtain ⟨L, H, hL, rfl⟩ : ∃ L H, L < 2 ^ (f * b) ∧ S = 2 ^ (f * b) * (2 ^ f * H) + L := by
    refine ⟨S % 2 ^ (f * b), S / 2 ^ (f * b) / 2 ^ f, Nat.mod_lt _ (Nat.two_pow_pos _), ?_⟩
    have h1 := (Nat.div_add_mod S (2 ^ (f * b))).symm
    have h2 := (Nat.div_add_mod (S / 2 ^ (f * b)) (2 ^ f)).symm
    have h3 : S / 2 ^ (f * b) % 2 ^ f = 0 := hS
    rw [h3, Nat.add_zero] at h2
    rw [← h2]
    exact h1
  have hT : a * 2 ^ (f * b) + (2 ^ (f * b) * (2 ^ f * H) + L) =
      2 ^ (f * b) * (2 ^ f * H + a) + L := by ring
  rw [hT]
  apply Nat.eq_of_testBit_eq
  intro j
  split_ifs with hpb
  · subst hpb
    have h0 : blk f p (2 ^ (f * p) * (2 ^ f * H) + L) = 0 := by
      apply Nat.eq_of_testBit_eq
      intro j
      simp only [testBit_blk, Nat.testBit_two_pow_mul_add _ hL, Nat.testBit_two_pow_mul]
      by_cases hj : j < f
      · simp [hj]
      · simp [hj]
    rw [h0, Nat.add_zero, testBit_blk, Nat.testBit_two_pow_mul_add _ hL]
    by_cases hj : j < f
    · simp [hj, Nat.testBit_two_pow_mul_add _ ha]
    · have : a.testBit j = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) (by omega)))
      simp [hj, this]
  · rw [Nat.zero_add, testBit_blk, testBit_blk, Nat.testBit_two_pow_mul_add _ hL,
      Nat.testBit_two_pow_mul_add _ hL]
    by_cases hj : j < f
    · rcases Nat.lt_or_gt_of_ne hpb with hlt | hgt
      · have : f * p + j < f * b := by
          have := Nat.mul_le_mul_left f (show p + 1 ≤ b by omega)
          rw [Nat.mul_add, Nat.mul_one] at this
          omega
        simp [this]
      · have h1 : f * b + f ≤ f * p := by
          have := Nat.mul_le_mul_left f (show b + 1 ≤ p by omega)
          rwa [Nat.mul_add, Nat.mul_one] at this
        have h2 : ¬ f * p + j < f * b := by omega
        have h3 : ¬ f * p + j - f * b < f := by omega
        simp only [h2, ite_false, Nat.testBit_two_pow_mul_add _ ha, h3, Nat.testBit_two_pow_mul]
        simp [show f ≤ f * p + j - f * b by omega]
    · simp [hj]

/-- **No-carry lemma.** If every `a t < 2^f` and the `b t` are pairwise distinct on `s`, then
block `p` of `∑ t ∈ s, a t 2^(f b t)` is the sum of the `a t` with `b t = p` (at most one). -/
theorem blk_sum {ι : Type*} [DecidableEq ι] {f : ℕ} (s : Finset ι) (a b : ι → ℕ)
    (ha : ∀ t ∈ s, a t < 2 ^ f) (hb : ∀ t ∈ s, ∀ t' ∈ s, b t = b t' → t = t') (p : ℕ) :
    blk f p (∑ t ∈ s, a t * 2 ^ (f * b t)) = ∑ t ∈ s, if b t = p then a t else 0 := by
  induction s using Finset.induction_on generalizing p with
  | empty => simp
  | insert t0 s ht0 ih =>
    have ha' : ∀ t ∈ s, a t < 2 ^ f := fun t ht => ha t (mem_insert_of_mem ht)
    have hb' : ∀ t ∈ s, ∀ t' ∈ s, b t = b t' → t = t' := fun t ht t' ht' =>
      hb t (mem_insert_of_mem ht) t' (mem_insert_of_mem ht')
    have hS : blk f (b t0) (∑ t ∈ s, a t * 2 ^ (f * b t)) = 0 := by
      rw [ih ha' hb']
      refine Finset.sum_eq_zero fun t ht => ?_
      have : b t ≠ b t0 := by
        intro h
        have := hb t (mem_insert_of_mem ht) t0 (mem_insert_self _ _) h
        exact ht0 (this ▸ ht)
      simp [this]
    rw [sum_insert ht0, sum_insert ht0, blk_insert (ha t0 (mem_insert_self _ _)) hS p,
      ih ha' hb' p]
    congr 1
    by_cases h : p = b t0
    · simp [h]
    · simp [h, Ne.symm h]

theorem blk_sum_of_mem {ι : Type*} [DecidableEq ι] {f : ℕ} {s : Finset ι} {a b : ι → ℕ}
    (ha : ∀ t ∈ s, a t < 2 ^ f) (hb : ∀ t ∈ s, ∀ t' ∈ s, b t = b t' → t = t')
    {t0 : ι} (ht0 : t0 ∈ s) {p : ℕ} (hp : b t0 = p) :
    blk f p (∑ t ∈ s, a t * 2 ^ (f * b t)) = a t0 := by
  rw [blk_sum s a b ha hb p, Finset.sum_eq_single t0]
  · simp [hp]
  · intro t ht hne
    have : b t ≠ p := fun h => hne (hb t ht t0 ht0 (h.trans hp.symm))
    simp [this]
  · intro h; exact absurd ht0 h

theorem blk_sum_of_forall_ne {ι : Type*} [DecidableEq ι] {f : ℕ} {s : Finset ι} {a b : ι → ℕ}
    (ha : ∀ t ∈ s, a t < 2 ^ f) (hb : ∀ t ∈ s, ∀ t' ∈ s, b t = b t' → t = t')
    {p : ℕ} (hp : ∀ t ∈ s, b t ≠ p) :
    blk f p (∑ t ∈ s, a t * 2 ^ (f * b t)) = 0 := by
  rw [blk_sum s a b ha hb p]
  exact Finset.sum_eq_zero fun t ht => by simp [hp t ht]

/-- Uniqueness of quotient and remainder. -/
theorem divmod_unique {d s s' r r' : ℕ} (hr : r < d) (hr' : r' < d)
    (h : r + s * d = r' + s' * d) : s = s' ∧ r = r' := by
  have hd : 0 < d := by omega
  have h1 := congrArg (· / d) h
  have h2 := congrArg (· % d) h
  simp only [Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt hr, Nat.div_eq_of_lt hr',
    Nat.zero_add] at h1
  simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hr'] at h2
  exact ⟨h1, h2⟩

/-! ### The constants of Lemma C' -/

section Constants

variable (f m k q : ℕ) (P : ℕ → ℕ)

/-- `e i = c + (k - i) q - P i` with `c = P 1`. -/
def e (i : ℕ) : ℕ := P 1 + (k - i) * q - P i

/-- `M = ∑ i, (2^f - 1) 2^(f P i)`. -/
def maskM : ℕ := ∑ i ∈ Icc 1 k, (2 ^ f - 1) * 2 ^ (f * P i)

/-- `K1 = ∑ i, 2^(f e i)`. -/
def K1 : ℕ := ∑ i ∈ Icc 1 k, 2 ^ (f * e k q P i)

/-- `TM = ∑ i, (2^f - 1) 2^(f (c + (k - i) q))`. -/
def TM : ℕ := ∑ i ∈ Icc 1 k, (2 ^ f - 1) * 2 ^ (f * (P 1 + (k - i) * q))

/-- `K2 = ∑_{u=0}^{k-1} 2^(f u (q - m))`. -/
def K2 : ℕ := ∑ u ∈ range k, 2 ^ (f * (u * (q - m)))

/-- `sh = f (c + (k - 1)(q - m))`. -/
def sh : ℕ := f * (P 1 + (k - 1) * (q - m))

end Constants

/-! ### Lemma C' -/

/-- **Lemma C'** (v62, `gap_peeler_attack.md` §2.2).  Block `P i` of `x` lands in slot `i`
(slot width `m f`, `P 1` in the top slot). -/
theorem compaction (f m k q : ℕ) (P : ℕ → ℕ) (hf : 1 ≤ f) (hm : 1 ≤ m) (hk : 1 ≤ k)
    (hP : ∀ i ∈ Icc 1 k, ∀ j ∈ Icc 1 k, i < j → P j < P i)
    (hq : k * m + 1 ≤ q)
    (hD : ∀ i ∈ Icc 1 k, ∀ j ∈ Icc 1 k, ∀ i' ∈ Icc 1 k, ∀ j' ∈ Icc 1 k,
      (P j : ℤ) - P i + ((k : ℤ) - i) * q = (P j' : ℤ) - P i' + ((k : ℤ) - i') * q →
        i = i' ∧ j = j')
    (x : ℕ) :
    (((((x &&& maskM f k P) * K1 f k q P) &&& TM f k q P) * K2 f m k q) >>> sh f m k q P)
        % 2 ^ (f * (m * (k - 1) + 1))
      = ∑ i ∈ Icc 1 k, blk f (P i) x * 2 ^ (f * m * (k - i)) := by
  have hf0 : 0 < f := hf
  obtain ⟨k1, rfl⟩ : ∃ k1, k = k1 + 1 := ⟨k - 1, by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, q = m + d :=
    ⟨q - m, by have : m ≤ (k1 + 1) * m := Nat.le_mul_of_pos_left m (by omega); omega⟩
  have hd : k1 * m + 1 ≤ d := by
    have : (k1 + 1) * m = k1 * m + m := by ring
    omega
  set K := k1 + 1 with hK
  set s := Icc 1 K with hs
  have hmem : ∀ i, i ∈ s ↔ 1 ≤ i ∧ i ≤ K := fun i => by rw [hs, mem_Icc]
  have hlt1 : 2 ^ f - 1 < 2 ^ f := Nat.sub_lt (Nat.two_pow_pos f) Nat.one_pos
  have hax : ∀ (g : ℕ → ℕ), ∀ t ∈ s, blk f (g t) x < 2 ^ f := fun _ _ _ => blk_lt _ _ _
  -- facts about `P`
  have hP1 : ∀ i ∈ s, P i ≤ P 1 := by
    intro i hi
    rcases Nat.eq_or_lt_of_le ((hmem i).1 hi).1 with h | h
    · rw [h]
    · exact le_of_lt (hP 1 ((hmem 1).2 ⟨le_rfl, by omega⟩) i hi h)
  have hPinj : ∀ i ∈ s, ∀ j ∈ s, P i = P j → i = j := by
    intro i hi j hj h
    rcases Nat.lt_trichotomy i j with hij | hij | hij
    · exact absurd h (Nat.ne_of_gt (hP i hi j hj hij))
    · exact hij
    · exact absurd h (Nat.ne_of_lt (hP j hj i hi hij))
  -- Step 0: `x ∧ M` keeps exactly the blocks `P i`.
  have h0 : x &&& maskM f K P = ∑ i ∈ s, blk f (P i) x * 2 ^ (f * P i) := by
    apply blk_ext hf0
    intro p
    rw [blk_and, maskM]
    by_cases h : ∃ i ∈ s, P i = p
    · obtain ⟨i, hi, rfl⟩ := h
      rw [blk_sum_of_mem (a := fun _ => 2 ^ f - 1) (b := P) (fun _ _ => hlt1) hPinj hi rfl,
        blk_sum_of_mem (a := fun i => blk f (P i) x) (b := P) (hax P) hPinj hi rfl,
        Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (blk_lt _ _ _)]
    · push Not at h
      rw [blk_sum_of_forall_ne (a := fun _ => 2 ^ f - 1) (b := P) (fun _ _ => hlt1) hPinj h,
        Nat.and_zero,
        blk_sum_of_forall_ne (a := fun i => blk f (P i) x) (b := P) (hax P) hPinj h]
  -- Step 1: the first product.
  have he : ∀ i ∈ s, P i + e K (m + d) P i = P 1 + (K - i) * (m + d) := fun i hi =>
    Nat.add_sub_cancel' (le_trans (hP1 i hi) (Nat.le_add_right _ _))
  have h1 : (∑ j ∈ s, blk f (P j) x * 2 ^ (f * P j)) * K1 f K (m + d) P =
      ∑ ji ∈ s ×ˢ s, blk f (P ji.1) x * 2 ^ (f * (P ji.1 + e K (m + d) P ji.2)) := by
    rw [K1, Finset.sum_mul_sum, Finset.sum_product]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    rw [Nat.mul_add, pow_add, Nat.mul_assoc]
  have hb1 : ∀ t ∈ s ×ˢ s, ∀ t' ∈ s ×ˢ s,
      P t.1 + e K (m + d) P t.2 = P t'.1 + e K (m + d) P t'.2 → t = t' := by
    rintro ⟨j, i⟩ ht ⟨j', i'⟩ ht' h
    rw [mem_product] at ht ht'
    simp only at ht ht' h
    have hiK := ((hmem i).1 ht.2).2
    have hiK' := ((hmem i').1 ht'.2).2
    have h' : (P j : ℤ) + ((P 1 : ℤ) + ((K : ℤ) - i) * (m + d) - P i) =
        (P j' : ℤ) + ((P 1 : ℤ) + ((K : ℤ) - i') * (m + d) - P i') := by
      have hle : P i ≤ P 1 + (K - i) * (m + d) :=
        le_trans (hP1 i ht.2) (Nat.le_add_right _ _)
      have hle' : P i' ≤ P 1 + (K - i') * (m + d) :=
        le_trans (hP1 i' ht'.2) (Nat.le_add_right _ _)
      have := congrArg (fun n : ℕ => (n : ℤ)) h
      simp only [e] at this
      push_cast [Nat.cast_sub hle, Nat.cast_sub hle', Nat.cast_sub hiK, Nat.cast_sub hiK'] at this
      exact this
    obtain ⟨rfl, rfl⟩ := hD i ht.2 j ht.1 i' ht'.2 j' ht'.1 (by push_cast; linear_combination h')
    rfl
  -- the diagonal blocks `c + (k - i) q` are distinct
  have hbT : ∀ i ∈ s, ∀ i' ∈ s, P 1 + (K - i) * (m + d) = P 1 + (K - i') * (m + d) → i = i' := by
    intro i hi i' hi' h
    have h2 : (K - i) * (m + d) = (K - i') * (m + d) := by omega
    have h3 := Nat.eq_of_mul_eq_mul_right (by omega : 0 < m + d) h2
    have := (hmem i).1 hi
    have := (hmem i').1 hi'
    omega
  -- Step 1': masking with `TM` keeps the diagonal.
  have h2 : (∑ ji ∈ s ×ˢ s, blk f (P ji.1) x * 2 ^ (f * (P ji.1 + e K (m + d) P ji.2))) &&&
      TM f K (m + d) P = ∑ i ∈ s, blk f (P i) x * 2 ^ (f * (P 1 + (K - i) * (m + d))) := by
    apply blk_ext hf0
    intro p
    rw [blk_and, TM]
    by_cases h : ∃ i ∈ s, P 1 + (K - i) * (m + d) = p
    · obtain ⟨i, hi, rfl⟩ := h
      rw [blk_sum_of_mem (a := fun ji => blk f (P ji.1) x)
          (b := fun ji => P ji.1 + e K (m + d) P ji.2) (fun _ _ => blk_lt _ _ _) hb1
          (t0 := (i, i)) (mem_product.2 ⟨hi, hi⟩) (he i hi),
        blk_sum_of_mem (a := fun _ => 2 ^ f - 1) (b := fun i => P 1 + (K - i) * (m + d))
          (fun _ _ => hlt1) hbT hi rfl,
        blk_sum_of_mem (a := fun i => blk f (P i) x) (b := fun i => P 1 + (K - i) * (m + d))
          (hax P) hbT hi rfl,
        Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (blk_lt _ _ _)]
    · push Not at h
      rw [blk_sum_of_forall_ne (a := fun _ => 2 ^ f - 1) (b := fun i => P 1 + (K - i) * (m + d))
          (fun _ _ => hlt1) hbT h, Nat.and_zero,
        blk_sum_of_forall_ne (a := fun i => blk f (P i) x) (b := fun i => P 1 + (K - i) * (m + d))
          (hax P) hbT h]
  -- Step 2: the second product.
  have h3 : (∑ i ∈ s, blk f (P i) x * 2 ^ (f * (P 1 + (K - i) * (m + d)))) * K2 f m K (m + d) =
      ∑ iu ∈ s ×ˢ range K,
        blk f (P iu.1) x * 2 ^ (f * (P 1 + (K - iu.1) * (m + d) + iu.2 * d)) := by
    rw [K2, Nat.add_sub_cancel_left, Finset.sum_mul_sum, Finset.sum_product]
    refine sum_congr rfl fun i _ => sum_congr rfl fun u _ => ?_
    rw [Nat.mul_add f (P 1 + (K - i) * (m + d)), pow_add, Nat.mul_assoc]
  have hslot : ∀ i ∈ s, (K - i) * m < d := by
    intro i hi
    have := (hmem i).1 hi
    have : (K - i) * m ≤ k1 * m := Nat.mul_le_mul_right m (by omega)
    omega
  have hrewrite : ∀ i u, P 1 + (K - i) * (m + d) + u * d = P 1 + ((K - i) * m + (K - i + u) * d) :=
    fun i u => by ring
  have hb2 : ∀ t ∈ s ×ˢ range K, ∀ t' ∈ s ×ˢ range K,
      P 1 + (K - t.1) * (m + d) + t.2 * d = P 1 + (K - t'.1) * (m + d) + t'.2 * d → t = t' := by
    rintro ⟨i, u⟩ ht ⟨i', u'⟩ ht' h
    rw [mem_product, mem_range] at ht ht'
    simp only at ht ht' h
    rw [hrewrite, hrewrite] at h
    obtain ⟨hq1, hq2⟩ := divmod_unique (hslot i ht.1) (hslot i' ht'.1) (Nat.add_left_cancel h)
    have h4 := Nat.eq_of_mul_eq_mul_right (by omega : 0 < m) hq2
    have := (hmem i).1 ht.1
    have := (hmem i').1 ht'.1
    have hii : i = i' := by omega
    subst hii
    have : u = u' := by omega
    subst this
    rfl
  have hbR : ∀ i ∈ s, ∀ i' ∈ s, m * (K - i) = m * (K - i') → i = i' := by
    intro i hi i' hi' h
    have h4 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) h
    have := (hmem i).1 hi
    have := (hmem i').1 hi'
    omega
  -- Final step: shift and truncate.
  rw [h0, h1, h2, h3]
  have hR : ∑ i ∈ s, blk f (P i) x * 2 ^ (f * m * (K - i)) =
      ∑ i ∈ s, blk f (P i) x * 2 ^ (f * (m * (K - i))) := by
    simp only [Nat.mul_assoc]
  rw [hR]
  apply blk_ext hf0
  intro p
  have hK1 : K - 1 = k1 := by omega
  rw [sh, hK1, Nat.add_sub_cancel_left, blk_mod, blk_shiftRight]
  split_ifs with hpL
  · by_cases h : ∃ i ∈ s, m * (K - i) = p
    · obtain ⟨i, hi, rfl⟩ := h
      have hi' := (hmem i).1 hi
      rw [blk_sum_of_mem (a := fun i => blk f (P i) x) (b := fun i => m * (K - i))
          (hax P) hbR hi rfl]
      refine blk_sum_of_mem (a := fun iu => blk f (P iu.1) x)
          (b := fun iu => P 1 + (K - iu.1) * (m + d) + iu.2 * d) (fun _ _ => blk_lt _ _ _) hb2
          (t0 := (i, i - 1)) (mem_product.2 ⟨hi, mem_range.2 (by omega)⟩) ?_
      simp only
      rw [hrewrite, show K - i + (i - 1) = k1 by omega]
      ring
    · push Not at h
      have hZ : blk f (p + (P 1 + k1 * d)) (∑ iu ∈ s ×ˢ range K,
          blk f (P iu.1) x * 2 ^ (f * (P 1 + (K - iu.1) * (m + d) + iu.2 * d))) = 0 := by
        apply blk_sum_of_forall_ne (fun _ _ => blk_lt _ _ _) hb2
        rintro ⟨i, u⟩ hiu heq
        rw [mem_product] at hiu
        simp only at heq
        rw [hrewrite, show p + (P 1 + k1 * d) = P 1 + (p + k1 * d) by ring] at heq
        have hpd : p < d := by
          have : m * k1 = k1 * m := Nat.mul_comm _ _
          omega
        obtain ⟨-, hq2⟩ := divmod_unique (hslot i hiu.1) hpd (Nat.add_left_cancel heq)
        exact h i hiu.1 (by rw [Nat.mul_comm]; exact hq2)
      rw [hZ]
      exact (blk_sum_of_forall_ne (a := fun i => blk f (P i) x) (b := fun i => m * (K - i))
          (hax P) hbR h).symm
  · symm
    refine blk_sum_of_forall_ne (a := fun i => blk f (P i) x) (b := fun i => m * (K - i))
      (hax P) hbR ?_
    intro i hi heq
    have := (hmem i).1 hi
    have : m * (K - i) ≤ m * k1 := Nat.mul_le_mul_left m (by omega)
    omega

end V62.Compaction

#print axioms V62.Compaction.blk_sum
#print axioms V62.Compaction.compaction
