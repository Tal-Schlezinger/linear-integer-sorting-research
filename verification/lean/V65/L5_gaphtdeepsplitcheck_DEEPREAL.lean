import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.IntervalCases

/-!
# Corollary DEEP-REAL (v65, explorer "gap_ht_deep_split_check"): number of passes of a deep split

Deterministic core of the claim about the cost of a deep split with the printed Han-Thorup
algorithm (Lemma 13 (b) from (a) from (d), pass threshold `θ = ⌈4 n^(5/6)⌉`, as read by the
explorer; the reading of the paper is **not** part of this file).

## What is formalized

The claim rests on Corollary PASS (file `L4_gaphtdeepsplitcheck_REAL.lean`, theorem
`corollary_PASS`): one pass on a part of `n ≥ 4096` distinct keys returns median parts and
parts whose size `S` satisfies `64 n^5 ≤ (S+1)^6` and `S^6 < 4096 n^5`
(i.e. `2 n^(5/6) - 1 ≤ S < 4 n^(5/6)`).  This file takes that relation as the definition
`PassRel n S` and proves everything that follows from it by arithmetic.

* **Discrete model** (`Chain m eps n P`).  `n 0 = m, n 1, ..., n P` are the sizes of the parts
  that contain a fixed key `x` which never becomes a median part.  Consecutive sizes satisfy
  `PassRel`; the part is passed while it has more than `m^eps` keys (`i < P`) and the recursion
  stops at the first part with at most `m^eps` keys (`i = P`).  `P` is the number of passes in
  which `x` takes part.
* **Log-size model** (`Traj a P eps`).  `a i = log2 (n i)` satisfies
  `(5/6) a i ≤ a (i+1) < (5/6) a i + 2`, `a i > eps * a 0` for `i < P`, `a P ≤ eps * a 0`.
  `Chain.traj` shows that a `Chain` gives a `Traj`.

## Results (`eps * log2 m ≥ 24`, `0 < eps < 1`)

* `deep_real` (discrete) / `Traj.bounds` (log-sizes):
  `⌈log_{6/5}(1/eps)⌉ ≤ P ≤ ⌈log_{6/5}(2/eps)⌉ < log_{6/5}(1/eps) + 4.81`, and
  `3.80 * log2(1/eps) ≤ P`.  (`3.80 < log_{6/5} 2 < 3.81`: `logb_two_gt`, `logb_two_lt`.)
* `Traj.window`: the sharper form `(5/6)^P ≤ eps` and `eps/2 < (5/6)^(P-1)`;
  `sharp_upper`: `eps * a 0 - 12 < (5/6)^(P-1) * (a 0 - 12)`.
* `deep_real_lower`: the lower bound needs only the half `64 n^5 ≤ (S+1)^6` of `PassRel`
  (robust to the reading of the threshold), no condition `eps * log2 m ≥ 24` and no `eps < 1`
  (only `m ≥ 2`, `eps > 0`).
* `Chain.passed_large`: every passed part has more than `2^24 ≥ 4096` keys, so the hypothesis
  `n ≥ 4096` of Corollary PASS holds on every passed part.
* Theorem 7 (`eps = 1/2`): `theorem7_exactly_four` (`P = 4` when `log2 m ≥ 351`),
  `theorem7_four_to_seven` (`4 ≤ P ≤ 7` when `log2 m ≥ 48`); discrete forms
  `Chain.theorem7_exactly_four`, `Chain.theorem7_four_to_seven`.
  Sharpness in the log-size model: `theorem7_sharp_350` (a trajectory with `a 0 = 350` and
  5 passes), `theorem7_sharp_48` (a trajectory with `a 0 = 48` and 7 passes).
* RSUH-T instances: `rsuh_L64` (`eps = 8/64`: `12 ≤ P ≤ 16`), `rsuh_L1024`
  (`eps = 12/1024`: `25 ≤ P ≤ 29`).
* Median parts: `median_count` / `median_fraction`.  With `θ^6 ≥ 4096 n^5` and the split count
  `(k+1) * (⌈θ/2⌉ - 1) + k ≤ n` of Lemma REAL (iii), `64 k^6 < n`, hence `k / n < n^(-5/6)`.
* Non-vacuity: `chain_exists` (an explicit `Chain` with `m = 2^48`, `eps = 1/2`, `P = 5`).

## Not formalized

That a key is read at least once in each pass in which it takes part (so that the number of
word reads per key is at least `P`), the running time `c_pass` of a pass (Han-Thorup's
linear-time statement (d)), and the reading of the paper.  The sharpness statements are about
the log-size recursion only; no key set realizing them is constructed.
-/

namespace V65.DEEPREAL

/-! ### The log-size recursion -/

/-- Log-size trajectory of a key: `a 0, ..., a P` with `(5/6) a i ≤ a (i+1) < (5/6) a i + 2`;
the part is above the target `eps * a 0` before each of the `P` passes and at most the target
after the last. -/
structure Traj (a : ℕ → ℝ) (P : ℕ) (eps : ℝ) : Prop where
  step_lo : ∀ i < P, 5 / 6 * a i ≤ a (i + 1)
  step_hi : ∀ i < P, a (i + 1) < 5 / 6 * a i + 2
  big : ∀ i < P, eps * a 0 < a i
  stop : a P ≤ eps * a 0

variable {a : ℕ → ℝ} {P Q : ℕ} {eps : ℝ}

theorem lower_geom (h : ∀ i < P, 5 / 6 * a i ≤ a (i + 1)) :
    ∀ i ≤ P, (5 / 6 : ℝ) ^ i * a 0 ≤ a i := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    have h1 := ih (by omega)
    have h2 := h i (by omega)
    calc (5 / 6 : ℝ) ^ (i + 1) * a 0 = 5 / 6 * ((5 / 6 : ℝ) ^ i * a 0) := by ring
      _ ≤ 5 / 6 * a i := by linarith
      _ ≤ a (i + 1) := h2

theorem upper_geom (h : ∀ i < P, a (i + 1) < 5 / 6 * a i + 2) :
    ∀ i ≤ P, a i - 12 ≤ (5 / 6 : ℝ) ^ i * (a 0 - 12) := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    have h1 := ih (by omega)
    have h2 := h i (by omega)
    calc a (i + 1) - 12 ≤ 5 / 6 * (a i - 12) := by linarith
      _ ≤ 5 / 6 * ((5 / 6 : ℝ) ^ i * (a 0 - 12)) := by linarith
      _ = (5 / 6 : ℝ) ^ (i + 1) * (a 0 - 12) := by ring

/-- Lower bound, discrete form of `P ≥ log_{6/5}(1/eps)`. -/
theorem pow_le_eps (ha0 : 0 < a 0) (hstep : ∀ i < P, 5 / 6 * a i ≤ a (i + 1))
    (hstop : a P ≤ eps * a 0) : (5 / 6 : ℝ) ^ P ≤ eps :=
  le_of_mul_le_mul_right ((lower_geom hstep P le_rfl).trans hstop) ha0

/-- Sharp upper bound: `b i = a i - 12` contracts by `5/6`. -/
theorem sharp_upper (hstep : ∀ i < Q, a (i + 1) < 5 / 6 * a i + 2) (hbig : eps * a 0 < a Q) :
    eps * a 0 - 12 < (5 / 6 : ℝ) ^ Q * (a 0 - 12) := by
  have h := upper_geom hstep Q le_rfl
  linarith

theorem pos_of_h24 (heps0 : 0 < eps) {x : ℝ} (h24 : 24 ≤ eps * x) : 0 < x := by
  by_contra hc
  have h := mul_nonpos_of_nonneg_of_nonpos heps0.le (not_lt.mp hc)
  linarith

/-- Upper bound, discrete form of `P - 1 < log_{6/5}(2/eps)`. -/
theorem eps_half_lt_pow (heps0 : 0 < eps) (h24 : 24 ≤ eps * a 0)
    (hstep : ∀ i < Q, a (i + 1) < 5 / 6 * a i + 2) (hbig : eps * a 0 < a Q) :
    eps / 2 < (5 / 6 : ℝ) ^ Q := by
  have h := sharp_upper hstep hbig
  have ha0 : 0 < a 0 := pos_of_h24 heps0 h24
  have hp : 0 < (5 / 6 : ℝ) ^ Q := by positivity
  have h3 : eps / 2 * a 0 < (5 / 6 : ℝ) ^ Q * a 0 := by nlinarith
  exact lt_of_mul_lt_mul_right h3 ha0.le

theorem Traj.window (t : Traj a P eps) (heps0 : 0 < eps) (heps1 : eps < 1)
    (h24 : 24 ≤ eps * a 0) :
    1 ≤ P ∧ (5 / 6 : ℝ) ^ P ≤ eps ∧ eps / 2 < (5 / 6 : ℝ) ^ (P - 1) := by
  have ha0 : 0 < a 0 := pos_of_h24 heps0 h24
  have hP : 1 ≤ P := by
    by_contra hc
    have hP0 : P = 0 := by omega
    have h := t.stop
    rw [hP0] at h
    nlinarith [mul_pos (sub_pos.mpr heps1) ha0]
  exact ⟨hP, pow_le_eps ha0 t.step_lo t.stop,
    eps_half_lt_pow heps0 h24 (fun i hi => t.step_hi i (by omega)) (t.big (P - 1) (by omega))⟩

/-! ### Logarithms to base `6/5` -/

theorem inv_pow_eq (k : ℕ) : (6 / 5 : ℝ) ^ k = 1 / (5 / 6 : ℝ) ^ k := by
  rw [one_div, ← inv_pow]
  norm_num

theorem logb_pow_self (k : ℕ) : Real.logb (6 / 5) ((6 / 5 : ℝ) ^ k) = k := by
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
  simp

theorem logb_le_of_pow_le (heps0 : 0 < eps) (h : (5 / 6 : ℝ) ^ P ≤ eps) :
    Real.logb (6 / 5) (1 / eps) ≤ P := by
  have h1 : 1 / eps ≤ (6 / 5 : ℝ) ^ P := by
    rw [inv_pow_eq]
    exact one_div_le_one_div_of_le (by positivity) h
  have h2 := Real.logb_le_logb_of_le (b := 6 / 5) (by norm_num) (one_div_pos.mpr heps0) h1
  rwa [logb_pow_self] at h2

theorem lt_logb_of_lt_pow (heps0 : 0 < eps) (h : eps / 2 < (5 / 6 : ℝ) ^ Q) :
    (Q : ℝ) < Real.logb (6 / 5) (2 / eps) := by
  have h1 : (6 / 5 : ℝ) ^ Q < 2 / eps := by
    have e2 : 2 / eps = 1 / (eps / 2) := by field_simp
    rw [inv_pow_eq, e2]
    exact one_div_lt_one_div_of_lt (by positivity) h
  have h2 := Real.logb_lt_logb (b := 6 / 5) (by norm_num) (by positivity) h1
  rwa [logb_pow_self] at h2

set_option exponentiation.threshold 400 in
/-- `log_{6/5} 2 < 3.81`. -/
theorem logb_two_lt : Real.logb (6 / 5) 2 < 381 / 100 := by
  have hN : (2 : ℝ) ^ 100 * 5 ^ 381 < 6 ^ 381 := by
    exact_mod_cast (by norm_num : (2 ^ 100 * 5 ^ 381 : ℕ) < 6 ^ 381)
  have hR : (2 : ℝ) ^ 100 < (6 / 5 : ℝ) ^ 381 := by
    rw [div_pow, lt_div_iff₀ (by positivity)]
    exact hN
  have h : Real.logb (6 / 5) ((2 : ℝ) ^ 100) < Real.logb (6 / 5) ((6 / 5 : ℝ) ^ 381) :=
    Real.logb_lt_logb (by norm_num) (by positivity) hR
  rw [logb_pow_self, Real.logb_pow] at h
  push_cast at h
  linarith

set_option exponentiation.threshold 400 in
/-- `3.80 < log_{6/5} 2`. -/
theorem logb_two_gt : 380 / 100 < Real.logb (6 / 5) 2 := by
  have hN : (6 : ℝ) ^ 380 < 2 ^ 100 * 5 ^ 380 := by
    exact_mod_cast (by norm_num : (6 ^ 380 : ℕ) < 2 ^ 100 * 5 ^ 380)
  have hR : (6 / 5 : ℝ) ^ 380 < (2 : ℝ) ^ 100 := by
    rw [div_pow, div_lt_iff₀ (by positivity)]
    exact hN
  have h : Real.logb (6 / 5) ((6 / 5 : ℝ) ^ 380) < Real.logb (6 / 5) ((2 : ℝ) ^ 100) :=
    Real.logb_lt_logb (by norm_num) (by positivity) hR
  rw [logb_pow_self, Real.logb_pow] at h
  push_cast at h
  linarith

/-- Change of base: `log_{6/5} x = log_{6/5} 2 * log2 x`. -/
theorem logb_six_fifths (x : ℝ) :
    Real.logb (6 / 5) x = Real.logb (6 / 5) 2 * Real.logb 2 x := by
  have h2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have h65 : Real.log (6 / 5) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  simp only [Real.logb]
  field_simp

/-- **DEEP-REAL, log-size form.**  If `eps * a 0 ≥ 24` and `0 < eps < 1`, the number `P` of
passes satisfies `⌈log_{6/5}(1/eps)⌉ ≤ P ≤ ⌈log_{6/5}(2/eps)⌉ < log_{6/5}(1/eps) + 4.81`,
and `P ≥ 3.80 * log2(1/eps)`. -/
theorem Traj.bounds (t : Traj a P eps) (heps0 : 0 < eps) (heps1 : eps < 1)
    (h24 : 24 ≤ eps * a 0) :
    Real.logb (6 / 5) (1 / eps) ≤ P ∧
    ⌈Real.logb (6 / 5) (1 / eps)⌉₊ ≤ P ∧
    P ≤ ⌈Real.logb (6 / 5) (2 / eps)⌉₊ ∧
    (⌈Real.logb (6 / 5) (2 / eps)⌉₊ : ℝ) < Real.logb (6 / 5) (1 / eps) + 481 / 100 ∧
    (P : ℝ) < Real.logb (6 / 5) (1 / eps) + 481 / 100 ∧
    380 / 100 * Real.logb 2 (1 / eps) ≤ P := by
  obtain ⟨hP, hlo, hhi⟩ := t.window heps0 heps1 h24
  have h1 := logb_le_of_pow_le heps0 hlo
  have h2 := lt_logb_of_lt_pow heps0 hhi
  have hsplit : Real.logb (6 / 5) (2 / eps) =
      Real.logb (6 / 5) 2 + Real.logb (6 / 5) (1 / eps) := by
    rw [show 2 / eps = 2 * (1 / eps) by ring,
      Real.logb_mul (by norm_num) (one_div_pos.mpr heps0).ne']
  have hceil : P ≤ ⌈Real.logb (6 / 5) (2 / eps)⌉₊ := by
    have h3 : P - 1 < ⌈Real.logb (6 / 5) (2 / eps)⌉₊ := Nat.lt_ceil.mpr h2
    omega
  have hnn : 0 ≤ Real.logb (6 / 5) (2 / eps) := by
    have h3 : (0 : ℝ) ≤ ((P - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have hc1 := Nat.ceil_lt_add_one hnn
  have h381 := logb_two_lt
  have h380 := logb_two_gt
  have hceil' : (P : ℝ) ≤ (⌈Real.logb (6 / 5) (2 / eps)⌉₊ : ℝ) := by exact_mod_cast hceil
  refine ⟨h1, Nat.ceil_le.mpr h1, hceil, by linarith, by linarith, ?_⟩
  rw [logb_six_fifths] at h1
  have hl : 0 ≤ Real.logb 2 (1 / eps) :=
    Real.logb_nonneg (by norm_num) (by rw [le_div_iff₀ heps0]; linarith)
  nlinarith [mul_le_mul_of_nonneg_right h380.le hl]

/-! ### Theorem 7 (`eps = 1/2`) and the RSUH-T instances -/

theorem lt_of_pow_le_of_lt {k : ℕ} {e : ℝ} (h : (5 / 6 : ℝ) ^ P ≤ e) (hk : e < (5 / 6 : ℝ) ^ k) :
    k < P := by
  by_contra hc
  have h3 : (5 / 6 : ℝ) ^ k ≤ (5 / 6 : ℝ) ^ P :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  linarith

theorem lt_of_lt_pow_of_le {k : ℕ} {e : ℝ} (h : e < (5 / 6 : ℝ) ^ Q) (hk : (5 / 6 : ℝ) ^ k ≤ e) :
    Q < k := by
  by_contra hc
  have h3 : (5 / 6 : ℝ) ^ Q ≤ (5 / 6 : ℝ) ^ k :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  linarith

/-- With target exponent `1/2` at least 4 passes are needed (`(5/6)^3 > 1/2`). -/
theorem theorem7_ge_four (ha0 : 0 < a 0) (hstep : ∀ i < P, 5 / 6 * a i ≤ a (i + 1))
    (hstop : a P ≤ 1 / 2 * a 0) : 4 ≤ P :=
  lt_of_pow_le_of_lt (pow_le_eps ha0 hstep hstop) (by norm_num)

/-- **Theorem 7 is exactly 4 passes when `log2 m ≥ 351`.** -/
theorem theorem7_exactly_four (t : Traj a P (1 / 2)) (h351 : 351 ≤ a 0) : P = 4 := by
  have h4 := theorem7_ge_four (by linarith) t.step_lo t.stop
  by_contra hc
  have hu := upper_geom t.step_hi 4 (by omega)
  have hb := t.big 4 (by omega)
  have e : (5 / 6 : ℝ) ^ 4 = 625 / 1296 := by norm_num
  rw [e] at hu
  linarith

/-- **Theorem 7 is 4 to 7 passes when `log2 m ≥ 48`.** -/
theorem theorem7_four_to_seven (t : Traj a P (1 / 2)) (h48 : 48 ≤ a 0) : 4 ≤ P ∧ P ≤ 7 := by
  refine ⟨theorem7_ge_four (by linarith) t.step_lo t.stop, ?_⟩
  by_contra hc
  have hu := upper_geom t.step_hi 7 (by omega)
  have hb := t.big 7 (by omega)
  have e : (5 / 6 : ℝ) ^ 7 = 78125 / 279936 := by norm_num
  rw [e] at hu
  linarith

/-- RSUH-T at `L = 64`, `s* = 8` (`eps = s*/L`): between 12 and 16 passes
(`log_{6/5} 8 = 11.4`, `log_{6/5} 16 = 15.2`). -/
theorem rsuh_L64 (t : Traj a P (8 / 64)) (h24 : 24 ≤ 8 / 64 * a 0) : 12 ≤ P ∧ P ≤ 16 := by
  obtain ⟨hP, hlo, hhi⟩ := t.window (by norm_num) (by norm_num) h24
  have h1 : 11 < P := lt_of_pow_le_of_lt hlo (by norm_num)
  have h2 : P - 1 < 16 := lt_of_lt_pow_of_le hhi (by norm_num)
  omega

/-- RSUH-T at `L = 1024`, `s* = 12` (`eps = s*/L`): between 25 and 29 passes
(`log_{6/5}(1024/12) = 24.4`, `log_{6/5}(2048/12) = 28.2`). -/
theorem rsuh_L1024 (t : Traj a P (12 / 1024)) (h24 : 24 ≤ 12 / 1024 * a 0) :
    25 ≤ P ∧ P ≤ 29 := by
  obtain ⟨hP, hlo, hhi⟩ := t.window (by norm_num) (by norm_num) h24
  have h1 : 24 < P := lt_of_pow_le_of_lt hlo (by norm_num)
  have h2 : P - 1 < 29 := lt_of_lt_pow_of_le hhi (by norm_num)
  omega

/-! ### Sharpness in the log-size model -/

/-- The trajectory `a (i+1) = (5/6) a i + 2 - δ` started at `a0`. -/
noncomputable def nearTop (a0 δ : ℝ) (i : ℕ) : ℝ :=
  (12 - 6 * δ) + (5 / 6 : ℝ) ^ i * (a0 - 12 + 6 * δ)

theorem nearTop_zero (a0 δ : ℝ) : nearTop a0 δ 0 = a0 := by
  simp [nearTop]

theorem nearTop_succ (a0 δ : ℝ) (i : ℕ) :
    nearTop a0 δ (i + 1) = 5 / 6 * nearTop a0 δ i + 2 - δ := by
  simp only [nearTop]
  ring

/-- With `log2 m = 350` the log-size recursion allows 5 passes for target exponent `1/2`:
the threshold 351 of `theorem7_exactly_four` cannot be lowered to 350. -/
theorem theorem7_sharp_350 : ∃ a : ℕ → ℝ, a 0 = 350 ∧ Traj a 5 (1 / 2) := by
  refine ⟨nearTop 350 (1 / 4000), nearTop_zero _ _, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro i _
    rw [nearTop_succ]
    linarith
  · intro i _
    rw [nearTop_succ]
    linarith
  · intro i hi
    rw [nearTop_zero]
    interval_cases i <;> norm_num [nearTop]
  · rw [nearTop_zero]
    norm_num [nearTop]

/-- With `log2 m = 48` the log-size recursion allows 7 passes for target exponent `1/2`. -/
theorem theorem7_sharp_48 : ∃ a : ℕ → ℝ, a 0 = 48 ∧ Traj a 7 (1 / 2) := by
  refine ⟨nearTop 48 (1 / 100), nearTop_zero _ _, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro i _
    rw [nearTop_succ]
    linarith
  · intro i _
    rw [nearTop_succ]
    linarith
  · intro i hi
    rw [nearTop_zero]
    interval_cases i <;> norm_num [nearTop]
  · rw [nearTop_zero]
    norm_num [nearTop]

/-! ### The discrete model: part sizes -/

/-- Conclusion of Corollary PASS for a non-median part of size `S` returned by a pass on `n`
keys: `2 n^(5/6) ≤ S + 1` and `S < 4 n^(5/6)`, written without real numbers. -/
def PassRel (n S : ℕ) : Prop := 64 * n ^ 5 ≤ (S + 1) ^ 6 ∧ S ^ 6 < 4096 * n ^ 5

theorem pos_of_lower {n S : ℕ} (hn : 1 ≤ n) (h : 64 * n ^ 5 ≤ (S + 1) ^ 6) : 1 ≤ S := by
  by_contra hS
  have hS0 : S = 0 := by omega
  subst hS0
  have h1 : 1 ≤ n ^ 5 := Nat.one_le_pow _ _ hn
  have e : (0 + 1) ^ 6 = 1 := by norm_num
  rw [e] at h
  omega

theorem pow_le_of_lower {n S : ℕ} (hn : 1 ≤ n) (h : 64 * n ^ 5 ≤ (S + 1) ^ 6) :
    n ^ 5 ≤ S ^ 6 := by
  have hS := pos_of_lower hn h
  have h3 : (S + 1) ^ 6 ≤ (2 * S) ^ 6 := Nat.pow_le_pow_left (by omega) 6
  have e : (2 : ℕ) ^ 6 = 64 := by norm_num
  rw [Nat.mul_pow, e] at h3
  omega

/-- `log2 S ≥ (5/6) log2 n`. -/
theorem log_lower {n S : ℕ} (hn : 1 ≤ n) (h : 64 * n ^ 5 ≤ (S + 1) ^ 6) :
    5 / 6 * Real.logb 2 n ≤ Real.logb 2 S := by
  have h1 : (n : ℝ) ^ 5 ≤ (S : ℝ) ^ 6 := by exact_mod_cast pow_le_of_lower hn h
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (pow_pos hn' 5) h1
  rw [Real.logb_pow, Real.logb_pow] at h2
  push_cast at h2
  linarith

/-- `log2 S < (5/6) log2 n + 2`. -/
theorem log_upper {n S : ℕ} (hn : 1 ≤ n) (hS : 1 ≤ S) (h : S ^ 6 < 4096 * n ^ 5) :
    Real.logb 2 S < 5 / 6 * Real.logb 2 n + 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  have h0 : (S : ℝ) ^ 6 < 4096 * (n : ℝ) ^ 5 := by exact_mod_cast h
  have e : (4096 : ℝ) = (2 : ℝ) ^ 12 := by norm_num
  rw [e] at h0
  have h2 := Real.logb_lt_logb (b := 2) (by norm_num) (pow_pos hS' 6) h0
  rw [Real.logb_mul (by norm_num) (pow_pos hn' 5).ne', Real.logb_pow, Real.logb_pow,
    Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at h2
  push_cast at h2
  linarith

/-- Sizes `n 0 = m, n 1, ..., n P` of the parts containing a key that never becomes a median
part, in the recursion that passes every part with more than `m^eps` keys. -/
structure Chain (m : ℕ) (eps : ℝ) (n : ℕ → ℕ) (P : ℕ) : Prop where
  start : n 0 = m
  pass : ∀ i < P, PassRel (n i) (n (i + 1))
  big : ∀ i < P, (m : ℝ) ^ eps < n i
  stop : (n P : ℝ) ≤ (m : ℝ) ^ eps

variable {m : ℕ} {n : ℕ → ℕ}

theorem sizes_pos (hm : 1 ≤ m) (h0 : n 0 = m)
    (hpass : ∀ i < P, 64 * n i ^ 5 ≤ (n (i + 1) + 1) ^ 6) : ∀ i ≤ P, 1 ≤ n i := by
  intro i
  induction i with
  | zero => intro _; rw [h0]; exact hm
  | succ i ih =>
    intro hi
    exact pos_of_lower (ih (by omega)) (hpass i (by omega))

theorem two_le_of_h24 (heps0 : 0 < eps) (h24 : 24 ≤ eps * Real.logb 2 m) : 2 ≤ m := by
  have h := pos_of_h24 heps0 h24
  by_contra hc
  have h01 : m = 0 ∨ m = 1 := by omega
  rcases h01 with rfl | rfl <;> simp at h

/-- A chain of part sizes gives a log-size trajectory. -/
theorem Chain.traj (hm : 1 ≤ m) (c : Chain m eps n P) :
    Traj (fun i => Real.logb 2 (n i)) P eps := by
  have hpos := sizes_pos hm c.start (fun i hi => (c.pass i hi).1)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hme : (0 : ℝ) < (m : ℝ) ^ eps := Real.rpow_pos_of_pos hm' eps
  have hlog : Real.logb 2 ((m : ℝ) ^ eps) = eps * Real.logb 2 m :=
    Real.logb_rpow_eq_mul_logb_of_pos hm'
  have h0 : Real.logb 2 (n 0) = Real.logb 2 m := by rw [c.start]
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, ?_⟩
  · exact log_lower (hpos i (by omega)) (c.pass i hi).1
  · exact log_upper (hpos i (by omega)) (hpos (i + 1) (by omega)) (c.pass i hi).2
  · show eps * Real.logb 2 (n 0) < Real.logb 2 (n i)
    rw [h0, ← hlog]
    exact Real.logb_lt_logb (by norm_num) hme (c.big i hi)
  · show Real.logb 2 (n P) ≤ eps * Real.logb 2 (n 0)
    rw [h0, ← hlog]
    have hP : (0 : ℝ) < n P := by exact_mod_cast hpos P le_rfl
    exact Real.logb_le_logb_of_le (by norm_num) hP c.stop

/-- **Corollary DEEP-REAL** (number of passes of the deep split).  Let `m` keys be split until
all parts have at most `m^eps` keys, with `eps * log2 m ≥ 24` and `0 < eps < 1`, and let
`n 0 = m, ..., n P` be the sizes of the parts containing a key that never becomes a median
part (`P` = number of passes in which the key takes part).  Then
`⌈log_{6/5}(1/eps)⌉ ≤ P ≤ ⌈log_{6/5}(2/eps)⌉ < log_{6/5}(1/eps) + 4.81`, and
`P ≥ 3.80 * log2(1/eps)`. -/
theorem deep_real (heps0 : 0 < eps) (heps1 : eps < 1) (h24 : 24 ≤ eps * Real.logb 2 m)
    (c : Chain m eps n P) :
    ⌈Real.logb (6 / 5) (1 / eps)⌉₊ ≤ P ∧
    P ≤ ⌈Real.logb (6 / 5) (2 / eps)⌉₊ ∧
    (⌈Real.logb (6 / 5) (2 / eps)⌉₊ : ℝ) < Real.logb (6 / 5) (1 / eps) + 481 / 100 ∧
    Real.logb (6 / 5) (1 / eps) ≤ P ∧
    (P : ℝ) < Real.logb (6 / 5) (1 / eps) + 481 / 100 ∧
    380 / 100 * Real.logb 2 (1 / eps) ≤ P := by
  have hm := two_le_of_h24 heps0 h24
  have t := c.traj (by omega)
  have h24' : 24 ≤ eps * (fun i => Real.logb 2 (n i)) 0 := by
    show 24 ≤ eps * Real.logb 2 (n 0)
    rw [c.start]
    exact h24
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := t.bounds heps0 heps1 h24'
  exact ⟨h2, h3, h4, h1, h5, h6⟩

/-- **Lower bound alone** (robust form): it uses only the lower half `2 n^(5/6) ≤ S + 1` of the
pass relation and the stopping rule; no condition `eps * log2 m ≥ 24`, no `eps < 1`. -/
theorem deep_real_lower (hm : 2 ≤ m) (heps0 : 0 < eps) (h0 : n 0 = m)
    (hpass : ∀ i < P, 64 * n i ^ 5 ≤ (n (i + 1) + 1) ^ 6)
    (hstop : (n P : ℝ) ≤ (m : ℝ) ^ eps) :
    (5 / 6 : ℝ) ^ P ≤ eps ∧ ⌈Real.logb (6 / 5) (1 / eps)⌉₊ ≤ P ∧
    380 / 100 * Real.logb 2 (1 / eps) ≤ P := by
  have hpos := sizes_pos (by omega) h0 hpass
  have hm' : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm1 : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
  have hlog : Real.logb 2 ((m : ℝ) ^ eps) = eps * Real.logb 2 m :=
    Real.logb_rpow_eq_mul_logb_of_pos hm'
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ, ∀ i, a i = Real.logb 2 (n i) := ⟨_, fun _ => rfl⟩
  have ha0 : a 0 = Real.logb 2 m := by rw [ha, h0]
  have hpos0 : 0 < a 0 := by
    rw [ha0]
    exact Real.logb_pos (by norm_num) hm1
  have hstep : ∀ i < P, 5 / 6 * a i ≤ a (i + 1) := by
    intro i hi
    rw [ha, ha]
    exact log_lower (hpos i (by omega)) (hpass i hi)
  have hstop' : a P ≤ eps * a 0 := by
    rw [ha, ha0, ← hlog]
    have hP : (0 : ℝ) < n P := by exact_mod_cast hpos P le_rfl
    exact Real.logb_le_logb_of_le (by norm_num) hP hstop
  have h1 := pow_le_eps hpos0 hstep hstop'
  have h2 := logb_le_of_pow_le heps0 h1
  refine ⟨h1, Nat.ceil_le.mpr h2, ?_⟩
  rw [logb_six_fifths] at h2
  rcases le_or_gt eps 1 with heps1 | heps1
  · have hl : 0 ≤ Real.logb 2 (1 / eps) :=
      Real.logb_nonneg (by norm_num) (by rw [le_div_iff₀ heps0]; linarith)
    nlinarith [mul_le_mul_of_nonneg_right logb_two_gt.le hl]
  · have hl : Real.logb 2 (1 / eps) ≤ 0 :=
      Real.logb_nonpos (by norm_num) (one_div_pos.mpr heps0).le
        (by rw [div_le_iff₀ heps0]; linarith)
    have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
    linarith

/-- Every passed part has more than `2^24` keys, so Corollary PASS (which needs `n ≥ 4096`)
applies to it. -/
theorem Chain.passed_large (heps0 : 0 < eps) (h24 : 24 ≤ eps * Real.logb 2 m)
    (c : Chain m eps n P) : ∀ i < P, 2 ^ 24 < n i := by
  have hm := two_le_of_h24 heps0 h24
  have hm' : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hme : (0 : ℝ) < (m : ℝ) ^ eps := Real.rpow_pos_of_pos hm' eps
  have h : (2 : ℝ) ^ 24 ≤ (m : ℝ) ^ eps := by
    rw [← Real.logb_le_logb (b := 2) (by norm_num) (by positivity) hme,
      Real.logb_rpow_eq_mul_logb_of_pos hm', Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]
    push_cast
    linarith
  intro i hi
  have h1 := c.big i hi
  have h2 : ((2 ^ 24 : ℕ) : ℝ) < n i := by
    push_cast
    linarith
  exact_mod_cast h2

theorem logb_of_two_pow_le {k : ℕ} (h : 2 ^ k ≤ m) : (k : ℝ) ≤ Real.logb 2 m := by
  have h1 : (2 : ℝ) ^ k ≤ m := by exact_mod_cast h
  have h2 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h1
  rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h2

/-- Theorem 7 (pieces of at most `sqrt m` keys) is exactly 4 passes for `m ≥ 2^351`. -/
theorem Chain.theorem7_exactly_four (hm : 2 ^ 351 ≤ m) (c : Chain m (1 / 2) n P) : P = 4 := by
  have h1 : 1 ≤ m := le_trans Nat.one_le_two_pow hm
  have h := logb_of_two_pow_le hm
  refine _root_.V65.DEEPREAL.theorem7_exactly_four (c.traj h1) ?_
  show 351 ≤ Real.logb 2 (n 0)
  rw [c.start]
  exact_mod_cast h

/-- Theorem 7 is 4 to 7 passes for `m ≥ 2^48`. -/
theorem Chain.theorem7_four_to_seven (hm : 2 ^ 48 ≤ m) (c : Chain m (1 / 2) n P) :
    4 ≤ P ∧ P ≤ 7 := by
  have h1 : 1 ≤ m := le_trans Nat.one_le_two_pow hm
  have h := logb_of_two_pow_le hm
  refine _root_.V65.DEEPREAL.theorem7_four_to_seven (c.traj h1) ?_
  show 48 ≤ Real.logb 2 (n 0)
  rw [c.start]
  exact_mod_cast h

/-! ### Median parts -/

/-- With `θ ≥ 4 n^(5/6)` and the split count of Lemma REAL (iii), the number `k` of median
parts of a pass on `n` keys satisfies `64 k^6 < n`, i.e. `k < n^(1/6) / 2`. -/
theorem median_count {n θ k : ℕ} (hn : 1 ≤ n) (h1 : 4096 * n ^ 5 ≤ θ ^ 6)
    (hk : (k + 1) * ((θ + 1) / 2 - 1) + k ≤ n) : 64 * k ^ 6 < n := by
  have hθ : 4 ≤ θ := by
    by_contra hlt
    have h4 : θ ^ 6 ≤ 3 ^ 6 := Nat.pow_le_pow_left (by omega) 6
    have h5 : 1 ≤ n ^ 5 := Nat.one_le_pow _ _ hn
    have e : (3 : ℕ) ^ 6 = 729 := by norm_num
    rw [e] at h4
    omega
  have hkθ : k * θ < 2 * n := by
    obtain ⟨h, hh⟩ : ∃ h, h = (θ + 1) / 2 - 1 := ⟨_, rfl⟩
    rw [← hh] at hk
    have h2 : θ ≤ 2 * (h + 1) := by omega
    have h3 : 1 ≤ h := by omega
    have h4 : k * θ ≤ k * (2 * (h + 1)) := Nat.mul_le_mul_left k h2
    nlinarith
  have h6 : (k * θ) ^ 6 < (2 * n) ^ 6 := Nat.pow_lt_pow_left hkθ (by norm_num)
  rw [Nat.mul_pow, Nat.mul_pow] at h6
  have h7 : k ^ 6 * (4096 * n ^ 5) ≤ k ^ 6 * θ ^ 6 := Nat.mul_le_mul_left _ h1
  have h8 : (64 * k ^ 6) * n ^ 5 < n * n ^ 5 := by
    have e : n ^ 6 = n * n ^ 5 := by ring
    have e2 : (2 : ℕ) ^ 6 = 64 := by norm_num
    rw [e, e2] at h6
    nlinarith
  exact Nat.lt_of_mul_lt_mul_right h8

/-- The median parts (one key each) hold less than an `n^(-5/6)` fraction of a passed part
of `n` keys. -/
theorem median_fraction {n θ k : ℕ} (hn : 1 ≤ n) (h1 : 4096 * n ^ 5 ≤ θ ^ 6)
    (hk : (k + 1) * ((θ + 1) / 2 - 1) + k ≤ n) :
    (k : ℝ) / n < (n : ℝ) ^ (-(5 / 6) : ℝ) := by
  have h := median_count hn h1 hk
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hk0 : (0 : ℝ) ≤ (k : ℝ) ^ 6 := by positivity
  have hk6 : (k : ℝ) ^ 6 < n := by
    have h2 : (64 : ℝ) * (k : ℝ) ^ 6 < n := by exact_mod_cast h
    linarith
  have hk1 : (k : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 6) := by
    by_contra hc
    have h3 : ((n : ℝ) ^ ((1 : ℝ) / 6)) ^ 6 ≤ (k : ℝ) ^ 6 :=
      pow_le_pow_left₀ (by positivity) (not_lt.mp hc) 6
    have e : ((n : ℝ) ^ ((1 : ℝ) / 6)) ^ 6 = n := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn'.le]
      norm_num
    linarith
  have e : (n : ℝ) ^ (-(5 / 6) : ℝ) = (n : ℝ) ^ ((1 : ℝ) / 6) / n := by
    rw [show (-(5 / 6) : ℝ) = 1 / 6 - 1 by norm_num, Real.rpow_sub_one hn'.ne']
  rw [e]
  gcongr

/-! ### Non-vacuity of the discrete model -/

/-- Part sizes `2^48, 2^41, 2^36, 2^31, 2^27, 2^24`. -/
def wit : ℕ → ℕ
  | 0 => 2 ^ 48
  | 1 => 2 ^ 41
  | 2 => 2 ^ 36
  | 3 => 2 ^ 31
  | 4 => 2 ^ 27
  | _ => 2 ^ 24

theorem sqrt48 : (((2 : ℕ) ^ 48 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) = 2 ^ 24 := by
  have e : (((2 : ℕ) ^ 48 : ℕ) : ℝ) = ((2 : ℝ) ^ 24) ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    norm_num
  rw [e, ← Real.rpow_mul (by positivity)]
  norm_num

/-- A chain with `m = 2^48`, `eps = 1/2` (so `eps * log2 m = 24`) and `P = 5` passes exists:
the hypotheses of `deep_real` are satisfiable. -/
theorem chain_exists :
    Chain (2 ^ 48) (1 / 2) wit 5 ∧ (24 : ℝ) ≤ 1 / 2 * Real.logb 2 ((2 ^ 48 : ℕ) : ℝ) := by
  refine ⟨⟨rfl, ?_, ?_, ?_⟩, ?_⟩
  · intro i hi
    interval_cases i <;> simp only [wit, PassRel] <;> norm_num
  · intro i hi
    rw [sqrt48]
    interval_cases i <;> simp only [wit] <;> norm_num
  · rw [sqrt48]
    simp only [wit]
    norm_num
  · have h := logb_of_two_pow_le (m := 2 ^ 48) (k := 48) le_rfl
    push_cast at h ⊢
    linarith

end V65.DEEPREAL

#print axioms V65.DEEPREAL.deep_real
#print axioms V65.DEEPREAL.deep_real_lower
#print axioms V65.DEEPREAL.Traj.bounds
#print axioms V65.DEEPREAL.Traj.window
#print axioms V65.DEEPREAL.Chain.passed_large
#print axioms V65.DEEPREAL.Chain.theorem7_exactly_four
#print axioms V65.DEEPREAL.Chain.theorem7_four_to_seven
#print axioms V65.DEEPREAL.theorem7_sharp_350
#print axioms V65.DEEPREAL.theorem7_sharp_48
#print axioms V65.DEEPREAL.rsuh_L64
#print axioms V65.DEEPREAL.rsuh_L1024
#print axioms V65.DEEPREAL.median_count
#print axioms V65.DEEPREAL.median_fraction
#print axioms V65.DEEPREAL.chain_exists
