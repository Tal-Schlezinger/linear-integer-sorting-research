import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Claim L4-P (v65, explorer "literature"): Proposition P, corrected form

Deterministic core of "packed sorting costs more than one operation per key on a whole-unit
group at every scale".  Nothing here is a statement about an algorithm or a running time: the
file proves the arithmetic that the claim rests on, for the cost *expressions* quoted from the
literature.

## Setting

`μ, L, s : ℕ`, `1 ≤ s ≤ L`.  A whole scale-`s` unit has `m = 2^(μ s)` keys, its window has
`omega μ s = μ (2^s - 1)` bits, the word has `omega μ L = μ (2^L - 1)` bits, and
`K L s = ⌊(2^L - 1)/(2^s - 1)⌋` windows fit in a word.

## Results

* `K_eq_word_div_window`, `K_pos`, `K_self`, `K_one`: `K` is the number of windows per word,
  `K ≥ 1`, `K(L) = 1`, `K(1) = 2^L - 1`.
* `proposition_P`: a cost `(m/K(s)) log2 m` is, per key, `μ s / K(s)`, and
  `μ/(2^L-1) ≤ μ s (2^s-1)/(2^L-1) ≤ μ s / K(s)`.
* `proposition_P_coding`: for any injective coding of the `2^(μ s)` keys by `f`-bit fields,
  `f ≥ μ s`, and with `K' = ⌊μ(2^L-1)/f⌋ ≥ 1` fields per word,
  `μ/(2^L-1) ≤ μ s^2/(2^L-1) ≤ μ s / K'`.
* `test_regime`, `test_regime_exists`: if `μ (2^L-1) = (μ L)^(3/2)` then
  `μ/(2^L-1) = (2^L-1)/L^3 = sqrt(μ L)/L^2`; the regime is realised by `μ = (2^L-1)^2/L^3`.
* `floor_gt_one_iff`: `(2^L-1)/L^3 > 1` iff `L ≥ 10`.
* `floor_gt_logb_iff`: for `L ≥ 2`, `(2^L-1)/L^3 > log2 L` iff `L ≥ 13`
  (`floor_gt_logb_one`: at `L = 1` it also holds, `1 > 0`; the claim's "exactly for `L ≥ 13`"
  needs `L ≥ 2`).
* `pant_williams_form`, `bbn_form`: the Pant-Williams expression `N u log N / w` on such a group
  is per key exactly `μ s (2^s-1)/(2^L-1)`; the Belazzougui-Brodal-Nielsen expression is at least
  `(N/K) log N`.
* `subgroup_gt_one_iff`: `log2(m')/K > 1` iff `log2 m' > K`.
* `linear_sort_cond_iff`, `linear_sort_needs_half`: with `W = λ^(3/2)` and `log m_j = λ/2^j`,
  `W ≥ (log m_j)^2 ℓ` iff `4^j ≥ sqrt(λ) ℓ`; in the test regime with `L ≥ 8` and
  `ℓ = log2(λ/2^j)` this forces `j ≥ L/2` and `2^j > L` (scale `L/2^j` below 1).
* `kirkpatrick_reisch_min`: `log2(L/x) + (x - log2 x) ≥ log2 L + (x₀ - 2 log2 x₀)` for all
  `x > 0`, where `x₀ = 2/ln 2` (about 2.9), with equality at `x = x₀`.
-/

namespace V65.L4P

/-- Window width of a scale-`s` unit, in bits. -/
def omega (μ s : ℕ) : ℕ := μ * (2 ^ s - 1)

/-- Number of scale-`s` windows per word. -/
def K (L s : ℕ) : ℕ := (2 ^ L - 1) / (2 ^ s - 1)

/-! ## Basic facts on `K` -/

theorem two_pow_sub_one_pos {s : ℕ} (hs : 1 ≤ s) : 0 < 2 ^ s - 1 := by
  have : 2 ^ 1 ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs
  omega

theorem cast_two_pow_sub_one (n : ℕ) : ((2 ^ n - 1 : ℕ) : ℝ) = (2 : ℝ) ^ n - 1 := by
  have h : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  rw [Nat.cast_sub h]
  push_cast
  ring

theorem real_two_pow_sub_one_pos {s : ℕ} (hs : 1 ≤ s) : (0 : ℝ) < (2 : ℝ) ^ s - 1 := by
  rw [← cast_two_pow_sub_one]
  exact_mod_cast two_pow_sub_one_pos hs

/-- `K` is the word width divided by the window width (rounded down). -/
theorem K_eq_word_div_window (μ L s : ℕ) (hμ : 0 < μ) : omega μ L / omega μ s = K L s := by
  unfold omega K
  exact Nat.mul_div_mul_left _ _ hμ

theorem K_pos {L s : ℕ} (hs : 1 ≤ s) (hsL : s ≤ L) : 1 ≤ K L s := by
  unfold K
  have h1 : 2 ^ s ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hsL
  exact Nat.div_pos (by omega) (two_pow_sub_one_pos hs)

/-- At `s = L` one window fills the word (`K = 1`). -/
theorem K_self {L : ℕ} (hL : 1 ≤ L) : K L L = 1 := by
  unfold K
  exact Nat.div_self (two_pow_sub_one_pos hL)

theorem K_one (L : ℕ) : K L 1 = 2 ^ L - 1 := by
  unfold K
  simp

theorem K_cast_le (L s : ℕ) : (K L s : ℝ) ≤ ((2 : ℝ) ^ L - 1) / ((2 : ℝ) ^ s - 1) := by
  unfold K
  calc (((2 ^ L - 1) / (2 ^ s - 1) : ℕ) : ℝ)
      ≤ ((2 ^ L - 1 : ℕ) : ℝ) / ((2 ^ s - 1 : ℕ) : ℝ) := Nat.cast_div_le
    _ = _ := by rw [cast_two_pow_sub_one, cast_two_pow_sub_one]

/-! ## Proposition P -/

theorem logb_two_pow (n : ℕ) : Real.logb 2 ((2 : ℝ) ^ n) = n := by
  rw [← Real.rpow_natCast]
  exact Real.logb_rpow (by norm_num) (by norm_num)

/-- A cost `(m/K) log2 m` with `m = 2^(μ s)` is `μ s / K` per key. -/
theorem cost_per_key (μ s K : ℕ) :
    ((2 : ℝ) ^ (μ * s) / K * Real.logb 2 ((2 : ℝ) ^ (μ * s))) / (2 : ℝ) ^ (μ * s)
      = (μ * s : ℝ) / K := by
  rw [logb_two_pow]
  have h : (2 : ℝ) ^ (μ * s) ≠ 0 := by positivity
  push_cast
  field_simp

/-- The two inequalities of Proposition P, for the per-key value `μ s / K(s)`. -/
theorem perkey_window (μ L s : ℕ) (hs : 1 ≤ s) (hsL : s ≤ L) :
    (μ : ℝ) / ((2 : ℝ) ^ L - 1) ≤ μ * s * ((2 : ℝ) ^ s - 1) / ((2 : ℝ) ^ L - 1) ∧
    (μ * s * ((2 : ℝ) ^ s - 1)) / ((2 : ℝ) ^ L - 1) ≤ (μ * s : ℝ) / K L s := by
  have hA : (0 : ℝ) < (2 : ℝ) ^ L - 1 := real_two_pow_sub_one_pos (hs.trans hsL)
  have hb : (0 : ℝ) < (2 : ℝ) ^ s - 1 := real_two_pow_sub_one_pos hs
  have hb1 : (1 : ℝ) ≤ (2 : ℝ) ^ s - 1 := by
    rw [← cast_two_pow_sub_one]
    exact_mod_cast two_pow_sub_one_pos hs
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hμ : (0 : ℝ) ≤ μ := Nat.cast_nonneg _
  have hK : (0 : ℝ) < K L s := by exact_mod_cast K_pos hs hsL
  constructor
  · apply div_le_div_of_nonneg_right _ hA.le
    calc (μ : ℝ) = μ * 1 * 1 := by ring
      _ ≤ μ * s * ((2 : ℝ) ^ s - 1) := by gcongr
  · rw [div_le_div_iff₀ hA hK]
    have hKb : (K L s : ℝ) * ((2 : ℝ) ^ s - 1) ≤ (2 : ℝ) ^ L - 1 :=
      (le_div_iff₀ hb).mp (K_cast_le L s)
    have hms : (0 : ℝ) ≤ μ * s := by positivity
    calc (μ : ℝ) * s * ((2 : ℝ) ^ s - 1) * K L s
        = μ * s * (K L s * ((2 : ℝ) ^ s - 1)) := by ring
      _ ≤ μ * s * ((2 : ℝ) ^ L - 1) := mul_le_mul_of_nonneg_left hKb hms

/-- **Proposition P (window form).**  For a whole scale-`s` unit (`m = 2^(μ s)` keys,
`K(s)` windows per word), a cost `(m/K(s)) log2 m` is per key at least
`μ s (2^s-1)/(2^L-1)`, which is at least `μ/(2^L-1)`. -/
theorem proposition_P (μ L s : ℕ) (hs : 1 ≤ s) (hsL : s ≤ L) :
    (μ : ℝ) / ((2 : ℝ) ^ L - 1) ≤ μ * s * ((2 : ℝ) ^ s - 1) / ((2 : ℝ) ^ L - 1) ∧
    (μ * s * ((2 : ℝ) ^ s - 1)) / ((2 : ℝ) ^ L - 1) ≤
      ((2 : ℝ) ^ (μ * s) / K L s * Real.logb 2 ((2 : ℝ) ^ (μ * s))) / (2 : ℝ) ^ (μ * s) := by
  rw [cost_per_key]
  exact perkey_window μ L s hs hsL

/-- An injective coding of `2^(μ s)` keys by `f`-bit fields has `f ≥ μ s`. -/
theorem code_width (μ s f : ℕ) (c : Fin (2 ^ (μ * s)) → (Fin f → Bool))
    (hc : Function.Injective c) : μ * s ≤ f := by
  have h := Fintype.card_le_of_injective c hc
  simp only [Fintype.card_fin, Fintype.card_fun, Fintype.card_bool] at h
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h

/-- Per-key value with `f`-bit fields, `f ≥ μ s`, and `K' = ⌊μ(2^L-1)/f⌋ ≥ 1` fields per word. -/
theorem perkey_general (μ L s f : ℕ) (hs : 1 ≤ s) (hf : μ * s ≤ f)
    (hK : 1 ≤ omega μ L / f) :
    (μ : ℝ) / ((2 : ℝ) ^ L - 1) ≤ μ * (s : ℝ) ^ 2 / ((2 : ℝ) ^ L - 1) ∧
    (μ * (s : ℝ) ^ 2) / ((2 : ℝ) ^ L - 1) ≤ (μ * s : ℝ) / ((omega μ L / f : ℕ) : ℝ) := by
  set K' := omega μ L / f with hK'
  have h1 : K' * f ≤ μ * (2 ^ L - 1) := Nat.div_mul_le_self _ _
  have hμ0 : 0 < μ := by
    rcases Nat.eq_zero_or_pos μ with h | h
    · subst h
      simp [omega] at hK'
      omega
    · exact h
  have h2 : μ * (K' * s) ≤ μ * (2 ^ L - 1) := by
    calc μ * (K' * s) = K' * (μ * s) := by ring
      _ ≤ K' * f := Nat.mul_le_mul_left _ hf
      _ ≤ _ := h1
  have h3 : K' * s ≤ 2 ^ L - 1 := Nat.le_of_mul_le_mul_left h2 hμ0
  have h3r : (K' : ℝ) * s ≤ (2 : ℝ) ^ L - 1 := by
    rw [← cast_two_pow_sub_one]
    exact_mod_cast h3
  have hKr : (0 : ℝ) < K' := by exact_mod_cast hK
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hA : (0 : ℝ) < (2 : ℝ) ^ L - 1 := by
    have : (0 : ℝ) < (K' : ℝ) * s := by positivity
    linarith
  have hμ : (0 : ℝ) ≤ μ := Nat.cast_nonneg _
  constructor
  · apply div_le_div_of_nonneg_right _ hA.le
    calc (μ : ℝ) = μ * 1 ^ 2 := by ring
      _ ≤ μ * (s : ℝ) ^ 2 := by gcongr
  · rw [div_le_div_iff₀ hA hKr]
    have hms : (0 : ℝ) ≤ μ * s := by positivity
    calc (μ : ℝ) * (s : ℝ) ^ 2 * K' = μ * s * (K' * s) := by ring
      _ ≤ μ * s * ((2 : ℝ) ^ L - 1) := mul_le_mul_of_nonneg_left h3r hms

/-- **Proposition P (coding form).**  For any injective fixed-length coding of the keys of a
whole scale-`s` unit by `f`-bit fields, with `K' = ⌊W/f⌋ ≥ 1` fields per `W = μ(2^L-1)`-bit word,
a cost `(m/K') log2 m` is per key at least `μ s^2/(2^L-1) ≥ μ/(2^L-1)`. -/
theorem proposition_P_coding (μ L s f : ℕ) (hs : 1 ≤ s)
    (c : Fin (2 ^ (μ * s)) → (Fin f → Bool)) (hc : Function.Injective c)
    (hK : 1 ≤ omega μ L / f) :
    (μ : ℝ) / ((2 : ℝ) ^ L - 1) ≤ μ * (s : ℝ) ^ 2 / ((2 : ℝ) ^ L - 1) ∧
    (μ * (s : ℝ) ^ 2) / ((2 : ℝ) ^ L - 1) ≤
      ((2 : ℝ) ^ (μ * s) / ((omega μ L / f : ℕ) : ℝ) * Real.logb 2 ((2 : ℝ) ^ (μ * s)))
        / (2 : ℝ) ^ (μ * s) := by
  rw [cost_per_key]
  exact perkey_general μ L s f hs (code_width μ s f c hc) hK

/-- The window coding is one such coding: its floor is the larger one (`s ≤ 2^s - 1`). -/
theorem coding_floor_le_window_floor (μ s : ℕ) :
    μ * s ^ 2 ≤ μ * s * (2 ^ s - 1) := by
  have h : s ≤ 2 ^ s - 1 := by
    have := Nat.lt_two_pow_self (n := s)
    omega
  calc μ * s ^ 2 = μ * s * s := by ring
    _ ≤ μ * s * (2 ^ s - 1) := Nat.mul_le_mul_left _ h

/-! ## The test regime `W = λ^(3/2)` -/

/-- In the test regime `μ (2^L - 1) = (μ L)^(3/2)` the floor `μ/(2^L-1)` equals
`(2^L-1)/L^3 = sqrt(μ L)/L^2`, and `2^L - 1 = sqrt(μ L) L`. -/
theorem test_regime (μ : ℝ) (hμ : 0 < μ) (L : ℕ) (hL : 1 ≤ L)
    (hW : μ * ((2 : ℝ) ^ L - 1) = (μ * L) ^ (3 / 2 : ℝ)) :
    ((2 : ℝ) ^ L - 1) ^ 2 = μ * (L : ℝ) ^ 3 ∧
    μ / ((2 : ℝ) ^ L - 1) = ((2 : ℝ) ^ L - 1) / (L : ℝ) ^ 3 ∧
    μ / ((2 : ℝ) ^ L - 1) = Real.sqrt (μ * L) / (L : ℝ) ^ 2 ∧
    (2 : ℝ) ^ L - 1 = Real.sqrt (μ * L) * L := by
  have hA : (0 : ℝ) < (2 : ℝ) ^ L - 1 := real_two_pow_sub_one_pos hL
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hpos : (0 : ℝ) < μ * L := by positivity
  set A : ℝ := (2 : ℝ) ^ L - 1 with hAdef
  have hsq : (μ * A) ^ 2 = (μ * L) ^ 3 := by
    rw [hW, ← Real.rpow_natCast ((μ * L) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hpos.le,
      show (3 / 2 : ℝ) * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h1 : A ^ 2 = μ * (L : ℝ) ^ 3 := by
    have h0 : μ ^ 2 * (A ^ 2 - μ * (L : ℝ) ^ 3) = 0 := by linear_combination hsq
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd h (by positivity)
    · linarith
  have hsqrt : Real.sqrt (μ * L) = A / L := by
    have : μ * L = (A / L) ^ 2 := by
      field_simp
      linarith
    rw [this, Real.sqrt_sq (by positivity)]
  refine ⟨h1, ?_, ?_, ?_⟩
  · rw [div_eq_div_iff hA.ne' (by positivity)]
    linarith
  · rw [hsqrt, div_eq_div_iff hA.ne' (by positivity)]
    field_simp
    linarith
  · rw [hsqrt]
    field_simp

/-- The test regime is realised, for every `L ≥ 1`, by `μ = (2^L-1)^2/L^3`. -/
theorem test_regime_exists (L : ℕ) (hL : 1 ≤ L) :
    0 < ((2 : ℝ) ^ L - 1) ^ 2 / (L : ℝ) ^ 3 ∧
    ((2 : ℝ) ^ L - 1) ^ 2 / (L : ℝ) ^ 3 * ((2 : ℝ) ^ L - 1)
      = (((2 : ℝ) ^ L - 1) ^ 2 / (L : ℝ) ^ 3 * L) ^ (3 / 2 : ℝ) := by
  have hA : (0 : ℝ) < (2 : ℝ) ^ L - 1 := real_two_pow_sub_one_pos hL
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  set A : ℝ := (2 : ℝ) ^ L - 1 with hAdef
  refine ⟨by positivity, ?_⟩
  have e : A ^ 2 / (L : ℝ) ^ 3 * L = (A / L) ^ 2 := by
    field_simp
  have hq : (0 : ℝ) ≤ A / L := by positivity
  rw [e, ← Real.rpow_natCast (A / L) 2, ← Real.rpow_mul hq,
    show ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  field_simp

/-! ## Thresholds `L ≥ 10` and `L ≥ 13` -/

theorem cube_add_two_le_two_pow {L : ℕ} (hL : 10 ≤ L) : L ^ 3 + 2 ≤ 2 ^ L := by
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    calc (10 + k + 1) ^ 3 + 2
        ≤ (10 + k + 1) ^ 3 + 2 + (k ^ 3 + 27 * k ^ 2 + 237 * k + 671) := Nat.le_add_right _ _
      _ = 2 * ((10 + k) ^ 3 + 2) := by ring
      _ ≤ 2 * 2 ^ (10 + k) := Nat.mul_le_mul_left _ ih
      _ = 2 ^ (10 + k + 1) := by ring

/-- Integer form: `L^3 < 2^L - 1` iff `L ≥ 10`. -/
theorem cube_lt_iff (L : ℕ) : L ^ 3 + 1 < 2 ^ L ↔ 10 ≤ L := by
  constructor
  · intro h
    by_contra hc
    have hc' : L ≤ 9 := by omega
    interval_cases L <;> norm_num at h
  · intro h
    have := cube_add_two_le_two_pow h
    omega

/-- `(2^L - 1)/L^3 > 1` exactly for `L ≥ 10`. -/
theorem floor_gt_one_iff (L : ℕ) (hL : 1 ≤ L) :
    1 < ((2 : ℝ) ^ L - 1) / (L : ℝ) ^ 3 ↔ 10 ≤ L := by
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  rw [lt_div_iff₀ (by positivity), ← cube_lt_iff]
  constructor
  · intro h
    have : ((L ^ 3 + 1 : ℕ) : ℝ) < ((2 ^ L : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  · intro h
    have : ((L ^ 3 + 1 : ℕ) : ℝ) < ((2 ^ L : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at this
    linarith

theorem fourth_lt_two_pow {L : ℕ} (hL : 17 ≤ L) : L ^ 4 + 1 ≤ 2 ^ L := by
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    calc (17 + k + 1) ^ 4 + 1
        ≤ (17 + k + 1) ^ 4 + 1 + (k ^ 4 + 64 * k ^ 3 + 1524 * k ^ 2 + 15976 * k + 62067) :=
          Nat.le_add_right _ _
      _ = 2 * ((17 + k) ^ 4 + 1) := by ring
      _ ≤ 2 * 2 ^ (17 + k) := Nat.mul_le_mul_left _ ih
      _ = 2 ^ (17 + k + 1) := by ring

theorem powpow_lt_of_ge {L : ℕ} (hL : 17 ≤ L) : L ^ (L ^ 3) < 2 ^ (2 ^ L - 1) := by
  have h1 : L < 2 ^ L := Nat.lt_two_pow_self
  have h2 : L ^ 4 ≤ 2 ^ L - 1 := by
    have := fourth_lt_two_pow hL
    omega
  have h3 : L ^ 3 ≠ 0 := by
    have : 0 < L := by omega
    positivity
  calc L ^ (L ^ 3) < (2 ^ L) ^ (L ^ 3) := Nat.pow_lt_pow_left h1 h3
    _ = 2 ^ (L ^ 4) := by rw [← pow_mul]; congr 1; ring
    _ ≤ 2 ^ (2 ^ L - 1) := Nat.pow_le_pow_right (by norm_num) h2

/-- Integer form: for `L ≥ 2`, `L^(L^3) < 2^(2^L - 1)` iff `L ≥ 13`. -/
theorem powpow_lt_iff (L : ℕ) (hL : 2 ≤ L) : L ^ (L ^ 3) < 2 ^ (2 ^ L - 1) ↔ 13 ≤ L := by
  constructor
  · intro h
    by_contra hc
    have hc' : L ≤ 12 := by omega
    interval_cases L <;> exact absurd h (by decide +kernel)
  · intro h
    rcases Nat.lt_or_ge L 17 with h17 | h17
    · interval_cases L <;> decide +kernel
    · exact powpow_lt_of_ge h17

/-- `log2 L < (2^L-1)/L^3` in integer form. -/
theorem logb_lt_floor_iff (L : ℕ) (hL : 1 ≤ L) :
    Real.logb 2 L < ((2 : ℝ) ^ L - 1) / (L : ℝ) ^ 3 ↔ L ^ (L ^ 3) < 2 ^ (2 ^ L - 1) := by
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  rw [lt_div_iff₀ (by positivity)]
  have e1 : Real.logb 2 L * (L : ℝ) ^ 3 = Real.logb 2 (((L ^ (L ^ 3) : ℕ)) : ℝ) := by
    push_cast
    rw [Real.logb_pow]
    push_cast
    ring
  have hpos : (0 : ℝ) < ((L ^ (L ^ 3) : ℕ) : ℝ) := by
    push_cast
    positivity
  rw [e1, ← cast_two_pow_sub_one, Real.logb_lt_iff_lt_rpow (by norm_num) hpos,
    Real.rpow_natCast]
  constructor
  · intro h
    exact_mod_cast h
  · intro h
    exact_mod_cast h

/-- `(2^L - 1)/L^3 > log2 L` exactly for `L ≥ 13`, among `L ≥ 2`. -/
theorem floor_gt_logb_iff (L : ℕ) (hL : 2 ≤ L) :
    Real.logb 2 L < ((2 : ℝ) ^ L - 1) / (L : ℝ) ^ 3 ↔ 13 ≤ L := by
  rw [logb_lt_floor_iff L (by omega), powpow_lt_iff L hL]

/-- At `L = 1` the floor is `1 > 0 = log2 1`: the exception to "exactly for `L ≥ 13`". -/
theorem floor_gt_logb_one :
    Real.logb 2 ((1 : ℕ) : ℝ) < ((2 : ℝ) ^ 1 - 1) / ((1 : ℕ) : ℝ) ^ 3 := by
  norm_num

/-- Test regime, both thresholds together: the floor `μ/(2^L-1)` exceeds 1 iff `L ≥ 10`, and
(for `L ≥ 2`) exceeds `log2 L` iff `L ≥ 13`. -/
theorem test_regime_thresholds (μ : ℝ) (hμ : 0 < μ) (L : ℕ) (hL : 2 ≤ L)
    (hW : μ * ((2 : ℝ) ^ L - 1) = (μ * L) ^ (3 / 2 : ℝ)) :
    (1 < μ / ((2 : ℝ) ^ L - 1) ↔ 10 ≤ L) ∧
    (Real.logb 2 L < μ / ((2 : ℝ) ^ L - 1) ↔ 13 ≤ L) := by
  obtain ⟨-, h, -, -⟩ := test_regime μ hμ L (by omega) hW
  rw [h]
  exact ⟨floor_gt_one_iff L (by omega), floor_gt_logb_iff L hL⟩

/-! ## The quoted packed-sorting expressions -/

/-- Pant-Williams `N u log N / w` with `u = omega μ s`, `w = omega μ L`, `N = 2^(μ s)`: per key
exactly `μ s (2^s-1)/(2^L-1)`, the middle term of Proposition P. -/
theorem pant_williams_form (μ L s : ℕ) (hμ : 0 < μ) (hL : 1 ≤ L) :
    ((2 : ℝ) ^ (μ * s) * (omega μ s : ℝ) * Real.logb 2 ((2 : ℝ) ^ (μ * s)) / (omega μ L : ℝ))
        / (2 : ℝ) ^ (μ * s)
      = μ * s * ((2 : ℝ) ^ s - 1) / ((2 : ℝ) ^ L - 1) := by
  have hA : (0 : ℝ) < (2 : ℝ) ^ L - 1 := real_two_pow_sub_one_pos hL
  have hμr : (0 : ℝ) < μ := by exact_mod_cast hμ
  have h : (2 : ℝ) ^ (μ * s) ≠ 0 := by positivity
  rw [logb_two_pow]
  unfold omega
  simp only [Nat.cast_mul, cast_two_pow_sub_one]
  field_simp

/-- Belazzougui-Brodal-Nielsen `(N/K)(log N + log^2 K)` is at least `(N/K) log N`. -/
theorem bbn_form (N K logN logK : ℝ) (hN : 0 ≤ N) (hK : 0 < K) :
    N / K * logN ≤ N / K * (logN + logK ^ 2) := by
  have : 0 ≤ N / K := by positivity
  have h2 : 0 ≤ logK ^ 2 := sq_nonneg _
  nlinarith

/-- For a group of `m'` keys inside a scale-`s` unit, `log2(m')/K > 1` iff `log2 m' > K`. -/
theorem subgroup_gt_one_iff (K : ℕ) (hK : 1 ≤ K) (m' : ℝ) :
    1 < Real.logb 2 m' / K ↔ (K : ℝ) < Real.logb 2 m' := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  rw [lt_div_iff₀ hKr, one_mul]

/-! ## Side statements -/

/-- With `W = λ^(3/2)` and `log m_j = λ/2^j`: `(log m_j)^2 ℓ ≤ W` iff `sqrt(λ) ℓ ≤ 4^j`. -/
theorem linear_sort_cond_iff (lam ℓ : ℝ) (hlam : 0 < lam) (j : ℕ) :
    (lam / (2 : ℝ) ^ j) ^ 2 * ℓ ≤ lam ^ (3 / 2 : ℝ) ↔ Real.sqrt lam * ℓ ≤ (4 : ℝ) ^ j := by
  have hr : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have hl : lam = Real.sqrt lam ^ 2 := (Real.sq_sqrt hlam.le).symm
  have h32 : lam ^ (3 / 2 : ℝ) = lam * Real.sqrt lam := by
    rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hlam,
      Real.rpow_one]
  have h4 : ((2 : ℝ) ^ j) ^ 2 = (4 : ℝ) ^ j := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ j := by positivity
  rw [h32, div_pow, h4, div_mul_eq_mul_div, div_le_iff₀ h4pos]
  set r := Real.sqrt lam with hrdef
  rw [hl]
  have hr3 : 0 < r ^ 3 := by positivity
  have e1 : (r ^ 2) ^ 2 * ℓ = r ^ 3 * (r * ℓ) := by ring
  have e2 : r ^ 2 * r * (4 : ℝ) ^ j = r ^ 3 * (4 : ℝ) ^ j := by ring
  rw [e1, e2]
  constructor
  · intro h
    exact le_of_mul_le_mul_left h hr3
  · intro h
    exact mul_le_mul_of_nonneg_left h hr3.le

theorem sq_le_two_pow (k : ℕ) : (k + 8) ^ 2 ≤ 2 ^ (k + 6) := by
  induction k with
  | zero => norm_num
  | succ n ih =>
    calc (n + 1 + 8) ^ 2 ≤ (n + 1 + 8) ^ 2 + (n ^ 2 + 14 * n + 47) := Nat.le_add_right _ _
      _ = 2 * (n + 8) ^ 2 := by ring
      _ ≤ 2 * 2 ^ (n + 6) := Nat.mul_le_mul_left _ ih
      _ = 2 ^ (n + 1 + 6) := by ring

/-- In the test regime (`sqrt λ = (2^L-1)/L`) with `L ≥ 8`, the linear-sort condition
`4^j ≥ sqrt(λ) log2(λ/2^j)` forces `j ≥ L/2`, and then `2^j > L` (scale `L/2^j < 1`). -/
theorem linear_sort_needs_half (L j : ℕ) (hL : 8 ≤ L) (lam : ℝ) (hlam : 0 < lam)
    (hsqrt : Real.sqrt lam = ((2 : ℝ) ^ L - 1) / L)
    (hcond : Real.sqrt lam * Real.logb 2 (lam / (2 : ℝ) ^ j) ≤ (4 : ℝ) ^ j) :
    L ≤ 2 * j ∧ L < 2 ^ j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hL
  have hk2 := sq_le_two_pow k
  have key : 8 + k ≤ 2 * j := by
    by_contra hc
    have hj : 2 * j ≤ k + 7 := by omega
    -- real facts
    have hLr : (0 : ℝ) < ((8 + k : ℕ) : ℝ) := by positivity
    set A : ℝ := (2 : ℝ) ^ (8 + k) - 1 with hAdef
    have hA2 : A + 1 = 2 * (2 : ℝ) ^ (k + 7) := by
      rw [hAdef]; ring
    have hP7 : (0 : ℝ) < (2 : ℝ) ^ (k + 7) := by positivity
    have hP7' : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 7) := one_le_pow₀ (by norm_num)
    have hA7 : (2 : ℝ) ^ (k + 7) ≤ A := by linarith
    have hApos : 0 < A := by linarith
    have h4j : (4 : ℝ) ^ j ≤ (2 : ℝ) ^ (k + 7) := by
      have : (4 : ℝ) ^ j = (2 : ℝ) ^ (2 * j) := by
        rw [pow_mul]; norm_num
      rw [this]
      exact pow_le_pow_right₀ (by norm_num) hj
    have h4jpos : (0 : ℝ) < (4 : ℝ) ^ j := by positivity
    have hLsq : (((8 + k : ℕ) : ℝ)) ^ 2 ≤ (2 : ℝ) ^ (k + 6) := by
      have : (((k + 8) ^ 2 : ℕ) : ℝ) ≤ ((2 ^ (k + 6) : ℕ) : ℝ) := by exact_mod_cast hk2
      push_cast at this ⊢
      rw [add_comm]
      exact this
    set Lr : ℝ := ((8 + k : ℕ) : ℝ) with hLrdef
    have hLA : Lr < A := by
      have h1 : Lr ≤ Lr ^ 2 := by
        have : (1 : ℝ) ≤ Lr := by
          rw [hLrdef]
          have : 1 ≤ 8 + k := by omega
          exact_mod_cast this
        nlinarith
      have h2 : (2 : ℝ) ^ (k + 6) < (2 : ℝ) ^ (k + 7) := by
        rw [pow_succ (2 : ℝ) (k + 6)]
        have : (0 : ℝ) < (2 : ℝ) ^ (k + 6) := by positivity
        linarith
      linarith
    -- lam
    have hlam2 : lam = (A / Lr) ^ 2 := by
      rw [← hsqrt, Real.sq_sqrt hlam.le]
    -- lower bound on the logarithm
    have hpow : (2 : ℝ) ^ (8 + k + 1) ≤ (lam / (2 : ℝ) ^ j) ^ 2 := by
      have e : (lam / (2 : ℝ) ^ j) ^ 2 = A ^ 4 / (Lr ^ 4 * (4 : ℝ) ^ j) := by
        have h4 : ((2 : ℝ) ^ j) ^ 2 = (4 : ℝ) ^ j := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        rw [div_pow, h4, hlam2]
        field_simp
      rw [e, le_div_iff₀ (by positivity)]
      have hL4 : Lr ^ 4 ≤ (2 : ℝ) ^ (k + 6) * (2 : ℝ) ^ (k + 6) := by
        have : Lr ^ 4 = Lr ^ 2 * Lr ^ 2 := by ring
        rw [this]
        exact mul_le_mul hLsq hLsq (by positivity) (by positivity)
      have hA4 : ((2 : ℝ) ^ (k + 7)) ^ 4 ≤ A ^ 4 := pow_le_pow_left₀ hP7.le hA7 4
      calc (2 : ℝ) ^ (8 + k + 1) * (Lr ^ 4 * (4 : ℝ) ^ j)
          ≤ (2 : ℝ) ^ (8 + k + 1) * ((2 : ℝ) ^ (k + 6) * (2 : ℝ) ^ (k + 6) * (2 : ℝ) ^ (k + 7)) := by
            gcongr
        _ = ((2 : ℝ) ^ (k + 7)) ^ 4 := by ring
        _ ≤ A ^ 4 := hA4
    have hquot : (0 : ℝ) < lam / (2 : ℝ) ^ j := by positivity
    have hlog : ((8 + k + 1 : ℕ) : ℝ) ≤ 2 * Real.logb 2 (lam / (2 : ℝ) ^ j) := by
      have h := (Real.le_logb_iff_rpow_le (b := 2) (x := ((8 + k + 1 : ℕ) : ℝ))
        (y := (lam / (2 : ℝ) ^ j) ^ 2) (by norm_num) (by positivity)).mpr
        (by rw [Real.rpow_natCast]; exact hpow)
      rw [Real.logb_pow] at h
      exact_mod_cast h
    have hlog' : (Lr + 1) / 2 ≤ Real.logb 2 (lam / (2 : ℝ) ^ j) := by
      have : ((8 + k + 1 : ℕ) : ℝ) = Lr + 1 := by rw [hLrdef]; push_cast; ring
      rw [this] at hlog
      linarith
    -- contradiction
    have hbig : (2 : ℝ) ^ (k + 7) < A / Lr * ((Lr + 1) / 2) := by
      have : (A + 1) / 2 < A / Lr * ((Lr + 1) / 2) := by
        rw [div_mul_div_comm, div_lt_div_iff₀ (by norm_num) (by positivity)]
        nlinarith
      linarith
    have hsqpos : 0 < A / Lr := by positivity
    have : A / Lr * ((Lr + 1) / 2) ≤ (4 : ℝ) ^ j := by
      calc A / Lr * ((Lr + 1) / 2) ≤ A / Lr * Real.logb 2 (lam / (2 : ℝ) ^ j) :=
            mul_le_mul_of_nonneg_left hlog' hsqpos.le
        _ ≤ (4 : ℝ) ^ j := by rw [← hsqrt]; exact hcond
    linarith
  refine ⟨key, ?_⟩
  have h1 : (8 + k) ^ 2 < (2 ^ j) ^ 2 := by
    calc (8 + k) ^ 2 = (k + 8) ^ 2 := by ring
      _ ≤ 2 ^ (k + 6) := hk2
      _ < 2 ^ (8 + k) := Nat.pow_lt_pow_right (by norm_num) (by omega)
      _ ≤ 2 ^ (2 * j) := Nat.pow_le_pow_right (by norm_num) key
      _ = (2 ^ j) ^ 2 := by rw [← pow_mul, mul_comm]
  exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) h1

/-- `x - 2 log2 x` is minimised over `x > 0` at `x₀ = 2/ln 2`. -/
theorem sub_two_logb_min (x : ℝ) (hx : 0 < x) :
    2 / Real.log 2 - 2 * Real.logb 2 (2 / Real.log 2) ≤ x - 2 * Real.logb 2 x := by
  have hc : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hx0pos : 0 < 2 / Real.log 2 := by positivity
  have h := Real.log_le_sub_one_of_pos (div_pos hx hx0pos)
  rw [Real.log_div hx.ne' hx0pos.ne'] at h
  have h2 : 2 / Real.log 2 * (Real.log x - Real.log (2 / Real.log 2)) ≤ x - 2 / Real.log 2 := by
    have h3 := mul_le_mul_of_nonneg_left h hx0pos.le
    have e : 2 / Real.log 2 * (x / (2 / Real.log 2) - 1) = x - 2 / Real.log 2 := by
      field_simp
    linarith
  have e2 : ∀ y : ℝ, 2 * (y / Real.log 2) = 2 / Real.log 2 * y := by
    intro y; ring
  simp only [Real.logb, e2]
  linarith

/-- Kirkpatrick-Reisch on windows after `j` BB1 rounds, with unit constants and `x = L/2^j`
(so `j = log2(L/x)`): the total `log2(L/x) + (x - log2 x)` is at least
`log2 L + (x₀ - 2 log2 x₀)`, `x₀ = 2/ln 2`, with equality at `x = x₀`. -/
theorem kirkpatrick_reisch_min (L x : ℝ) (hL : 0 < L) (hx : 0 < x) :
    Real.logb 2 L + (2 / Real.log 2 - 2 * Real.logb 2 (2 / Real.log 2))
      ≤ Real.logb 2 (L / x) + (x - Real.logb 2 x) ∧
    Real.logb 2 (L / (2 / Real.log 2))
        + (2 / Real.log 2 - Real.logb 2 (2 / Real.log 2))
      = Real.logb 2 L + (2 / Real.log 2 - 2 * Real.logb 2 (2 / Real.log 2)) := by
  have hc : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hx0pos : 0 < 2 / Real.log 2 := by positivity
  constructor
  · rw [Real.logb_div hL.ne' hx.ne']
    have := sub_two_logb_min x hx
    linarith
  · rw [Real.logb_div hL.ne' hx0pos.ne']
    ring

end V65.L4P

#print axioms V65.L4P.proposition_P
#print axioms V65.L4P.proposition_P_coding
#print axioms V65.L4P.K_eq_word_div_window
#print axioms V65.L4P.K_pos
#print axioms V65.L4P.K_self
#print axioms V65.L4P.test_regime
#print axioms V65.L4P.test_regime_exists
#print axioms V65.L4P.floor_gt_one_iff
#print axioms V65.L4P.floor_gt_logb_iff
#print axioms V65.L4P.floor_gt_logb_one
#print axioms V65.L4P.test_regime_thresholds
#print axioms V65.L4P.pant_williams_form
#print axioms V65.L4P.bbn_form
#print axioms V65.L4P.subgroup_gt_one_iff
#print axioms V65.L4P.linear_sort_cond_iff
#print axioms V65.L4P.linear_sort_needs_half
#print axioms V65.L4P.kirkpatrick_reisch_min
