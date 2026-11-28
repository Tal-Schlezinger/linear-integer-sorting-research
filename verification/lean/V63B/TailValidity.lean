/-
v63 `gap_witness_crosstest.md`, section 2: Proposition V (RS-type key sets, RSUH-T included,
are valid) and Lemma T0 (structure of the tail of an RSUH-T key).

WHAT IS MODELLED (the shift layout, abstractly but position-exactly)
* `om mu s = mu (2^s - 1)` is omega(s), the width of a scale-s unit; `W = om mu L`.
  Bit positions are natural numbers, position 0 is the least significant bit.
* A scale-`s` unit (`s ≥ 1`) whose lowest position is `b` occupies `[b, b + om s)`:
    band       `[b + 2 om(s-1), b + om s)`              (mu positions; holds the band value `g_s`,
                                                            bit `i` of `g_s` at position `lo + i`)
    ABOVE part `[b + 2 om(s-1) - o_s, b + 2 om(s-1))`    (`o_s` positions)
    sub-unit   `[b + om(s-1) - o_s, b + 2 om(s-1) - o_s)` (the scale-(s-1) unit under leaf `g_s`)
    BELOW part `[b, b + om(s-1) - o_s)`                  (`om(s-1) - o_s` positions)
  with `0 ≤ o_s ≤ om(s-1)` (so `o_1 = 0`). The key's top unit is the scale-`L` unit at `b = 0`.
* A key (`Key`) is the data `g s` (path), `o s` (offsets), `ab s p` (bit at position `p` if `p`
  lies in the ABOVE part of scale `s`) and `bl s p` (same for the BELOW part). The bit function
  `keyBit` is defined by the recursive descent through the nested units (`unitBit`), and the key
  value is `value = ∑_{p < W} keyBit p * 2^p`.
* A key set (`Inst`) gives, for each path, the offset `off s g` and ABOVE fill `fill s g` of the pair
  (U_s, g_s) -- these may depend only on `g_L, ..., g_s`, i.e. on the pair (U_s, g_s) -- and an
  ARBITRARY per-key BELOW content `tail g` (RSUH-T: private tail bits; RSUH and the other families
  of the note are the special cases where the BELOW content is also a function of the pair).

WHAT IS PROVED
* Positions/tiling: `base_top`, `base_pred` (the scale-(s-1) unit sits at `base s + om(s-1) - o_s`),
  `window_nested`, `cover` (every position `< W` lies in a band, ABOVE or BELOW part of some scale
  and the key bit there is the band bit / ABOVE fill / BELOW content), `parts_disjoint`
  (these 3L intervals are pairwise disjoint), `parts_total_length` (their lengths sum to `W`).
* Lemma T0: `T0_formula` (lo(band_1) = T(x) = ∑_{s=2}^{L} (om(s-1) - o_s)) and `T0_tail`
  (every position below band_1 lies in the BELOW part of a scale `s ∈ [2, L]`, those parts are
  consecutive `[base s, base (s-1))`, and the key bit there is the BELOW content `bl s p`).
* Proposition V: `first_diff` (if the paths agree above scale `s` -- together with the offsets
  and ABOVE fills, which in a key set follows -- then the keys agree on every position at or above
  the top of band(U_s), carry `g_s(x)`, `g_s(y)` on the same band positions, and compare as
  `g_s(x)` vs `g_s(y)`), and `propV` (in any key set `Inst`: distinct valid paths give distinct
  keys, and `value x < value y ↔ path(x) <_lex path(y)` with g_L most significant).

NOT FORMALIZED: randomness (i.i.d. offsets/fills/tails), Lemma TI and anything probabilistic.
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

open Finset

namespace V63B.TailValidity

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

/-! ### Parts of a unit -/

inductive Part
  | band
  | above
  | below
  deriving DecidableEq

/-- Lowest position of part `κ` of the scale-`s` unit with lowest position `B`. -/
def pLo (mu : ℕ) (x : Key) (B : ℕ) : Part → ℕ → ℕ
  | .band, s => B + 2 * om mu (s - 1)
  | .above, s => B + 2 * om mu (s - 1) - x.o s
  | .below, _ => B

/-- One past the highest position of part `κ`. -/
def pHi (mu : ℕ) (x : Key) (B : ℕ) : Part → ℕ → ℕ
  | .band, s => B + om mu s
  | .above, s => B + 2 * om mu (s - 1)
  | .below, s => B + om mu (s - 1) - x.o s

/-- What the key carries on part `κ` (band bit of `g_s`, ABOVE fill, BELOW content). -/
def pBit (mu : ℕ) (x : Key) (B : ℕ) : Part → ℕ → ℕ → Bool
  | .band, s, p => (x.g s).testBit (p - (B + 2 * om mu (s - 1)))
  | .above, s, p => x.ab s p
  | .below, s, p => x.bl s p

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

/-! ### Tiling of `[0, W)` -/

theorem cover_gen (hv : OffValid mu L x) :
    ∀ k, k ≤ L → ∀ b p, b ≤ p → p < b + om mu k →
      ∃ κ j, 1 ≤ j ∧ j ≤ k ∧ pLo mu x (b + D mu x j k) κ j ≤ p ∧
        p < pHi mu x (b + D mu x j k) κ j ∧
        unitBit mu x k b p = pBit mu x (b + D mu x j k) κ j p := by
  intro k
  induction k with
  | zero => intro _ b p h1 h2; rw [om_zero] at h2; omega
  | succ k ih =>
    intro hkL b p h1 h2
    have ho := off_le hv hkL
    have h3 := om_succ mu k
    rw [unitBit]
    split_ifs with c1 c2 c3 c4
    · refine ⟨.band, k + 1, by omega, le_rfl, ?_⟩
      simp only [D_self, pLo, pHi, pBit, Nat.add_sub_cancel, add_zero]
      exact ⟨c1.1, c1.2, by trivial⟩
    · refine ⟨.above, k + 1, by omega, le_rfl, ?_⟩
      simp only [D_self, pLo, pHi, pBit, Nat.add_sub_cancel, add_zero]
      exact ⟨c2.1, c2.2, by trivial⟩
    · obtain ⟨κ, j, hj1, hjk, h4, h5, h6⟩ :=
        ih (by omega) (b + om mu k - x.o (k + 1)) p c3.1 (by omega)
      have e : b + D mu x j (k + 1) = b + om mu k - x.o (k + 1) + D mu x j k := by
        rw [D_succ hjk]; omega
      exact ⟨κ, j, hj1, by omega, by rw [e]; exact h4, by rw [e]; exact h5, by rw [e]; exact h6⟩
    · refine ⟨.below, k + 1, by omega, le_rfl, ?_⟩
      simp only [D_self, pLo, pHi, pBit, Nat.add_sub_cancel, add_zero]
      exact ⟨c4.1, c4.2, by trivial⟩
    · exfalso; omega

/-- Every position `p < W` lies in the band, ABOVE part or BELOW part of some scale
`s ∈ [1, L]`, and the key bit there is the band bit / ABOVE fill / BELOW content. -/
theorem cover (hv : OffValid mu L x) {p : ℕ} (hp : p < om mu L) :
    ∃ κ s, 1 ≤ s ∧ s ≤ L ∧ pLo mu x (base mu L x s) κ s ≤ p ∧
      p < pHi mu x (base mu L x s) κ s ∧
      keyBit mu L x p = pBit mu x (base mu L x s) κ s p := by
  obtain ⟨κ, j, h1, h2, h3, h4, h5⟩ := cover_gen hv L le_rfl 0 p (Nat.zero_le _) (by omega)
  simp only [zero_add] at h3 h4 h5
  exact ⟨κ, j, h1, h2, h3, h4, h5⟩

theorem part_facts (hv : OffValid mu L x) (κ : Part) {s : ℕ} (h1 : 1 ≤ s) (hL : s ≤ L) :
    base mu L x s ≤ pLo mu x (base mu L x s) κ s ∧
    pHi mu x (base mu L x s) κ s ≤ base mu L x s + om mu s ∧
    (2 ≤ s → pHi mu x (base mu L x s) κ s ≤ base mu L x (s - 1) ∨
      base mu L x (s - 1) + om mu (s - 1) ≤ pLo mu x (base mu L x s) κ s) := by
  have hb : 2 ≤ s → base mu L x (s - 1) = base mu L x s + (om mu (s - 1) - x.o s) :=
    fun h2 => base_pred h2 hL
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  have h3 := om_succ mu t
  have ho := off_le hv hL
  simp only [Nat.add_sub_cancel] at hb ⊢
  cases κ <;> simp only [pLo, pHi, Nat.add_sub_cancel] <;>
    refine ⟨by omega, by omega, fun h2 => ?_⟩ <;> rw [hb h2] <;> omega

/-- The 3L parts are pairwise disjoint. -/
theorem parts_disjoint (hv : OffValid mu L x) {κ₁ κ₂ : Part} {s₁ s₂ p : ℕ}
    (h1 : 1 ≤ s₁) (h1L : s₁ ≤ L) (h2 : 1 ≤ s₂) (h2L : s₂ ≤ L)
    (hp1 : pLo mu x (base mu L x s₁) κ₁ s₁ ≤ p ∧ p < pHi mu x (base mu L x s₁) κ₁ s₁)
    (hp2 : pLo mu x (base mu L x s₂) κ₂ s₂ ≤ p ∧ p < pHi mu x (base mu L x s₂) κ₂ s₂) :
    κ₁ = κ₂ ∧ s₁ = s₂ := by
  have f1 := part_facts hv κ₁ h1 h1L
  have f2 := part_facts hv κ₂ h2 h2L
  rcases lt_trichotomy s₁ s₂ with h | h | h
  · exfalso
    have n := window_nested hv (show s₁ ≤ s₂ - 1 by omega) (by omega)
    rcases f2.2.2 (by omega) with c | c <;> omega
  · subst h
    refine ⟨?_, rfl⟩
    obtain ⟨t, rfl⟩ : ∃ t, s₁ = t + 1 := ⟨s₁ - 1, by omega⟩
    have h3 := om_succ mu t
    have ho := off_le hv h1L
    cases κ₁ <;> cases κ₂ <;> simp only [pLo, pHi, Nat.add_sub_cancel] at hp1 hp2 <;>
      first | rfl | omega
  · exfalso
    have n := window_nested hv (show s₂ ≤ s₁ - 1 by omega) (by omega)
    rcases f1.2.2 (by omega) with c | c <;> omega

/-- The lengths of the 3L parts add up to `W = om L`. -/
theorem parts_total_length (hv : OffValid mu L x) :
    ∑ s ∈ Ioc 0 L, ((pHi mu x (base mu L x s) .band s - pLo mu x (base mu L x s) .band s) +
      (pHi mu x (base mu L x s) .above s - pLo mu x (base mu L x s) .above s) +
      (pHi mu x (base mu L x s) .below s - pLo mu x (base mu L x s) .below s)) = om mu L := by
  have e : ∀ s ∈ Ioc 0 L,
      ((pHi mu x (base mu L x s) .band s - pLo mu x (base mu L x s) .band s) +
      (pHi mu x (base mu L x s) .above s - pLo mu x (base mu L x s) .above s) +
      (pHi mu x (base mu L x s) .below s - pLo mu x (base mu L x s) .below s)) =
      mu + om mu (s - 1) := by
    intro s hs
    rw [Finset.mem_Ioc] at hs
    obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
    have h3 := om_succ mu t
    have ho := off_le hv hs.2
    simp only [pLo, pHi, Nat.add_sub_cancel]
    omega
  rw [Finset.sum_congr rfl e]
  clear e hv
  induction L with
  | zero => simp [om_zero]
  | succ L ih => rw [Finset.sum_Ioc_succ_top (Nat.zero_le _), ih, om_succ]; simp; omega

/-! ### Lemma T0 -/

/-- Lemma T0, formula: lo(band_1(x)) = T(x) = ∑_{s=2}^{L} (om(s-1) - o_s(x)). -/
theorem T0_formula : T mu L x = ∑ s ∈ Ioc 1 L, (om mu (s - 1) - x.o s) ∧
    T mu L x = pLo mu x (base mu L x 1) .band 1 := by
  simp [T, base, D, pLo, om_zero]

theorem tail_gen (hv : OffValid mu L x) :
    ∀ k, 1 ≤ k → k ≤ L → ∀ b p, b ≤ p → p < b + D mu x 1 k →
      ∃ j, 2 ≤ j ∧ j ≤ k ∧ b + D mu x j k ≤ p ∧ p < b + D mu x j k + (om mu (j - 1) - x.o j) ∧
        unitBit mu x k b p = x.bl j p := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => intro _ b p h1 h2; rw [D_self] at h2; omega
  | succ k hk ih =>
    intro hkL b p h1 h2
    have ho := off_le hv hkL
    have hc := contain hv 1 k hk (by omega)
    have h3 := om_succ mu k
    rw [D_succ hk] at h2
    by_cases hp : p < b + (om mu k - x.o (k + 1))
    · refine ⟨k + 1, by omega, le_rfl, ?_, ?_, ?_⟩
      · rw [D_self]; omega
      · simp only [D_self, Nat.add_sub_cancel]; omega
      · rw [unitBit, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    · obtain ⟨j, hj2, hjk, hj3, hj4, hj5⟩ :=
        ih (by omega) (b + om mu k - x.o (k + 1)) p (by omega) (by omega)
      have e : b + D mu x j (k + 1) = b + om mu k - x.o (k + 1) + D mu x j k := by
        rw [D_succ (by omega : j ≤ k)]; omega
      refine ⟨j, hj2, by omega, by rw [e]; exact hj3, by rw [e]; exact hj4, ?_⟩
      rw [unitBit, if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      exact hj5

/-- Lemma T0, structure: each of the `T(x)` positions below band_1(x) lies in the BELOW part
`[base s, base (s-1))` of some scale `s ∈ [2, L]`, and the key bit there is the BELOW content
(the tail bit) `bl s p`. Together with `base_top` and `base_pred` (consecutive BELOW parts from
position 0 up to base 1 = T(x)), this is the tiling of `[0, lo(band_1))` by the BELOW parts;
uniqueness of `s` is `parts_disjoint`. -/
theorem T0_tail (hv : OffValid mu L x) {p : ℕ} (hp : p < T mu L x) :
    ∃ s, 2 ≤ s ∧ s ≤ L ∧ base mu L x s ≤ p ∧ p < base mu L x (s - 1) ∧
      pLo mu x (base mu L x s) .below s ≤ p ∧ p < pHi mu x (base mu L x s) .below s ∧
      keyBit mu L x p = x.bl s p := by
  rcases Nat.eq_zero_or_pos L with hL | hL
  · subst hL; simp [T, base, D, om_zero] at hp
  · simp only [T, om_zero, mul_zero, add_zero, base] at hp
    obtain ⟨s, h2, hsL, h3, h4, h5⟩ := tail_gen hv L hL le_rfl 0 p (Nat.zero_le _) (by omega)
    simp only [zero_add] at h3 h4 h5
    have hb := base_pred (mu := mu) (x := x) h2 hsL
    unfold base at hb
    refine ⟨s, h2, hsL, h3, by unfold base; omega, h3, ?_, h5⟩
    simp only [pHi]
    have ho := hv s (by omega) hsL
    unfold base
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

/-- Comparison of two bit strings that agree above a band and differ on it. -/
theorem bv_cmp (f f' : ℕ → Bool) (lo m R a a' : ℕ) (ha : a < 2 ^ m) (ha' : a' < 2 ^ m)
    (hf : ∀ i < m, f (lo + i) = a.testBit i) (hf' : ∀ i < m, f' (lo + i) = a'.testBit i)
    (hhi : ∀ i < R, f (lo + m + i) = f' (lo + m + i)) (hlt : a < a') :
    bv f (lo + m + R) < bv f' (lo + m + R) := by
  rw [bv_add f (lo + m) R, bv_add f lo m, bv_add f' (lo + m) R, bv_add f' lo m,
    bv_congr hf, bv_congr hf', bv_testBit, bv_testBit, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt ha', bv_congr hhi]
  have h1 := bv_lt f lo
  have h2 : 2 ^ lo * a + 2 ^ lo ≤ 2 ^ lo * a' := by
    have := Nat.mul_le_mul_left (2 ^ lo) (show a + 1 ≤ a' by omega)
    rw [Nat.mul_add, mul_one] at this
    exact this
  omega

/-! ### Proposition V -/

/-- Proposition V, key level. If two keys agree (path, offsets, ABOVE fills) at every scale above
`s`, then they have the same `U_s` position, agree on every position at or above the top of
band(U_s), carry `g_s(x)` resp. `g_s(y)` on the same band positions, and (when `g_s` differ)
compare exactly as `g_s(x)` vs `g_s(y)`. -/
theorem first_diff {y : Key} (hvx : OffValid mu L x) (hvy : OffValid mu L y)
    (hgx : ∀ i, 1 ≤ i → i ≤ L → x.g i < 2 ^ mu) (hgy : ∀ i, 1 ≤ i → i ≤ L → y.g i < 2 ^ mu)
    {s : ℕ} (hs1 : 1 ≤ s) (hsL : s ≤ L)
    (hxy : ∀ i, s < i → i ≤ L → x.g i = y.g i ∧ x.o i = y.o i ∧ x.ab i = y.ab i) :
    base mu L x s = base mu L y s ∧
    (∀ p, base mu L x s + om mu s ≤ p → keyBit mu L x p = keyBit mu L y p) ∧
    (∀ i < mu, keyBit mu L x (base mu L x s + 2 * om mu (s - 1) + i) = (x.g s).testBit i ∧
      keyBit mu L y (base mu L x s + 2 * om mu (s - 1) + i) = (y.g s).testBit i) ∧
    (x.g s < y.g s → value mu L x < value mu L y) ∧
    (y.g s < x.g s → value mu L y < value mu L x) := by
  have hbase : base mu L x s = base mu L y s :=
    D_congr (fun i hi1 hi2 => (hxy i hi1 hi2).2.1)
  have hag : ∀ p, base mu L x s + om mu s ≤ p → keyBit mu L x p = keyBit mu L y p := by
    intro p hp
    exact agree hvx s L hsL le_rfl hxy 0 p (by unfold base at hp; omega)
  have hband : ∀ i < mu, keyBit mu L x (base mu L x s + 2 * om mu (s - 1) + i) =
      (x.g s).testBit i ∧ keyBit mu L y (base mu L x s + 2 * om mu (s - 1) + i) =
      (y.g s).testBit i := by
    intro i hi
    refine ⟨band_bit hvx hs1 hsL hi, ?_⟩
    rw [hbase]; exact band_bit hvy hs1 hsL hi
  refine ⟨hbase, hag, hband, ?_, ?_⟩
  all_goals
    have hW := window_in_W hvx hsL
    obtain ⟨t, ht⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
    have h3 := om_succ mu t
    have eW : om mu L = (base mu L x s + 2 * om mu (s - 1)) + mu +
        (om mu L - (base mu L x s + om mu s)) := by
      subst ht; simp only [Nat.add_sub_cancel]; omega
    have hlo : base mu L x s + 2 * om mu (s - 1) + mu = base mu L x s + om mu s := by
      subst ht; simp only [Nat.add_sub_cancel]; omega
    intro hlt
    unfold value
    rw [eW]
  · exact bv_cmp _ _ _ _ _ _ _ (hgx s hs1 hsL) (hgy s hs1 hsL) (fun i hi => (hband i hi).1)
      (fun i hi => (hband i hi).2) (fun i _ => hag _ (by omega)) hlt
  · exact bv_cmp _ _ _ _ _ _ _ (hgy s hs1 hsL) (hgx s hs1 hsL) (fun i hi => (hband i hi).2)
      (fun i hi => (hband i hi).1) (fun i _ => (hag _ (by omega)).symm) hlt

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

def PathEq (L : ℕ) (g g' : ℕ → ℕ) : Prop := ∀ s, 1 ≤ s → s ≤ L → g s = g' s

/-- Lexicographic order of paths `(g_L, ..., g_1)`, `g_L` most significant. -/
def PathLt (L : ℕ) (g g' : ℕ → ℕ) : Prop :=
  ∃ s, 1 ≤ s ∧ s ≤ L ∧ (∀ j, s < j → j ≤ L → g j = g' j) ∧ g s < g' s

/-- Proposition V: in an RS-type key set (RSUH-T included), distinct paths give distinct keys,
and `x < y` iff `path(x) < path(y)` lexicographically. -/
theorem propV (I : Inst mu L) {g g' : ℕ → ℕ} (hg : PathValid mu L g) (hg' : PathValid mu L g')
    (hne : ¬ PathEq L g g') :
    value mu L (I.key g) ≠ value mu L (I.key g') ∧
    (value mu L (I.key g) < value mu L (I.key g') ↔ PathLt L g g') := by
  unfold PathEq at hne
  push_neg at hne
  obtain ⟨j0, hj1, hjL, hj⟩ := hne
  set s := Nat.findGreatest (fun j => g j ≠ g' j) L with hsdef
  have hPs : g s ≠ g' s := Nat.findGreatest_spec (P := fun j => g j ≠ g' j) hjL hj
  have hsL : s ≤ L := Nat.findGreatest_le L
  have hs1 : 1 ≤ s := le_trans hj1 (Nat.le_findGreatest hjL hj)
  have hmax : ∀ i, s < i → i ≤ L → g i = g' i := by
    intro i hi1 hi2
    have := Nat.findGreatest_is_greatest (P := fun j => g j ≠ g' j) hi1 hi2
    simpa using this
  have hvalid : ∀ g'', OffValid mu L (I.key g'') := fun g'' i h1 h2 => I.off_le i g'' h1 h2
  have hxy : ∀ i, s < i → i ≤ L → (I.key g).g i = (I.key g').g i ∧
      (I.key g).o i = (I.key g').o i ∧ (I.key g).ab i = (I.key g').ab i := by
    intro i hi1 hi2
    have hpre : ∀ j, i ≤ j → j ≤ L → g j = g' j := fun j h1 h2 => hmax j (by omega) h2
    exact ⟨hmax i hi1 hi2, I.off_dep i g g' hpre, I.fill_dep i g g' hpre⟩
  obtain ⟨-, -, -, hlt1, hlt2⟩ :=
    first_diff (hvalid g) (hvalid g') hg hg' hs1 hsL hxy
  have hiff : PathLt L g g' ↔ g s < g' s := by
    constructor
    · rintro ⟨s', h1, h2, h3, h4⟩
      rcases lt_trichotomy s' s with h | h | h
      · exact absurd (h3 s h hsL) hPs
      · subst h; exact h4
      · exact absurd (hmax s' h h2) (ne_of_lt h4)
    · intro h; exact ⟨s, hs1, hsL, hmax, h⟩
  rw [hiff]
  rcases lt_or_gt_of_ne hPs with h | h
  · have := hlt1 h
    exact ⟨ne_of_lt this, ⟨fun _ => h, fun _ => this⟩⟩
  · have := hlt2 h
    exact ⟨ne_of_gt this, ⟨fun h' => absurd h' (lt_asymm this), fun h' => absurd h' (lt_asymm h)⟩⟩

end V63B.TailValidity

#print axioms V63B.TailValidity.propV
#print axioms V63B.TailValidity.first_diff
#print axioms V63B.TailValidity.T0_formula
#print axioms V63B.TailValidity.T0_tail
#print axioms V63B.TailValidity.cover
#print axioms V63B.TailValidity.parts_disjoint
#print axioms V63B.TailValidity.parts_total_length
#print axioms V63B.TailValidity.base_pred
#print axioms V63B.TailValidity.window_nested
