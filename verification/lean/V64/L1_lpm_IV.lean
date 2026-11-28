import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Card

/-!
# Lemma IV (interval lemma), explorer `lpm`

Let `F : ℤ → ℕ` be non-increasing, `M > K`, and `Δ_1, ..., Δ_r`. Then
`|{a : F a ≥ M ∧ ∃ i, F (a + Δ i) ≤ K}| ≤ max_i Δ_i`.

The hypothesis `Δ_i ≥ 0` turns out to be unnecessary: a witness with `Δ_i ≤ 0` is impossible
(it would give `M ≤ F a ≤ F (a + Δ_i) ≤ K`). We prove the statement for an arbitrary index
type `ι`, integer shifts `Δ : ι → ℤ`, and any natural bound `D ≥ Δ i`; the `max` form over
`Fin r` with natural shifts is a corollary.
-/

namespace V64.LpmIV

/-- The set `{a : F a ≥ M ∧ ∃ i, F (a + Δ i) ≤ K}`. -/
def badSet {ι : Type*} (F : ℤ → ℕ) (M K : ℕ) (Δ : ι → ℤ) : Set ℤ :=
  {a | M ≤ F a ∧ ∃ i, F (a + Δ i) ≤ K}

/-- Key step: if `a` is in the set and `a ≤ a'` with `F a' ≥ M`, then `a' < a + D`. -/
theorem key {ι : Type*} {F : ℤ → ℕ} (hF : Antitone F) {M K : ℕ} (hMK : K < M)
    {Δ : ι → ℤ} {D : ℤ} (hD : ∀ i, Δ i ≤ D) {a a' : ℤ}
    (ha : a ∈ badSet F M K Δ) (ha' : M ≤ F a') (_hle : a ≤ a') : a' < a + D := by
  obtain ⟨_, i, hi⟩ := ha
  have h1 : a' < a + Δ i := by
    by_contra h
    have := hF (not_lt.mp h)
    omega
  have := hD i
  omega

/-- Interval property: any two elements of the set differ by less than `D`. -/
theorem interval_property {ι : Type*} {F : ℤ → ℕ} (hF : Antitone F) {M K : ℕ} (hMK : K < M)
    {Δ : ι → ℤ} {D : ℤ} (hD : ∀ i, Δ i ≤ D) {a a' : ℤ}
    (ha : a ∈ badSet F M K Δ) (ha' : a' ∈ badSet F M K Δ) (hle : a ≤ a') :
    a' ∈ Set.Ico a (a + D) :=
  ⟨hle, key hF hMK hD ha ha'.1 hle⟩

/-- Every finite subset of the set has at most `D` elements. -/
theorem finset_card_le {ι : Type*} {F : ℤ → ℕ} (hF : Antitone F) {M K : ℕ} (hMK : K < M)
    {Δ : ι → ℤ} (D : ℕ) (hD : ∀ i, Δ i ≤ D) (T : Finset ℤ)
    (hT : (↑T : Set ℤ) ⊆ badSet F M K Δ) : T.card ≤ D := by
  rcases T.eq_empty_or_nonempty with rfl | hne
  · simp
  have hm : T.min' hne ∈ badSet F M K Δ := hT (T.min'_mem hne)
  have hsub : T ⊆ Finset.Ico (T.min' hne) (T.min' hne + D) := by
    intro x hx
    rw [Finset.mem_Ico]
    exact ⟨T.min'_le x hx, key hF hMK hD hm (hT hx).1 (T.min'_le x hx)⟩
  calc T.card ≤ (Finset.Ico (T.min' hne) (T.min' hne + D)).card := Finset.card_le_card hsub
    _ = D := by simp

/-- The set is finite. -/
theorem badSet_finite {ι : Type*} {F : ℤ → ℕ} (hF : Antitone F) {M K : ℕ} (hMK : K < M)
    {Δ : ι → ℤ} (D : ℕ) (hD : ∀ i, Δ i ≤ D) : (badSet F M K Δ).Finite := by
  rcases (badSet F M K Δ).eq_empty_or_nonempty with h | ⟨a, ha⟩
  · rw [h]; exact Set.finite_empty
  apply (Set.finite_Icc (a - D) (a + D)).subset
  intro x hx
  rcases le_total a x with h | h
  · have := key hF hMK hD ha hx.1 h
    constructor <;> omega
  · have := key hF hMK hD hx ha.1 h
    constructor <;> omega

/-- **Lemma IV**, general form: the set has at most `D` elements whenever `Δ i ≤ D` for all `i`. -/
theorem interval_lemma {ι : Type*} {F : ℤ → ℕ} (hF : Antitone F) {M K : ℕ} (hMK : K < M)
    {Δ : ι → ℤ} (D : ℕ) (hD : ∀ i, Δ i ≤ D) :
    (badSet F M K Δ).Finite ∧ (badSet F M K Δ).ncard ≤ D := by
  refine ⟨badSet_finite hF hMK D hD, ?_⟩
  obtain ⟨T, hT⟩ := (badSet_finite hF hMK D hD).exists_finset_coe
  rw [← hT, Set.ncard_coe_finset]
  exact finset_card_le hF hMK D hD T hT.le

/-- **Lemma IV**, as stated: `Δ_1, ..., Δ_r ≥ 0` (naturals), bound `max_i Δ_i`
(`Finset.univ.sup Δ`, which is `0` when `r = 0`). -/
theorem interval_lemma_max {r : ℕ} {F : ℤ → ℕ} (hF : Antitone F) {M K : ℕ} (hMK : K < M)
    (Δ : Fin r → ℕ) :
    {a : ℤ | M ≤ F a ∧ ∃ i, F (a + (Δ i : ℤ)) ≤ K}.Finite ∧
    {a : ℤ | M ≤ F a ∧ ∃ i, F (a + (Δ i : ℤ)) ≤ K}.ncard ≤ Finset.univ.sup Δ :=
  interval_lemma (Δ := fun i => (Δ i : ℤ)) hF hMK (Finset.univ.sup Δ)
    (fun i => by exact_mod_cast Finset.le_sup (f := Δ) (Finset.mem_univ i))

end V64.LpmIV

#print axioms V64.LpmIV.interval_property
#print axioms V64.LpmIV.interval_lemma
#print axioms V64.LpmIV.interval_lemma_max
