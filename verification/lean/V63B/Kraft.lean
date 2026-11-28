/-
  v63 / lb_adaptive, Sections 3-4: Lemma K (Kraft counting for adaptive probes)
  and the deterministic front argument of Theorems A/B.

  Model for Lemma K (one fixed unit `U`, a finite set of keys).
  * Probes have type `P`; probe `p` has `bits p` output bits and outcome
    `eval p x : ℕ` on key `x`.
  * `touches p : Bool` is "p touches U".  The only facts used about the AP⁺
    probe types are (i) a touching probe has `< 2 ^ bits p` outcomes on `U`, and
    (ii) a non-touching probe is constant on `U` (Section 4 "Touching").
  * An adaptive procedure chooses, in round `r`, a list of probes as any
    function `choose r σ` of the transcript `σ` so far (all outcomes of rounds
    `< r`, newest round first).  There is no bound on the number of probes.
  * `J k x` is the number of output bits of touching probes in rounds `< k`
    on `x`'s run, and `S(x) ∩ U = {y ∈ U : trans k y = trans k x}`.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset

noncomputable section

namespace V63B.Kraft

open Finset

section LemmaK

variable {α P : Type*}
variable (choose : ℕ → List (List ℕ) → List P) (eval : P → α → ℕ)
variable (touches : P → Bool) (bits : P → ℕ)

/-- Transcript after `r` rounds (newest round first). -/
def trans : ℕ → α → List (List ℕ)
  | 0, _ => []
  | r + 1, x => ((choose r (trans r x)).map (fun p => eval p x)) :: trans r x

/-- Output bits of the touching probes in a list of probes. -/
def cost (ps : List P) : ℕ := ((ps.filter touches).map bits).sum

/-- `J` as a function of the transcript. -/
def Jt : ℕ → List (List ℕ) → ℕ
  | 0, _ => 0
  | r + 1, σ => Jt r σ.tail + cost touches bits (choose r σ.tail)

/-- `J_U^(k)(x)`: output bits of probes touching `U` in rounds `< k` on `x`'s run. -/
def J (k : ℕ) (x : α) : ℕ := Jt choose touches bits k (trans choose eval k x)

/-- The touching probes of a list jointly take at most `2 ^ cost` values on `S`,
and the non-touching ones are constant there. -/
theorem card_outcomes [DecidableEq α] (S : Finset α) :
    ∀ ps : List P,
    (∀ p ∈ ps, touches p = true → ∀ x ∈ S, eval p x < 2 ^ bits p) →
    (∀ p ∈ ps, touches p = false → ∀ x ∈ S, ∀ y ∈ S, eval p x = eval p y) →
    (S.image (fun x => ps.map (fun p => eval p x))).card ≤ 2 ^ cost touches bits ps
  | [], _, _ => by
      have hc : cost touches bits ([] : List P) = 0 := rfl
      rw [hc, pow_zero]
      refine card_le_one.mpr ?_
      intro u hu v hv
      obtain ⟨x, -, rfl⟩ := mem_image.1 hu
      obtain ⟨y, -, rfl⟩ := mem_image.1 hv
      rfl
  | p :: ps, h1, h2 => by
      have ih := card_outcomes S ps (fun q hq => h1 q (List.mem_cons_of_mem _ hq))
        (fun q hq => h2 q (List.mem_cons_of_mem _ hq))
      have hA : (S.image (eval p)).card ≤ 2 ^ (if touches p then bits p else 0) := by
        cases ht : touches p
        · simp only [Bool.false_eq_true, ↓reduceIte, pow_zero]
          refine card_le_one.mpr ?_
          intro u hu v hv
          obtain ⟨x, hx, rfl⟩ := mem_image.1 hu
          obtain ⟨y, hy, rfl⟩ := mem_image.1 hv
          exact h2 p List.mem_cons_self ht x hx y hy
        · simp only [↓reduceIte]
          calc (S.image (eval p)).card ≤ (range (2 ^ bits p)).card := by
                apply card_le_card
                intro z hz
                obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
                exact mem_range.2 (h1 p List.mem_cons_self ht x hx)
            _ = 2 ^ bits p := card_range _
      have hcost : cost touches bits (p :: ps)
          = (if touches p then bits p else 0) + cost touches bits ps := by
        cases ht : touches p <;> simp [cost, ht]
      have e1 : S.image (fun x => (p :: ps).map (fun q => eval q x))
          = (S.image (fun x => (eval p x, ps.map (fun q => eval q x)))).image
              (fun z => z.1 :: z.2) := by
        rw [image_image]; rfl
      have hsub : S.image (fun x => (eval p x, ps.map (fun q => eval q x)))
          ⊆ (S.image (eval p)) ×ˢ (S.image (fun x => ps.map (fun q => eval q x))) := by
        intro z hz
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
        exact mem_product.2 ⟨mem_image_of_mem _ hx, mem_image_of_mem _ hx⟩
      rw [e1, hcost, pow_add]
      calc _ ≤ (S.image (fun x => (eval p x, ps.map (fun q => eval q x)))).card := card_image_le
        _ ≤ ((S.image (eval p)) ×ˢ (S.image (fun x => ps.map (fun q => eval q x)))).card :=
            card_le_card hsub
        _ = (S.image (eval p)).card * (S.image (fun x => ps.map (fun q => eval q x))).card :=
            card_product _ _
        _ ≤ _ := Nat.mul_le_mul hA ih

/-- Kraft inequality over the transcript classes meeting `U`. -/
theorem kraft [DecidableEq α] (U : Finset α)
    (hbits : ∀ p, touches p = true → ∀ x ∈ U, eval p x < 2 ^ bits p)
    (hconst : ∀ p, touches p = false → ∀ x ∈ U, ∀ y ∈ U, eval p x = eval p y)
    (k : ℕ) :
    ∑ σ ∈ U.image (trans choose eval k), ((2 : ℝ) ^ Jt choose touches bits k σ)⁻¹ ≤ 1 := by
  induction k with
  | zero =>
    calc ∑ σ ∈ U.image (trans choose eval 0), ((2 : ℝ) ^ Jt choose touches bits 0 σ)⁻¹
        = ∑ σ ∈ U.image (trans choose eval 0), (1 : ℝ) := by simp [Jt]
      _ = ((U.image (trans choose eval 0)).card : ℝ) := by simp
      _ ≤ 1 := by
          have : (U.image (trans choose eval 0)).card ≤ 1 := by
            refine card_le_one.mpr ?_
            intro u hu v hv
            obtain ⟨x, -, rfl⟩ := mem_image.1 hu
            obtain ⟨y, -, rfl⟩ := mem_image.1 hv
            rfl
          exact_mod_cast this
  | succ r ih =>
    have hmaps : ∀ τ ∈ U.image (trans choose eval (r + 1)),
        τ.tail ∈ U.image (trans choose eval r) := by
      intro τ hτ
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hτ
      exact mem_image_of_mem _ hx
    rw [← sum_fiberwise_of_maps_to hmaps]
    refine le_trans (sum_le_sum ?_) ih
    intro σ _
    have hterm : ∀ τ ∈ (U.image (trans choose eval (r + 1))).filter (fun τ => τ.tail = σ),
        ((2 : ℝ) ^ Jt choose touches bits (r + 1) τ)⁻¹
          = ((2 : ℝ) ^ (Jt choose touches bits r σ + cost touches bits (choose r σ)))⁻¹ := by
      intro τ hτ
      have h := (mem_filter.1 hτ).2
      show ((2 : ℝ) ^ (Jt choose touches bits r τ.tail
        + cost touches bits (choose r τ.tail)))⁻¹ = _
      rw [h]
    rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul]
    have hcard : ((U.image (trans choose eval (r + 1))).filter (fun τ => τ.tail = σ)).card
        ≤ 2 ^ cost touches bits (choose r σ) := by
      calc _ ≤ (((U.filter (fun x => trans choose eval r x = σ)).image
                (fun x => (choose r σ).map (fun p => eval p x))).image (fun l => l :: σ)).card := by
            apply card_le_card
            intro τ hτ
            obtain ⟨hτ1, hτ2⟩ := mem_filter.1 hτ
            obtain ⟨x, hx, rfl⟩ := mem_image.1 hτ1
            have hxσ : trans choose eval r x = σ := hτ2
            apply mem_image.2
            refine ⟨(choose r σ).map (fun p => eval p x),
              mem_image_of_mem _ (mem_filter.2 ⟨hx, hxσ⟩), ?_⟩
            show _ = ((choose r (trans choose eval r x)).map (fun p => eval p x))
              :: trans choose eval r x
            rw [hxσ]
        _ ≤ ((U.filter (fun x => trans choose eval r x = σ)).image
                (fun x => (choose r σ).map (fun p => eval p x))).card := card_image_le
        _ ≤ 2 ^ cost touches bits (choose r σ) :=
            card_outcomes eval touches bits _ (choose r σ)
              (fun p _ ht x hx => hbits p ht x (mem_filter.1 hx).1)
              (fun p _ ht x hx y hy => hconst p ht x (mem_filter.1 hx).1 y (mem_filter.1 hy).1)
    have hpos : (0 : ℝ) < 2 ^ cost touches bits (choose r σ) := by positivity
    have hpos' : (0 : ℝ) < 2 ^ Jt choose touches bits r σ := by positivity
    calc _ ≤ ((2 : ℝ) ^ cost touches bits (choose r σ))
            * ((2 : ℝ) ^ (Jt choose touches bits r σ + cost touches bits (choose r σ)))⁻¹ := by
          gcongr
          exact_mod_cast hcard
      _ = ((2 : ℝ) ^ Jt choose touches bits r σ)⁻¹ := by
          rw [pow_add]; field_simp

/-- **Lemma K.** The number of keys `x ∈ U` with `J_U(x) ≤ a` and
`|S(x) ∩ U| < 2^(-a-b) |U|` is at most `2^(-b) |U|`, after any number `k` of rounds. -/
theorem lemmaK [DecidableEq α] (U : Finset α)
    (hbits : ∀ p, touches p = true → ∀ x ∈ U, eval p x < 2 ^ bits p)
    (hconst : ∀ p, touches p = false → ∀ x ∈ U, ∀ y ∈ U, eval p x = eval p y)
    (k : ℕ) (a b : ℝ) :
    ((U.filter (fun x => (J choose eval touches bits k x : ℝ) ≤ a ∧
        (((U.filter (fun y => trans choose eval k y = trans choose eval k x)).card : ℕ) : ℝ)
          < (2 : ℝ) ^ (-a - b) * U.card)).card : ℝ)
      ≤ (2 : ℝ) ^ (-b) * U.card := by
  set tk := trans choose eval k with htk
  set G := (U.image tk).filter (fun σ => (Jt choose touches bits k σ : ℝ) ≤ a ∧
    (((U.filter (fun y => tk y = σ)).card : ℕ) : ℝ) < (2 : ℝ) ^ (-a - b) * U.card) with hG
  have hbad : U.filter (fun x => (J choose eval touches bits k x : ℝ) ≤ a ∧
        (((U.filter (fun y => tk y = tk x)).card : ℕ) : ℝ) < (2 : ℝ) ^ (-a - b) * U.card)
      = U.filter (fun x => tk x ∈ G) := by
    ext x
    simp only [mem_filter, hG, mem_image]
    constructor
    · rintro ⟨hx, h1, h2⟩
      exact ⟨hx, ⟨x, hx, rfl⟩, h1, h2⟩
    · rintro ⟨hx, -, h1, h2⟩
      exact ⟨hx, h1, h2⟩
  have hcount : ((U.filter (fun x => tk x ∈ G)).card : ℝ)
      = ∑ σ ∈ G, (((U.filter (fun y => tk y = σ)).card : ℕ) : ℝ) := by
    rw [card_eq_sum_card_fiberwise (s := U.filter (fun x => tk x ∈ G)) (f := tk) (t := G)
      (fun x hx => (mem_filter.1 hx).2)]
    push_cast
    apply sum_congr rfl
    intro σ hσ
    congr 2
    ext y
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨hy, -⟩, h⟩
      exact ⟨hy, h⟩
    · rintro ⟨hy, h⟩
      exact ⟨⟨hy, h ▸ hσ⟩, h⟩
  have hGc : (G.card : ℝ) * (2 : ℝ) ^ (-a) ≤ 1 := by
    calc (G.card : ℝ) * (2 : ℝ) ^ (-a) = ∑ σ ∈ G, (2 : ℝ) ^ (-a) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ σ ∈ G, ((2 : ℝ) ^ Jt choose touches bits k σ)⁻¹ := by
          apply sum_le_sum
          intro σ hσ
          have hJ := (mem_filter.1 hσ).2.1
          rw [← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ ≤ ∑ σ ∈ U.image tk, ((2 : ℝ) ^ Jt choose touches bits k σ)⁻¹ :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
      _ ≤ 1 := kraft choose eval touches bits U hbits hconst k
  have hU : (0 : ℝ) ≤ (2 : ℝ) ^ (-b) * U.card := by positivity
  rw [hbad, hcount]
  calc ∑ σ ∈ G, (((U.filter (fun y => tk y = σ)).card : ℕ) : ℝ)
      ≤ ∑ σ ∈ G, (2 : ℝ) ^ (-a - b) * U.card := by
        apply sum_le_sum
        intro σ hσ
        exact (mem_filter.1 hσ).2.2.le
    _ = ((G.card : ℝ) * (2 : ℝ) ^ (-a)) * ((2 : ℝ) ^ (-b) * U.card) := by
        rw [sum_const, nsmul_eq_mul, show -a - b = -a + -b by ring,
          Real.rpow_add (by norm_num)]
        ring
    _ ≤ 1 * ((2 : ℝ) ^ (-b) * U.card) := mul_le_mul_of_nonneg_right hGc hU
    _ = _ := one_mul _

end LemmaK

section Front

open Classical

/-- The front `ell = min {s ∈ 1..L : tau ≤ I s}`, and `L + 1` if there is none. -/
def front (L : ℕ) (tau : ℝ) (I : ℕ → ℝ) : ℕ :=
  if h : ∃ s, 1 ≤ s ∧ s ≤ L ∧ tau ≤ I s then Nat.find h else L + 1

/-- The front is between `1` and `L + 1`. -/
theorem one_le_front (L : ℕ) (tau : ℝ) (I : ℕ → ℝ) : 1 ≤ front L tau I := by
  by_cases h : ∃ s, 1 ≤ s ∧ s ≤ L ∧ tau ≤ I s
  · rw [front, dif_pos h]; exact (Nat.find_spec h).1
  · rw [front, dif_neg h]; omega

theorem front_le (L : ℕ) (tau : ℝ) (I : ℕ → ℝ) : front L tau I ≤ L + 1 := by
  by_cases h : ∃ s, 1 ≤ s ∧ s ≤ L ∧ tau ≤ I s
  · rw [front, dif_pos h]; exact (Nat.find_spec h).2.1.trans (Nat.le_succ _)
  · rw [front, dif_neg h]

/-- Every scale `1 ≤ s < ell` is light. -/
theorem light_below (L : ℕ) (tau : ℝ) (I : ℕ → ℝ) (s : ℕ) (hs1 : 1 ≤ s)
    (hs : s < front L tau I) : I s < tau := by
  by_contra hc
  push_neg at hc
  by_cases h : ∃ s, 1 ≤ s ∧ s ≤ L ∧ tau ≤ I s
  · rw [front, dif_pos h] at hs
    have hfL := (Nat.find_spec h).2.1
    exact Nat.find_min h hs ⟨hs1, by omega, hc⟩
  · rw [front, dif_neg h] at hs
    exact h ⟨s, hs1, by omega, hc⟩

/-- If `ell ≤ L`, the unit of scale `ell` is heavy. -/
theorem heavy_at (L : ℕ) (tau : ℝ) (I : ℕ → ℝ) (hle : front L tau I ≤ L) :
    tau ≤ I (front L tau I) := by
  by_cases h : ∃ s, 1 ≤ s ∧ s ≤ L ∧ tau ≤ I s
  · rw [front, dif_pos h]; exact (Nat.find_spec h).2.2
  · rw [front, dif_neg h] at hle; omega

theorem front_le_one (L : ℕ) (tau : ℝ) (I : ℕ → ℝ) (hL : 1 ≤ L) (hfin : tau ≤ I 1) :
    front L tau I ≤ 1 := by
  have h : ∃ s, 1 ≤ s ∧ s ≤ L ∧ tau ≤ I s := ⟨1, le_refl _, hL, hfin⟩
  rw [front, dif_pos h]
  exact Nat.find_min' h ⟨le_refl _, hL, hfin⟩

theorem front_eq_top (L : ℕ) (tau : ℝ) (I : ℕ → ℝ) (h0 : ∀ s, 1 ≤ s → s ≤ L → I s < tau) :
    front L tau I = L + 1 := by
  have h : ¬ ∃ s, 1 ≤ s ∧ s ≤ L ∧ tau ≤ I s := by
    rintro ⟨s, h1, h2, h3⟩
    linarith [h0 s h1 h2]
  rw [front, dif_neg h]

/-- The event `B_{r+1}`: with `e = ell_r`, the unit of scale `e - 1` is light
(`I_r(e-1) < tau_r`), `e - 1 - j ≥ 1`, and the round-`(r+1)` increment at scale
`e - 1 - j` exceeds `delta_r = tau_{r+1} - tau_r`. -/
def BEvent (L j : ℕ) (tau : ℕ → ℝ) (I N : ℕ → ℕ → ℝ) (r : ℕ) : Prop :=
  1 ≤ front L (tau r) (I r) - 1 - j ∧
  I r (front L (tau r) (I r) - 1) < tau r ∧
  tau (r + 1) - tau r < N (r + 1) (front L (tau r) (I r) - 1 - j)

/-- **Deterministic step.** If the front drops by more than `j` in round `r+1`
(`ell_{r+1} ≤ ell_r - 1 - j`), then `B_{r+1}` holds. -/
theorem det_step (L j : ℕ) (tau : ℕ → ℝ) (I N : ℕ → ℕ → ℝ)
    (hN : ∀ r s s', s ≤ s' → N r s ≤ N r s')
    (hstep : ∀ r s, I (r + 1) s ≤ I r s + N (r + 1) s) (r : ℕ)
    (hdrop : front L (tau (r + 1)) (I (r + 1)) + j + 1 ≤ front L (tau r) (I r)) :
    BEvent L j tau I N r := by
  have hs'1 := one_le_front L (tau (r + 1)) (I (r + 1))
  have heL := front_le L (tau r) (I r)
  have hs'L : front L (tau (r + 1)) (I (r + 1)) ≤ L := by omega
  have hheavy := heavy_at L (tau (r + 1)) (I (r + 1)) hs'L
  have hlight' := light_below L (tau r) (I r) _ hs'1 (by omega)
  have hlight := light_below L (tau r) (I r) (front L (tau r) (I r) - 1) (by omega) (by omega)
  refine ⟨by omega, hlight, ?_⟩
  have h1 := hstep r (front L (tau (r + 1)) (I (r + 1)))
  have h2 := hN (r + 1) (front L (tau (r + 1)) (I (r + 1))) (front L (tau r) (I r) - 1 - j)
    (by omega)
  linarith

/-- **Front argument.** If `ell_0 = L + 1` and no `B_{r+1}` occurs for `r < k`,
then `ell_k ≥ L + 1 - k j`. -/
theorem front_drop (L j : ℕ) (tau : ℕ → ℝ) (I N : ℕ → ℕ → ℝ)
    (hN : ∀ r s s', s ≤ s' → N r s ≤ N r s')
    (hstep : ∀ r s, I (r + 1) s ≤ I r s + N (r + 1) s)
    (h0 : ∀ s, 1 ≤ s → s ≤ L → I 0 s < tau 0)
    (k : ℕ) (hnoB : ∀ r < k, ¬ BEvent L j tau I N r) :
    L + 1 ≤ front L (tau k) (I k) + k * j := by
  induction k with
  | zero =>
    rw [front_eq_top L (tau 0) (I 0) (h0)]
    simp
  | succ k ih =>
    have ih' := ih (fun r hr => hnoB r (by omega))
    have hnot : ¬ (front L (tau (k + 1)) (I (k + 1)) + j + 1 ≤ front L (tau k) (I k)) :=
      fun hd => hnoB k (by omega) (det_step L j tau I N hN hstep k hd)
    rw [Nat.succ_mul]
    generalize k * j = m at *
    omega

/-- **Finished keys need a `B` event.** If `k j < L` and `x` is finished
(`I_k(1) ≥ tau_k`, i.e. `ell_k = 1`), then `B_{r+1}` holds for some `r < k`. -/
theorem finished_has_B (L j : ℕ) (tau : ℕ → ℝ) (I N : ℕ → ℕ → ℝ)
    (hN : ∀ r s s', s ≤ s' → N r s ≤ N r s')
    (hstep : ∀ r s, I (r + 1) s ≤ I r s + N (r + 1) s)
    (h0 : ∀ s, 1 ≤ s → s ≤ L → I 0 s < tau 0)
    (k : ℕ) (hkj : k * j < L) (hfin : tau k ≤ I k 1) :
    ∃ r < k, BEvent L j tau I N r := by
  by_contra hcon
  push_neg at hcon
  have hd := front_drop L j tau I N hN hstep h0 k hcon
  have hL : 1 ≤ L := by
    generalize k * j = m at *
    omega
  have h1 := front_le_one L (tau k) (I k) hL hfin
  generalize k * j = m at *
  omega

/-- **Counting form** (`#finished ≤ Σ_r #{x : B_{r+1}(x)}`), for a finite set of
keys, each with its own potentials `I x`, increments `N x` (same thresholds). -/
theorem finished_count {κ : Type*} (X : Finset κ) (L j : ℕ) (tau : ℕ → ℝ)
    (I N : κ → ℕ → ℕ → ℝ)
    (hN : ∀ x r s s', s ≤ s' → N x r s ≤ N x r s')
    (hstep : ∀ x r s, I x (r + 1) s ≤ I x r s + N x (r + 1) s)
    (h0 : ∀ x s, 1 ≤ s → s ≤ L → I x 0 s < tau 0)
    (k : ℕ) (hkj : k * j < L) :
    (X.filter (fun x => tau k ≤ I x k 1)).card
      ≤ ∑ r ∈ range k, (X.filter (fun x => BEvent L j tau (I x) (N x) r)).card := by
  calc (X.filter (fun x => tau k ≤ I x k 1)).card
      ≤ ((range k).biUnion (fun r => X.filter (fun x => BEvent L j tau (I x) (N x) r))).card := by
        apply card_le_card
        intro x hx
        obtain ⟨hxX, hf⟩ := mem_filter.1 hx
        obtain ⟨r, hr, hB⟩ :=
          finished_has_B L j tau (I x) (N x) (hN x) (hstep x) (h0 x) k hkj hf
        exact mem_biUnion.2 ⟨r, mem_range.2 hr, mem_filter.2 ⟨hxX, hB⟩⟩
    _ ≤ _ := card_biUnion_le

end Front

/-! ## Lemma K for the concrete AP⁺ probe types

Keys and table words are natural numbers, bit `i` of `x` is `x.testBit i`.
A unit `U` has a range `R` of positions with `max R ≤ top`, and its keys agree with
a word `c` (its constant bits) outside `R`.  The four probe types and the
touching rule are those of Section 4 of the note; `msb` has `tM` output bits with
`W < 2 ^ tM` (i.e. `tM ≥ log2 (W + 1)`) and its table word is a `W`-bit word.
`EQ` is allowed on any finite set `I` of positions (the note uses intervals). -/

section APplus

open Classical

/-- The AP⁺ probes. -/
inductive Probe (W : ℕ) where
  | read (p : ℕ)
  | eq (I : Finset ℕ) (y : ℕ)
  | msb (y : Fin (2 ^ W))
  | cmp (y : ℕ)

variable {W : ℕ}

/-- Output bits: `1` for READ, EQ, CMP and `tM` for MSB. -/
def Probe.bits (tM : ℕ) : Probe W → ℕ
  | .msb _ => tM
  | _ => 1

/-- Outcomes: the bit, the equality flag, `msb (x XOR y)` (as `Nat.log 2`), `[x < y]`. -/
def Probe.eval : Probe W → ℕ → ℕ
  | .read p, x => if x.testBit p then 1 else 0
  | .eq I y, x => if ∀ i ∈ I, x.testBit i = y.testBit i then 1 else 0
  | .msb y, x => Nat.log 2 (x ^^^ y.val)
  | .cmp y, x => if x < y then 1 else 0

/-- The touching rule of Section 4. -/
def Probe.touches (R : Finset ℕ) (top c : ℕ) : Probe W → Bool
  | .read p => decide (p ∈ R)
  | .eq I y => decide ((∃ i ∈ I, i ∈ R) ∧ ∀ i ∈ I, i ∉ R → c.testBit i = y.testBit i)
  | .msb y => decide (∀ i, top < i → c.testBit i = y.val.testBit i)
  | .cmp y => decide (∀ i, top < i → c.testBit i = y.testBit i)

theorem testBit_div_pow (z m i : ℕ) : (z / 2 ^ m).testBit i = z.testBit (m + i) := by
  rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]

theorem div_pow_eq_of_bits (x x' m : ℕ) (h : ∀ i, m ≤ i → x.testBit i = x'.testBit i) :
    x / 2 ^ m = x' / 2 ^ m := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_div_pow, testBit_div_pow]
  exact h _ (by omega)

theorem div_pow_ne_zero (z m i : ℕ) (hi : m ≤ i) (h : z.testBit i = true) : z / 2 ^ m ≠ 0 := by
  intro h0
  have := testBit_div_pow z m (i - m)
  rw [h0, Nat.zero_testBit, show m + (i - m) = i by omega, h] at this
  exact Bool.false_ne_true this

theorem log_split (z m : ℕ) (hne : z / 2 ^ m ≠ 0) :
    Nat.log 2 z = Nat.log 2 (z / 2 ^ m) + m := by
  have hz : z ≠ 0 := by rintro rfl; simp at hne
  have h1 : 2 ^ Nat.log 2 (z / 2 ^ m) ≤ z / 2 ^ m := Nat.pow_log_le_self 2 hne
  have h2 : z / 2 ^ m < 2 ^ (Nat.log 2 (z / 2 ^ m) + 1) :=
    Nat.lt_pow_succ_log_self (by norm_num) _
  have hpos : 0 < 2 ^ m := by positivity
  have h3 : z / 2 ^ m * 2 ^ m ≤ z := Nat.div_mul_le_self z (2 ^ m)
  have h4 : z < 2 ^ m * (z / 2 ^ m + 1) := Nat.lt_mul_div_succ z hpos
  rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, hz⟩)]
  constructor
  · rw [pow_add]; exact le_trans (Nat.mul_le_mul_right _ h1) h3
  · calc z < 2 ^ m * (z / 2 ^ m + 1) := h4
      _ ≤ 2 ^ m * 2 ^ (Nat.log 2 (z / 2 ^ m) + 1) := Nat.mul_le_mul_left _ h2
      _ = 2 ^ (Nat.log 2 (z / 2 ^ m) + m + 1) := by rw [← pow_add]; ring_nf

theorem lt_iff_div_lt (x y d : ℕ) (h : x / d ≠ y / d) : x < y ↔ x / d < y / d := by
  constructor
  · intro hxy; exact lt_of_le_of_ne (Nat.div_le_div_right hxy.le) h
  · intro hq
    by_contra hc
    exact absurd (Nat.div_le_div_right (not_lt.1 hc)) (not_le.2 hq)

/-- A probe that does not touch `U` is constant on `U`. -/
theorem Probe.const_of_not_touches (U R : Finset ℕ) (top c : ℕ)
    (hR : ∀ i ∈ R, i ≤ top) (hc : ∀ x ∈ U, ∀ i, i ∉ R → x.testBit i = c.testBit i)
    (p : Probe W) (ht : p.touches R top c = false) :
    ∀ x ∈ U, ∀ x' ∈ U, p.eval x = p.eval x' := by
  intro x hx x' hx'
  have habove : ∀ z ∈ U, ∀ i, top < i → z.testBit i = c.testBit i := fun z hz i hi =>
    hc z hz i (fun hiR => by have := hR i hiR; omega)
  cases p with
  | read q =>
    have hq : q ∉ R := by simpa [Probe.touches] using ht
    simp only [Probe.eval, hc x hx q hq, hc x' hx' q hq]
  | eq I y =>
    have ht' : ¬ ((∃ i ∈ I, i ∈ R) ∧ ∀ i ∈ I, i ∉ R → c.testBit i = y.testBit i) := by
      simpa only [Probe.touches, decide_eq_false_iff_not] using ht
    by_cases hI : ∃ i ∈ I, i ∈ R
    · have hbad : ∃ i ∈ I, i ∉ R ∧ c.testBit i ≠ y.testBit i := by
        by_contra hb
        push_neg at hb
        exact ht' ⟨hI, fun i hi hiR => hb i hi hiR⟩
      obtain ⟨i, hiI, hiR, hne⟩ := hbad
      have e1 : ¬ ∀ i ∈ I, x.testBit i = y.testBit i := fun h =>
        hne (by rw [← hc x hx i hiR]; exact h i hiI)
      have e2 : ¬ ∀ i ∈ I, x'.testBit i = y.testBit i := fun h =>
        hne (by rw [← hc x' hx' i hiR]; exact h i hiI)
      simp only [Probe.eval, e1, e2, ↓reduceIte]
    · push_neg at hI
      have hiff : (∀ i ∈ I, x.testBit i = y.testBit i) ↔
          (∀ i ∈ I, x'.testBit i = y.testBit i) := by
        constructor
        · intro h i hi
          rw [hc x' hx' i (hI i hi), ← hc x hx i (hI i hi)]; exact h i hi
        · intro h i hi
          rw [hc x hx i (hI i hi), ← hc x' hx' i (hI i hi)]; exact h i hi
      simp only [Probe.eval, hiff]
  | msb y =>
    have ht' : ¬ ∀ i, top < i → c.testBit i = y.val.testBit i := by
      simpa only [Probe.touches, decide_eq_false_iff_not] using ht
    push_neg at ht'
    obtain ⟨i0, hi0, hne⟩ := ht'
    have hdiv : (x ^^^ y.val) / 2 ^ (top + 1) = (x' ^^^ y.val) / 2 ^ (top + 1) := by
      apply div_pow_eq_of_bits
      intro i hi
      rw [Nat.testBit_xor, Nat.testBit_xor, habove x hx i (by omega),
        habove x' hx' i (by omega)]
    have hbit : (x ^^^ y.val).testBit i0 = true := by
      rw [Nat.testBit_xor, habove x hx i0 hi0]
      revert hne
      cases c.testBit i0 <;> cases y.val.testBit i0 <;> simp
    have hnz := div_pow_ne_zero _ (top + 1) i0 (by omega) hbit
    show Nat.log 2 (x ^^^ y.val) = Nat.log 2 (x' ^^^ y.val)
    have hnz' : (x' ^^^ y.val) / 2 ^ (top + 1) ≠ 0 := hdiv ▸ hnz
    calc Nat.log 2 (x ^^^ y.val) = Nat.log 2 ((x ^^^ y.val) / 2 ^ (top + 1)) + (top + 1) :=
          log_split _ _ hnz
      _ = Nat.log 2 ((x' ^^^ y.val) / 2 ^ (top + 1)) + (top + 1) := by rw [hdiv]
      _ = Nat.log 2 (x' ^^^ y.val) := (log_split _ _ hnz').symm
  | cmp y =>
    have ht' : ¬ ∀ i, top < i → c.testBit i = y.testBit i := by
      simpa only [Probe.touches, decide_eq_false_iff_not] using ht
    push_neg at ht'
    obtain ⟨i0, hi0, hne⟩ := ht'
    have hdiv : x / 2 ^ (top + 1) = x' / 2 ^ (top + 1) := by
      apply div_pow_eq_of_bits
      intro i hi
      rw [habove x hx i (by omega), habove x' hx' i (by omega)]
    have hney : x / 2 ^ (top + 1) ≠ y / 2 ^ (top + 1) := by
      intro h
      have h' := congrArg (fun z => z.testBit (i0 - (top + 1))) h
      simp only [testBit_div_pow, show top + 1 + (i0 - (top + 1)) = i0 by omega] at h'
      exact hne (by rw [← habove x hx i0 hi0]; exact h')
    have hiff : x < y ↔ x' < y := by
      rw [lt_iff_div_lt x y _ hney, lt_iff_div_lt x' y _ (hdiv ▸ hney), hdiv]
    simp only [Probe.eval, hiff]

/-- Outcome ranges: a probe with `t` output bits has `< 2 ^ t` outcomes on `W`-bit keys. -/
theorem Probe.eval_lt (tM : ℕ) (hW : W < 2 ^ tM) (p : Probe W) (x : ℕ) (hx : x < 2 ^ W) :
    p.eval x < 2 ^ p.bits tM := by
  cases p with
  | read q => simp only [Probe.eval, Probe.bits]; split_ifs <;> norm_num
  | eq I y => simp only [Probe.eval, Probe.bits]; split_ifs <;> norm_num
  | cmp y => simp only [Probe.eval, Probe.bits]; split_ifs <;> norm_num
  | msb y =>
    simp only [Probe.eval, Probe.bits]
    have hz : x ^^^ y.val < 2 ^ W := Nat.xor_lt_two_pow hx y.isLt
    have : Nat.log 2 (x ^^^ y.val) ≤ W := by
      calc Nat.log 2 (x ^^^ y.val) ≤ Nat.log 2 (2 ^ W) := Nat.log_mono_right hz.le
        _ = W := Nat.log_pow (by norm_num) W
    omega

/-- **Lemma K for AP⁺** (READ, set/interval EQ, MSB, CMP probes, any adaptive
procedure, any number of rounds `k`, any reals `a`, `b`). -/
theorem lemmaK_APplus (tM : ℕ) (hW : W < 2 ^ tM) (U R : Finset ℕ) (top c : ℕ)
    (hU : ∀ x ∈ U, x < 2 ^ W) (hR : ∀ i ∈ R, i ≤ top)
    (hc : ∀ x ∈ U, ∀ i, i ∉ R → x.testBit i = c.testBit i)
    (choose : ℕ → List (List ℕ) → List (Probe W)) (k : ℕ) (a b : ℝ) :
    ((U.filter (fun x =>
        (J choose (fun p x => p.eval x) (Probe.touches R top c) (Probe.bits tM) k x : ℝ) ≤ a ∧
        (((U.filter (fun y => trans choose (fun p x => p.eval x) k y
            = trans choose (fun p x => p.eval x) k x)).card : ℕ) : ℝ)
          < (2 : ℝ) ^ (-a - b) * U.card)).card : ℝ)
      ≤ (2 : ℝ) ^ (-b) * U.card :=
  lemmaK choose (fun p x => p.eval x) (Probe.touches R top c) (Probe.bits tM) U
    (fun p _ x hx => Probe.eval_lt tM hW p x (hU x hx))
    (fun p ht x hx y hy => Probe.const_of_not_touches U R top c hR hc p ht x hx y hy) k a b

end APplus

end V63B.Kraft

#print axioms V63B.Kraft.kraft
#print axioms V63B.Kraft.lemmaK
#print axioms V63B.Kraft.lemmaK_APplus
#print axioms V63B.Kraft.det_step
#print axioms V63B.Kraft.front_drop
#print axioms V63B.Kraft.finished_has_B
#print axioms V63B.Kraft.finished_count
