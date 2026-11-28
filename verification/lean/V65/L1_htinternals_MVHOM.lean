import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Option
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.GroupTheory.Perm.DomMulAct
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# V65, explorer `ht_internals`, claim MV-HOM (atomic-lane move model)

Model `AM(K, a)`: the keys are the elements of a finite type `α` (`m = Fintype.card α`).
A configuration is a partition of the keys into words (blocks) of at most `K` keys.
One operation replaces at most `a` words by at most `a` words (necessarily a repartition of
their union).  Control is free: we only count the configurations reachable from a fixed start
configuration `C₀`.

Contents (all deterministic counting statements; logarithms are to base 2):

* `card_successors`, `card_reach`: one operation leads to at most
  `c₀ = (m+1)^a · a^(aK)` configurations; at most `c₀^T` are reachable in `≤ T` operations
  (operations may be trivial, so "exactly `T`" = "at most `T`"; this gives `T` where the
  note has `T + 1`).
* `MV_labels`, `MV_labels_log`, `MV_labels_log_claim`, `MV_level_log`: Lemma MV (i).
* `MV_ranks`, `MV_ranks_log`, `MV_ranks_log_claim`, `MV_ranks_sqrt`, `MV_ranks_round`:
  Lemma MV (ii). The per-configuration count is `P^P · q^m` (weak order of the words, offset
  of each key), not the note's `P! 2^P q^m`; its logarithm `P log P + m log q` is within the
  note's `P (log m + 1) + m log q`, so the stated inequality follows.
* `Step.pull`, `pull_eq_of_not_touches`, `reach_pull`, `MV_ranks_proj`, `MV_labels_proj`,
  `MV_ranks_round_proj`: Lemma PROJ.
* `sum_touchCount_le`, `HOM_avg`, `HOM_round`, `HOM_level`: Corollary HOM in the corrected
  form (fixed start configuration; the inputs of the groups are independent: all tuples of
  within-group inputs are considered and the bound is on the sum over all of them, i.e. on
  the expectation under the uniform distribution).
-/

namespace V65MVHOM

open Finset

section Model

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A configuration of `AM(K, ·)`: a partition of all keys into non-empty words of at most
`K` keys. -/
structure IsConfig (K : ℕ) (C : Finset (Finset α)) : Prop where
  nonempty : ∀ b ∈ C, b.Nonempty
  disjoint : ∀ b ∈ C, ∀ b' ∈ C, b ≠ b' → Disjoint b b'
  cover : ∀ x : α, ∃ b ∈ C, x ∈ b
  small : ∀ b ∈ C, b.card ≤ K

/-- One operation of `AM(K, a)`: at most `a` words `S` of `C` are replaced by at most `a`
words `S'`; the result is again a configuration (so `S'` is a repartition of the union of
`S` into words of at most `K` keys). -/
def Step (K a : ℕ) (C C' : Finset (Finset α)) : Prop :=
  IsConfig K C ∧ IsConfig K C' ∧
    ∃ S S' : Finset (Finset α), S ⊆ C ∧ S.card ≤ a ∧ S'.card ≤ a ∧ C' = (C \ S) ∪ S'

omit [Fintype α] in
theorem IsConfig.eq_of_mem {K : ℕ} {C : Finset (Finset α)} (h : IsConfig K C)
    {b b' : Finset α} (hb : b ∈ C) (hb' : b' ∈ C) {x : α} (hx : x ∈ b) (hx' : x ∈ b') :
    b = b' := by
  by_contra hne
  exact (Finset.disjoint_left.mp (h.disjoint b hb b' hb' hne) hx) hx'

theorem IsConfig.card_le {K : ℕ} {C : Finset (Finset α)} (h : IsConfig K C) :
    C.card ≤ Fintype.card α := by
  classical
  have hne : ∀ b : C, ∃ x, x ∈ b.1 := fun b => h.nonempty b.1 b.2
  choose f hf using hne
  have hinj : Function.Injective f := by
    intro b b' hbb
    refine Subtype.ext (h.eq_of_mem b.2 b'.2 (hf b) ?_)
    rw [hbb]; exact hf b'
  simpa using Fintype.card_le_of_injective f hinj

omit [Fintype α] in
/-- Symmetric form of an operation: at most `a` words disappear and at most `a` appear. -/
theorem step_iff {K a : ℕ} {C C' : Finset (Finset α)} :
    Step K a C C' ↔
      IsConfig K C ∧ IsConfig K C' ∧ (C \ C').card ≤ a ∧ (C' \ C).card ≤ a := by
  constructor
  · rintro ⟨hC, hC', S, S', hS, hSa, hS'a, rfl⟩
    refine ⟨hC, hC', ?_, ?_⟩
    · refine (card_le_card ?_).trans hSa
      intro b hb
      simp only [mem_sdiff, mem_union] at hb
      tauto
    · refine (card_le_card ?_).trans hS'a
      intro b hb
      simp only [mem_sdiff, mem_union] at hb
      tauto
  · rintro ⟨hC, hC', h1, h2⟩
    refine ⟨hC, hC', C \ C', C' \ C, sdiff_subset, h1, h2, ?_⟩
    ext b
    simp only [mem_sdiff, mem_union]
    tauto

theorem Step.refl {K a : ℕ} {C : Finset (Finset α)} (h : IsConfig K C) : Step K a C C :=
  step_iff.mpr ⟨h, h, by simp, by simp⟩

/-- At most `(n+1)^a` subsets of size at most `a` of an `n`-set. -/
theorem card_small_subsets {β : Type*} [DecidableEq β] (X : Finset β) (a : ℕ) :
    (X.powerset.filter (fun S => S.card ≤ a)).card ≤ (X.card + 1) ^ a := by
  induction a with
  | zero =>
    have hsub : X.powerset.filter (fun S => S.card ≤ 0) ⊆ {∅} := by
      intro S hS
      simp only [mem_filter, Nat.le_zero, card_eq_zero] at hS
      simp [hS.2]
    simpa using card_le_card hsub
  | succ a ih =>
    have hsub : X.powerset.filter (fun S => S.card ≤ a + 1) ⊆
        ((insertNone X) ×ˢ (X.powerset.filter (fun S => S.card ≤ a))).image
          (fun p => p.1.elim p.2 (fun x => insert x p.2)) := by
      intro S hS
      rw [mem_filter, mem_powerset] at hS
      rw [mem_image]
      rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
      · exact ⟨(none, ∅), by simp, rfl⟩
      · refine ⟨(some x, S.erase x), ?_, ?_⟩
        · simp only [mem_product, mem_filter, mem_powerset]
          refine ⟨by simpa using hS.1 hx, (erase_subset _ _).trans hS.1, ?_⟩
          rw [card_erase_of_mem hx]; omega
        · simp [insert_erase hx]
    calc (X.powerset.filter (fun S => S.card ≤ a + 1)).card
        ≤ _ := card_le_card hsub
      _ ≤ ((insertNone X) ×ˢ (X.powerset.filter (fun S => S.card ≤ a))).card := card_image_le
      _ = (X.card + 1) * (X.powerset.filter (fun S => S.card ≤ a)).card := by
          rw [card_product, card_insertNone]
      _ ≤ (X.card + 1) * (X.card + 1) ^ a := Nat.mul_le_mul_left _ ih
      _ = (X.card + 1) ^ (a + 1) := by ring

/-- The configuration obtained from `C` by replacing the words in `S` by the non-empty fibres
of the fate function `f` on the union of `S`. -/
def decode {a : ℕ} (C S : Finset (Finset α)) (f : α → Fin a) : Finset (Finset α) :=
  (C \ S) ∪ ((univ.image fun r : Fin a => (S.biUnion id).filter (fun x => f x = r)).erase ∅)

omit [Fintype α] in
/-- Every successor is described by the set of removed words and a fate (one of `a` output
words) for each key of their union. -/
theorem step_eq_decode {K a : ℕ} (ha : 0 < a) {C C' : Finset (Finset α)}
    (h : Step K a C C') :
    ∃ f : α → Fin a, (∀ x, x ∉ (C \ C').biUnion id → f x = ⟨0, ha⟩) ∧
      C' = decode C (C \ C') f := by
  classical
  obtain ⟨hC, hC', -, h2⟩ := step_iff.mp h
  -- a key of the union lies in a new word; a new word lies in the union
  have hU_S' : ∀ x ∈ (C \ C').biUnion id, ∀ b ∈ C', x ∈ b → b ∈ C' \ C := by
    intro x hx b hb hxb
    rw [mem_sdiff]
    refine ⟨hb, fun hbC => ?_⟩
    rw [mem_biUnion] at hx
    obtain ⟨c, hc, hxc⟩ := hx
    rw [mem_sdiff] at hc
    have hcb : c = b := hC.eq_of_mem hc.1 hbC hxc hxb
    subst hcb
    exact hc.2 hb
  have hS'_U : ∀ b ∈ C' \ C, ∀ x ∈ b, x ∈ (C \ C').biUnion id := by
    intro b hb x hxb
    rw [mem_sdiff] at hb
    obtain ⟨c, hc, hxc⟩ := hC.cover x
    rw [mem_biUnion]
    refine ⟨c, ?_, hxc⟩
    rw [mem_sdiff]
    refine ⟨hc, fun hcC' => ?_⟩
    have hcb : c = b := hC'.eq_of_mem hcC' hb.1 hxc hxb
    subst hcb
    exact hb.2 hc
  -- an injective numbering of the new words by `Fin a`
  have hcard : Fintype.card (↥(C' \ C)) ≤ Fintype.card (Fin a) := by
    rw [Fintype.card_coe, Fintype.card_fin]; exact h2
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le hcard
  obtain ⟨idx, hidx_def⟩ : ∃ idx : Finset α → Fin a,
      ∀ b (hb : b ∈ C' \ C), idx b = ι ⟨b, hb⟩ :=
    ⟨fun b => if hb : b ∈ C' \ C then ι ⟨b, hb⟩ else ⟨0, ha⟩, fun b hb => by simp only [hb, ↓reduceDIte]⟩
  have hidx : ∀ b ∈ C' \ C, ∀ b' ∈ C' \ C, idx b = idx b' → b = b' := by
    intro b hb b' hb' hbb
    rw [hidx_def b hb, hidx_def b' hb'] at hbb
    exact congrArg Subtype.val (ι.injective hbb)
  choose blk hblk using hC'.cover
  obtain ⟨f, hf⟩ : ∃ f : α → Fin a,
      ∀ x, f x = if x ∈ (C \ C').biUnion id then idx (blk x) else ⟨0, ha⟩ :=
    ⟨_, fun _ => rfl⟩
  have hkey : ∀ b ∈ C' \ C,
      b = ((C \ C').biUnion id).filter (fun x => f x = idx b) := by
    intro b hb
    have hbC' : b ∈ C' := (mem_sdiff.mp hb).1
    ext x
    rw [mem_filter]
    constructor
    · intro hxb
      have hxU := hS'_U b hb x hxb
      refine ⟨hxU, ?_⟩
      have hbx : blk x = b := hC'.eq_of_mem (hblk x).1 hbC' (hblk x).2 hxb
      rw [hf x, hbx]; simp only [hxU, ↓reduceIte]
    · rintro ⟨hxU, hfx⟩
      rw [hf x] at hfx; simp only [hxU, ↓reduceIte] at hfx
      have hbx : blk x ∈ C' \ C := hU_S' x hxU _ (hblk x).1 (hblk x).2
      have hbb : blk x = b := hidx _ hbx _ hb hfx
      rw [← hbb]
      exact (hblk x).2
  refine ⟨f, fun x hx => by rw [hf x]; simp only [hx, ↓reduceIte], ?_⟩
  have hfib : C' \ C = (univ.image fun r : Fin a =>
      ((C \ C').biUnion id).filter (fun x => f x = r)).erase ∅ := by
    ext b
    rw [mem_erase, mem_image]
    constructor
    · intro hb
      refine ⟨?_, idx b, mem_univ _, (hkey b hb).symm⟩
      exact (hC'.nonempty b (mem_sdiff.mp hb).1).ne_empty
    · rintro ⟨hne, r, -, rfl⟩
      obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr hne
      rw [mem_filter] at hx
      have hbx : blk x ∈ C' \ C := hU_S' x hx.1 _ (hblk x).1 (hblk x).2
      have hr : r = idx (blk x) := by
        rw [← hx.2, hf x]; simp only [hx.1, ↓reduceIte]
      rw [hr, ← hkey _ hbx]
      exact hbx
  unfold decode
  rw [← hfib]
  ext b
  simp only [mem_union, mem_sdiff]
  tauto

theorem card_piFinset_ite {a : ℕ} (U : Finset α) (z : Fin a) :
    (Fintype.piFinset (fun x => if x ∈ U then (univ : Finset (Fin a)) else {z})).card
      = a ^ U.card := by
  rw [Fintype.card_piFinset]
  have h : ∀ x, (if x ∈ U then (univ : Finset (Fin a)) else {z}).card
      = if x ∈ U then a else 1 := by
    intro x; split_ifs <;> simp
  simp only [h]
  rw [Finset.prod_ite_mem, univ_inter, prod_const]

/-- **Counting fact.** From any configuration one operation of `AM(K, a)` leads to at most
`c₀ = (m+1)^a · a^(aK)` configurations. -/
theorem card_successors {K a : ℕ} (ha : 0 < a) (C : Finset (Finset α))
    (𝒮 : Finset (Finset (Finset α))) (h𝒮 : ∀ C' ∈ 𝒮, Step K a C C') :
    𝒮.card ≤ (Fintype.card α + 1) ^ a * a ^ (a * K) := by
  classical
  rcases 𝒮.eq_empty_or_nonempty with rfl | ⟨C1, hC1⟩
  · simp
  have hC : IsConfig K C := (h𝒮 C1 hC1).1
  have hsub : 𝒮 ⊆ (C.powerset.filter (fun S => S.card ≤ a)).biUnion
      (fun S => (Fintype.piFinset (fun x => if x ∈ S.biUnion id
        then (univ : Finset (Fin a)) else {⟨0, ha⟩})).image (decode C S)) := by
    intro C' hC'
    obtain ⟨f, hf0, hfC'⟩ := step_eq_decode ha (h𝒮 C' hC')
    rw [mem_biUnion]
    refine ⟨C \ C', ?_, ?_⟩
    · rw [mem_filter, mem_powerset]
      exact ⟨sdiff_subset, (step_iff.mp (h𝒮 C' hC')).2.2.1⟩
    · rw [mem_image]
      refine ⟨f, ?_, hfC'.symm⟩
      rw [Fintype.mem_piFinset]
      intro x
      by_cases hx : x ∈ (C \ C').biUnion id
      · simp only [hx, ↓reduceIte, mem_univ]
      · simp only [hx, ↓reduceIte, hf0 x hx, mem_singleton]
  have hFU : ∀ S ∈ C.powerset.filter (fun S => S.card ≤ a),
      ((Fintype.piFinset (fun x => if x ∈ S.biUnion id
        then (univ : Finset (Fin a)) else {⟨0, ha⟩})).image (decode C S)).card
        ≤ a ^ (a * K) := by
    intro S hS
    rw [mem_filter, mem_powerset] at hS
    have hUcard : (S.biUnion id).card ≤ a * K := by
      calc (S.biUnion id).card ≤ ∑ b ∈ S, (id b).card := card_biUnion_le
        _ ≤ ∑ _b ∈ S, K := Finset.sum_le_sum (fun b hb => hC.small b (hS.1 hb))
        _ = S.card * K := by simp
        _ ≤ a * K := Nat.mul_le_mul_right K hS.2
    calc _ ≤ _ := card_image_le
      _ = a ^ (S.biUnion id).card := card_piFinset_ite _ _
      _ ≤ a ^ (a * K) := Nat.pow_le_pow_right ha hUcard
  calc 𝒮.card ≤ _ := card_le_card hsub
    _ ≤ ∑ S ∈ C.powerset.filter (fun S => S.card ≤ a), _ := card_biUnion_le
    _ ≤ ∑ _S ∈ C.powerset.filter (fun S => S.card ≤ a), a ^ (a * K) :=
        Finset.sum_le_sum hFU
    _ = (C.powerset.filter (fun S => S.card ≤ a)).card * a ^ (a * K) := by simp
    _ ≤ (C.card + 1) ^ a * a ^ (a * K) :=
        Nat.mul_le_mul_right _ (card_small_subsets C a)
    _ ≤ (Fintype.card α + 1) ^ a * a ^ (a * K) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by have := hC.card_le; omega) a)

/-- `Reach K a C₀ t C`: `C` is obtained from the start configuration `C₀` by exactly `t`
operations of `AM(K, a)` (operations may be trivial, so this is "at most `t`"). -/
inductive Reach (K a : ℕ) (C₀ : Finset (Finset α)) : ℕ → Finset (Finset α) → Prop
  | start : Reach K a C₀ 0 C₀
  | step {t : ℕ} {C C' : Finset (Finset α)} :
      Reach K a C₀ t C → Step K a C C' → Reach K a C₀ (t + 1) C'

omit [Fintype α] in
theorem Reach.isConfig {K a : ℕ} {C₀ : Finset (Finset α)} (h0 : IsConfig K C₀) {t : ℕ}
    {C : Finset (Finset α)} (h : Reach K a C₀ t C) : IsConfig K C := by
  cases h with
  | start => exact h0
  | step _ hs => exact hs.2.1

theorem Reach.mono {K a : ℕ} {C₀ : Finset (Finset α)} (h0 : IsConfig K C₀) {t : ℕ}
    {C : Finset (Finset α)} (h : Reach K a C₀ t C) {T : ℕ} (hT : t ≤ T) :
    Reach K a C₀ T C := by
  induction T, hT using Nat.le_induction with
  | base => exact h
  | succ n _ ih => exact Reach.step ih (Step.refl (ih.isConfig h0))

/-- At most `c₀^t` configurations are reachable by `t` operations. -/
theorem card_reach {K a : ℕ} (ha : 0 < a) (C₀ : Finset (Finset α)) (t : ℕ)
    (𝒮 : Finset (Finset (Finset α))) (h𝒮 : ∀ C ∈ 𝒮, Reach K a C₀ t C) :
    𝒮.card ≤ ((Fintype.card α + 1) ^ a * a ^ (a * K)) ^ t := by
  classical
  induction t generalizing 𝒮 with
  | zero =>
    have hsub : 𝒮 ⊆ {C₀} := by
      intro C hC
      have hr := h𝒮 C hC
      cases hr
      simp
    simpa using card_le_card hsub
  | succ t ih =>
    have hsub : 𝒮 ⊆ (univ.filter (fun C => Reach K a C₀ t C)).biUnion
        (fun C => univ.filter (fun C' => Step K a C C')) := by
      intro C' hC'
      have hr := h𝒮 C' hC'
      cases hr with
      | @step _ C _ hr hs =>
        rw [mem_biUnion]
        exact ⟨C, mem_filter.mpr ⟨mem_univ _, hr⟩, mem_filter.mpr ⟨mem_univ _, hs⟩⟩
    calc 𝒮.card ≤ _ := card_le_card hsub
      _ ≤ ∑ C ∈ univ.filter (fun C => Reach K a C₀ t C),
            (univ.filter (fun C' => Step K a C C')).card := card_biUnion_le
      _ ≤ ∑ _C ∈ univ.filter (fun C => Reach K a C₀ t C),
            ((Fintype.card α + 1) ^ a * a ^ (a * K)) :=
          Finset.sum_le_sum (fun C _ =>
            card_successors ha C _ (fun C' hC' => (mem_filter.mp hC').2))
      _ = (univ.filter (fun C => Reach K a C₀ t C)).card *
            ((Fintype.card α + 1) ^ a * a ^ (a * K)) := by simp
      _ ≤ ((Fintype.card α + 1) ^ a * a ^ (a * K)) ^ t *
            ((Fintype.card α + 1) ^ a * a ^ (a * K)) :=
          Nat.mul_le_mul_right _ (ih _ (fun C hC => (mem_filter.mp hC).2))
      _ = _ := by ring

/-- **Counting core.** If every configuration is good for at most `M` inputs, then at most
`c₀^T · M` inputs can be served (a good configuration reached) within `T` operations from the
fixed start configuration, whatever the control. -/
theorem card_served {Ω : Type*} {K a : ℕ} (ha : 0 < a) {C₀ : Finset (Finset α)}
    (h0 : IsConfig K C₀) (good : Finset (Finset α) → Ω → Prop) (M T : ℕ)
    (hM : ∀ C, IsConfig K C → ∀ W : Finset Ω, (∀ ω ∈ W, good C ω) → W.card ≤ M)
    (W : Finset Ω)
    (hW : ∀ ω ∈ W, ∃ C, (∃ t ≤ T, Reach K a C₀ t C) ∧ good C ω) :
    W.card ≤ ((Fintype.card α + 1) ^ a * a ^ (a * K)) ^ T * M := by
  classical
  have hsub : W ⊆ (univ.filter (fun C => Reach K a C₀ T C)).biUnion
      (fun C => W.filter (fun ω => good C ω)) := by
    intro ω hω
    obtain ⟨C, ⟨t, ht, hr⟩, hg⟩ := hW ω hω
    rw [mem_biUnion]
    exact ⟨C, by simp [hr.mono h0 ht], by simp [hω, hg]⟩
  calc W.card ≤ _ := card_le_card hsub
    _ ≤ ∑ C ∈ univ.filter (fun C => Reach K a C₀ T C),
          (W.filter (fun ω => good C ω)).card := card_biUnion_le
    _ ≤ ∑ _C ∈ univ.filter (fun C => Reach K a C₀ T C), M :=
        Finset.sum_le_sum (fun C hC =>
          hM C ((mem_filter.mp hC).2.isConfig h0) _ (fun ω hω => (mem_filter.mp hω).2))
    _ = (univ.filter (fun C => Reach K a C₀ T C)).card * M := by simp
    _ ≤ _ := Nat.mul_le_mul_right _
        (card_reach ha C₀ T _ (fun C hC => (mem_filter.mp hC).2))

end Model

/-! ## Lemma MV (i): labels -/

section Labels

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Every word of `C` is label-constant. -/
def LabelConst {B : ℕ} (C : Finset (Finset α)) (lab : α → Fin B) : Prop :=
  ∀ b ∈ C, ∀ x ∈ b, ∀ y ∈ b, lab x = lab y

/-- `C` is good for the labelling: label-constant words, at most `2m/K` of them. -/
def GoodLab {B : ℕ} (K : ℕ) (C : Finset (Finset α)) (lab : α → Fin B) : Prop :=
  LabelConst C lab ∧ K * C.card ≤ 2 * Fintype.card α

/-- Balanced labelling: each of the `B` labels on exactly `n` keys. -/
def Balanced {B : ℕ} (n : ℕ) (lab : α → Fin B) : Prop :=
  ∀ i : Fin B, (univ.filter (fun x => lab x = i)).card = n

/-- The count profile of a labelling. -/
def profile {B : ℕ} (lab : α → Fin B) : Fin B → ℕ :=
  fun i => (univ.filter (fun x => lab x = i)).card

omit [Fintype α] in
/-- A configuration with `P` words is label-constant for at most `B^P` labellings. -/
theorem card_labelConst {B K : ℕ} {C : Finset (Finset α)} (hC : IsConfig K C)
    (W : Finset (α → Fin B)) (hW : ∀ lab ∈ W, LabelConst C lab) : W.card ≤ B ^ C.card := by
  classical
  have hne : ∀ b : C, ∃ x, x ∈ b.1 := fun b => hC.nonempty b.1 b.2
  choose rep hrep using hne
  have hle : W.card ≤ (univ : Finset (C → Fin B)).card := by
    refine card_le_card_of_injOn (fun lab b => lab (rep b)) (fun _ _ => mem_coe.mpr (mem_univ _)) ?_
    intro lab hlab lab' hlab' heq
    funext x
    obtain ⟨b, hb, hxb⟩ := hC.cover x
    have h1 := hW lab (mem_coe.mp hlab) b hb x hxb (rep ⟨b, hb⟩) (hrep ⟨b, hb⟩)
    have h2 := hW lab' (mem_coe.mp hlab') b hb x hxb (rep ⟨b, hb⟩) (hrep ⟨b, hb⟩)
    have h3 : lab (rep ⟨b, hb⟩) = lab' (rep ⟨b, hb⟩) := congrFun heq ⟨b, hb⟩
    rw [h1, h2]; exact h3
  simpa using hle

omit [DecidableEq α] in
theorem profile_sum {B : ℕ} (lab : α → Fin B) : ∑ i, profile lab i = Fintype.card α := by
  unfold profile
  rw [← Finset.card_univ (α := α)]
  exact (Finset.card_eq_sum_card_fiberwise (fun x _ => mem_coe.mpr (mem_univ (lab x)))).symm

omit [DecidableEq α] in
theorem profile_comp_perm {B : ℕ} (lab : α → Fin B) (g : Equiv.Perm α) :
    profile (lab ∘ g) = profile lab := by
  funext i
  unfold profile
  exact Finset.card_equiv g (fun x => by simp)

omit [DecidableEq α] in
theorem exists_perm_of_profile_eq {B : ℕ} {lab lab' : α → Fin B}
    (h : profile lab' = profile lab) : ∃ τ : Equiv.Perm α, lab' = lab ∘ τ := by
  classical
  have hcard : ∀ i : Fin B,
      Fintype.card {x // lab' x = i} = Fintype.card {x // lab x = i} := by
    intro i
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact congrFun h i
  refine ⟨Equiv.ofFiberEquiv (fun i => Fintype.equivOfCardEq (hcard i)), ?_⟩
  funext x
  exact (Equiv.ofFiberEquiv_map _ x).symm

/-- Number of count profiles: at most `(m+1)^(B-1)`. -/
theorem card_profiles {B : ℕ} (hB : 0 < B) (Pr : Finset (Fin B → ℕ)) (m : ℕ)
    (h : ∀ c ∈ Pr, ∑ i, c i = m) : Pr.card ≤ (m + 1) ^ (B - 1) := by
  obtain ⟨B', rfl⟩ : ∃ B', B = B' + 1 := ⟨B - 1, by omega⟩
  have hle : Pr.card ≤ (Fintype.piFinset (fun _ : Fin B' => range (m + 1))).card := by
    refine card_le_card_of_injOn (fun c j => c (Fin.castSucc j)) ?_ ?_
    · intro c hc
      rw [mem_coe, Fintype.mem_piFinset]
      intro j
      rw [mem_range]
      show c (Fin.castSucc j) < m + 1
      have hs := h c (mem_coe.mp hc)
      have hle : c (Fin.castSucc j) ≤ ∑ i, c i :=
        Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _) (mem_univ _)
      omega
    · intro c hc c' hc' heq
      have h1 := h c (mem_coe.mp hc)
      have h2 := h c' (mem_coe.mp hc')
      rw [Fin.sum_univ_castSucc] at h1 h2
      have hsum : ∑ j : Fin B', c (Fin.castSucc j) = ∑ j : Fin B', c' (Fin.castSucc j) :=
        Finset.sum_congr rfl (fun j _ => congrFun heq j)
      funext i
      refine Fin.lastCases ?_ (fun j => congrFun heq j) i
      omega
  rw [Fintype.card_piFinset_const, card_range] at hle
  simpa using hle

theorem factorial_mul_pow_le (n c : ℕ) : n.factorial * n ^ c ≤ c.factorial * n ^ n := by
  rcases le_total n c with h | h
  · have h1 := Nat.factorial_mul_pow_sub_le_factorial h
    calc n.factorial * n ^ c = n.factorial * n ^ (c - n) * n ^ n := by
          rw [mul_assoc, ← pow_add, Nat.sub_add_cancel h]
      _ ≤ c.factorial * n ^ n := Nat.mul_le_mul_right _ h1
  · have h1 : (n - (n - c)).factorial * n.descFactorial (n - c) = n.factorial :=
      Nat.factorial_mul_descFactorial (Nat.sub_le n c)
    have h2 : n - (n - c) = c := by omega
    rw [h2] at h1
    calc n.factorial * n ^ c = c.factorial * n.descFactorial (n - c) * n ^ c := by rw [h1]
      _ ≤ c.factorial * n ^ (n - c) * n ^ c :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow n (n - c)))
      _ = c.factorial * n ^ n := by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel h]

/-- The product of factorials with given sum is smallest for the balanced profile. -/
theorem pow_factorial_le_prod {B : ℕ} (n : ℕ) (c : Fin B → ℕ) (hc : ∑ i, c i = n * B) :
    n.factorial ^ B ≤ ∏ i, (c i).factorial := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Nat.factorial_zero, one_pow]
    exact Finset.prod_pos (fun i _ => Nat.factorial_pos _)
  · have h : ∏ i : Fin B, (n.factorial * n ^ c i) ≤ ∏ i : Fin B, ((c i).factorial * n ^ n) :=
      Finset.prod_le_prod (fun i _ => factorial_mul_pow_le n (c i))
    have e1 : ∏ i : Fin B, (n.factorial * n ^ c i) = n.factorial ^ B * n ^ (n * B) := by
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hc]; simp
    have e2 : ∏ i : Fin B, ((c i).factorial * n ^ n)
        = (∏ i, (c i).factorial) * n ^ (n * B) := by
      rw [Finset.prod_mul_distrib, pow_mul]; simp
    rw [e1, e2] at h
    exact Nat.le_of_mul_le_mul_right h (pow_pos hn _)

/-- Orbit–stabiliser count: (number of labellings with the profile of `lab`) times the
product of the factorials of the profile is `m!`. -/
theorem card_class_mul {B : ℕ} (lab : α → Fin B) (𝒞 : Finset (α → Fin B))
    (h𝒞 : ∀ lab', lab' ∈ 𝒞 ↔ profile lab' = profile lab) :
    𝒞.card * ∏ i, (profile lab i).factorial = (Fintype.card α).factorial := by
  classical
  have hstab : (univ.filter (fun g : Equiv.Perm α => lab ∘ g = lab)).card
      = ∏ i, (profile lab i).factorial := by
    have h := DomMulAct.stabilizer_ncard lab
    have e1 : {g : Equiv.Perm α | lab ∘ g = lab}
        = ↑(univ.filter (fun g : Equiv.Perm α => lab ∘ g = lab)) := by ext; simp
    have e2 : ∀ i, {a | lab a = i} = (↑(univ.filter (fun x => lab x = i)) : Set α) := by
      intro i; ext; simp
    rw [e1, Set.ncard_coe_finset] at h
    rw [h]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [e2 i, Set.ncard_coe_finset]
    rfl
  have hfib : ∀ lab' ∈ 𝒞, (univ.filter (fun g : Equiv.Perm α => lab ∘ g = lab')).card
      = ∏ i, (profile lab i).factorial := by
    intro lab' hlab'
    obtain ⟨τ, hτ⟩ := exists_perm_of_profile_eq ((h𝒞 lab').mp hlab')
    rw [← hstab]
    refine Finset.card_equiv (Equiv.mulRight τ⁻¹) (fun g => ?_)
    simp only [mem_filter, mem_univ, true_and, Equiv.coe_mulRight]
    subst hτ
    constructor
    · intro h; funext x
      have h' := congrFun h (τ⁻¹ x)
      simpa using h'
    · intro h; funext x
      have h' := congrFun h (τ x)
      simpa using h'
  have hmaps : ∀ g ∈ (↑(univ : Finset (Equiv.Perm α)) : Set (Equiv.Perm α)),
      lab ∘ g ∈ (↑𝒞 : Set (α → Fin B)) := by
    intro g _
    rw [mem_coe, h𝒞]
    exact profile_comp_perm lab g
  calc 𝒞.card * ∏ i, (profile lab i).factorial
      = ∑ lab' ∈ 𝒞, (univ.filter (fun g : Equiv.Perm α => lab ∘ g = lab')).card := by
        rw [Finset.sum_congr rfl hfib]; simp
    _ = (univ : Finset (Equiv.Perm α)).card :=
        (Finset.card_eq_sum_card_fiberwise hmaps).symm
    _ = (Fintype.card α).factorial := by rw [Finset.card_univ, Fintype.card_perm]

omit [DecidableEq α] in
theorem exists_balanced {B n : ℕ} (hm : Fintype.card α = n * B) :
    ∃ lab : α → Fin B, Balanced n lab := by
  classical
  obtain ⟨e⟩ : Nonempty (α ≃ Fin n × Fin B) :=
    ⟨(Fintype.equivFinOfCardEq hm).trans finProdFinEquiv.symm⟩
  refine ⟨fun x => (e x).2, fun i => ?_⟩
  have h1 : (univ.filter (fun x => (e x).2 = i)).card
      = (univ.filter (fun p : Fin n × Fin B => p.2 = i)).card :=
    Finset.card_equiv e (fun x => by simp)
  rw [h1]
  have h2 : univ.filter (fun p : Fin n × Fin B => p.2 = i)
      = (univ : Finset (Fin n)) ×ˢ {i} := by
    ext ⟨u, v⟩
    simp only [mem_filter, mem_univ, true_and, mem_product, mem_singleton]
  rw [h2, card_product]; simp

/-- The balanced labellings are at least a `(m+1)^-(B-1)` fraction of all `B^m` labellings
(the balanced multinomial is the largest of at most `(m+1)^(B-1)` multinomials). -/
theorem card_balanced_ge {B n : ℕ} (hB : 0 < B) (hm : Fintype.card α = n * B)
    (𝓛 : Finset (α → Fin B)) (h𝓛 : ∀ lab, Balanced n lab → lab ∈ 𝓛) :
    B ^ Fintype.card α ≤ 𝓛.card * (Fintype.card α + 1) ^ (B - 1) := by
  classical
  obtain ⟨lab0, h0⟩ := exists_balanced (α := α) hm
  have h𝓑sub : univ.filter (fun lab : α → Fin B => profile lab = profile lab0) ⊆ 𝓛 := by
    intro lab hlab
    apply h𝓛
    intro i
    have hi := congrFun (mem_filter.mp hlab).2 i
    exact hi.trans (h0 i)
  have hbal := card_class_mul lab0
    (univ.filter (fun lab : α → Fin B => profile lab = profile lab0)) (by intro lab'; simp)
  have hprof0 : ∏ i, (profile lab0 i).factorial = n.factorial ^ B := by
    have hi : ∀ i, profile lab0 i = n := h0
    simp [hi]
  rw [hprof0] at hbal
  have hcls : ∀ lab : α → Fin B,
      (univ.filter (fun lab' : α → Fin B => profile lab' = profile lab)).card
        ≤ (univ.filter (fun lab : α → Fin B => profile lab = profile lab0)).card := by
    intro lab
    have h1 := card_class_mul lab
      (univ.filter (fun lab' : α → Fin B => profile lab' = profile lab)) (by intro lab'; simp)
    have h2 := pow_factorial_le_prod n (profile lab) (by rw [profile_sum, hm])
    have h3 : (univ.filter (fun lab' : α → Fin B => profile lab' = profile lab)).card
          * n.factorial ^ B
        ≤ (univ.filter (fun lab : α → Fin B => profile lab = profile lab0)).card
          * n.factorial ^ B := by
      calc _ ≤ (univ.filter (fun lab' : α → Fin B => profile lab' = profile lab)).card
            * ∏ i, (profile lab i).factorial := Nat.mul_le_mul_left _ h2
        _ = _ := by rw [h1, hbal]
    exact Nat.le_of_mul_le_mul_right h3 (pow_pos (Nat.factorial_pos n) B)
  have hnum : (univ.image (profile (B := B) (α := α))).card
      ≤ (Fintype.card α + 1) ^ (B - 1) :=
    card_profiles hB _ _ (by
      intro c hc
      obtain ⟨lab, -, rfl⟩ := mem_image.mp hc
      exact profile_sum lab)
  calc B ^ Fintype.card α = (univ : Finset (α → Fin B)).card := by simp
    _ = ∑ c ∈ univ.image (profile (B := B) (α := α)),
          (univ.filter (fun lab : α → Fin B => profile lab = c)).card :=
        Finset.card_eq_sum_card_image profile univ
    _ ≤ ∑ _c ∈ univ.image (profile (B := B) (α := α)),
          (univ.filter (fun lab : α → Fin B => profile lab = profile lab0)).card := by
        refine Finset.sum_le_sum (fun c hc => ?_)
        obtain ⟨lab, -, rfl⟩ := mem_image.mp hc
        exact hcls lab
    _ = (univ.image (profile (B := B) (α := α))).card
          * (univ.filter (fun lab : α → Fin B => profile lab = profile lab0)).card := by simp
    _ ≤ (Fintype.card α + 1) ^ (B - 1) * 𝓛.card :=
        Nat.mul_le_mul hnum (card_le_card h𝓑sub)
    _ = _ := Nat.mul_comm _ _

/-- A configuration is good for at most `B^(2m/K)` labellings. -/
theorem card_goodLab {B K : ℕ} (hK : 0 < K) (hB : 0 < B) {C : Finset (Finset α)}
    (hC : IsConfig K C) (W : Finset (α → Fin B)) (hW : ∀ lab ∈ W, GoodLab K C lab) :
    W.card ≤ B ^ (2 * Fintype.card α / K) := by
  rcases W.eq_empty_or_nonempty with rfl | ⟨lab1, hlab1⟩
  · simp
  · have hP : C.card ≤ 2 * Fintype.card α / K :=
      (Nat.le_div_iff_mul_le hK).mpr (by
        have h2 := (hW lab1 hlab1).2
        rw [Nat.mul_comm]; exact h2)
    exact (card_labelConst hC W (fun lab hlab => (hW lab hlab).1)).trans
      (Nat.pow_le_pow_right hB hP)

/-- **Lemma MV (i), counting form.** If for every balanced labelling with `B` labels a good
configuration (label-constant words, at most `2m/K` of them) is reachable from the fixed
start configuration in at most `T` operations of `AM(K, a)`, then
`c₀^T · B^(2m/K) · (m+1)^(B-1) ≥ B^m`. -/
theorem MV_labels {B K a n T : ℕ} (ha : 0 < a) (hK : 0 < K) (hB : 0 < B)
    (hm : Fintype.card α = n * B) {C₀ : Finset (Finset α)} (h0 : IsConfig K C₀)
    (h : ∀ lab : α → Fin B, Balanced n lab →
      ∃ C, (∃ t ≤ T, Reach K a C₀ t C) ∧ GoodLab K C lab) :
    B ^ Fintype.card α ≤
      ((Fintype.card α + 1) ^ a * a ^ (a * K)) ^ T * B ^ (2 * Fintype.card α / K)
        * (Fintype.card α + 1) ^ (B - 1) := by
  classical
  have h1 := card_served ha h0 (fun C (lab : α → Fin B) => GoodLab K C lab)
    (B ^ (2 * Fintype.card α / K)) T (fun C hC W hW => card_goodLab hK hB hC W hW)
    (univ.filter (fun lab : α → Fin B => Balanced n lab))
    (fun lab hlab => h lab (mem_filter.mp hlab).2)
  exact (card_balanced_ge hB hm _ (fun lab hlab => by simp [hlab])).trans
    (Nat.mul_le_mul_right _ h1)

end Labels

/-! ## Lemma MV (ii): rank split -/

section Ranks

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `[m]` can be cut into intervals of length at most `q` (the fibres of a monotone map `J`)
such that the ranks of every word of `C` lie in one interval. -/
def RankSplit (q : ℕ) (C : Finset (Finset α)) (ρ : α ≃ Fin (Fintype.card α)) : Prop :=
  ∃ J : Fin (Fintype.card α) → ℕ, Monotone J ∧
    (∀ j, (univ.filter (fun i => J i = j)).card ≤ q) ∧
    ∀ b ∈ C, ∀ x ∈ b, ∀ y ∈ b, J (ρ x) = J (ρ y)

/-- `C` is `q`-good for the ranking `ρ`. -/
def GoodRank (K q : ℕ) (C : Finset (Finset α)) (ρ : α ≃ Fin (Fintype.card α)) : Prop :=
  RankSplit q C ρ ∧ K * C.card ≤ 2 * Fintype.card α

/-- Number of keys in strictly earlier intervals than the key `x`. -/
def startOf (J : Fin (Fintype.card α) → ℕ) (ρ : α ≃ Fin (Fintype.card α)) (x : α) : ℕ :=
  (univ.filter (fun y : α => J (ρ y) < J (ρ x))).card

/-- Number of words in strictly earlier intervals than the word `b`. -/
def gOf (C : Finset (Finset α)) (J : Fin (Fintype.card α) → ℕ)
    (ρ : α ≃ Fin (Fintype.card α)) (b : Finset α) : ℕ :=
  (C.filter (fun c => ∃ z ∈ c, ∃ w ∈ b, J (ρ z) < J (ρ w))).card

omit [DecidableEq α] in
theorem rank_eq_start_add {J : Fin (Fintype.card α) → ℕ} (hJ : Monotone J)
    (ρ : α ≃ Fin (Fintype.card α)) (x : α) :
    (ρ x : ℕ) = startOf J ρ x +
      (univ.filter (fun i : Fin (Fintype.card α) => i < ρ x ∧ J i = J (ρ x))).card := by
  have h1 : startOf J ρ x
      = (univ.filter (fun i : Fin (Fintype.card α) => J i < J (ρ x))).card := by
    unfold startOf
    exact Finset.card_equiv ρ (fun y => by simp)
  have h2 : (univ.filter (fun i : Fin (Fintype.card α) => i < ρ x)).card = (ρ x : ℕ) := by
    have e : univ.filter (fun i : Fin (Fintype.card α) => i < ρ x) = Finset.Iio (ρ x) := by
      ext i; simp
    rw [e, Fin.card_Iio]
  have h3 := Finset.card_filter_add_card_filter_not
    (s := univ.filter (fun i : Fin (Fintype.card α) => i < ρ x)) (fun i => J i < J (ρ x))
  have h4 : (univ.filter (fun i : Fin (Fintype.card α) => i < ρ x)).filter
      (fun i => J i < J (ρ x)) = univ.filter (fun i => J i < J (ρ x)) := by
    ext i
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      by_contra hle
      exact absurd (hJ (not_lt.mp hle)) (not_le.mpr h)
  have h5 : (univ.filter (fun i : Fin (Fintype.card α) => i < ρ x)).filter
      (fun i => ¬ J i < J (ρ x)) = univ.filter (fun i => i < ρ x ∧ J i = J (ρ x)) := by
    ext i
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h, h'⟩
      exact ⟨h, le_antisymm (hJ h.le) (not_lt.mp h')⟩
    · rintro ⟨h, h'⟩
      exact ⟨h, by rw [h']; exact lt_irrefl _⟩
  rw [h4, h5, h2] at h3
  rw [h1]; exact h3.symm

omit [DecidableEq α] in
theorem rank_sub_start_lt {q : ℕ} {J : Fin (Fintype.card α) → ℕ} (hJ : Monotone J)
    (hq : ∀ j, (univ.filter (fun i => J i = j)).card ≤ q)
    (ρ : α ≃ Fin (Fintype.card α)) (x : α) :
    (ρ x : ℕ) - startOf J ρ x < q := by
  have hlt : (univ.filter (fun i : Fin (Fintype.card α) => i < ρ x ∧ J i = J (ρ x))).card
      < q := by
    refine lt_of_lt_of_le (Finset.card_lt_card ?_) (hq (J (ρ x)))
    rw [Finset.ssubset_def]
    refine ⟨fun i hi => ?_, fun h => ?_⟩
    · simp only [mem_filter, mem_univ, true_and] at hi ⊢
      exact hi.2
    · have hmem : ρ x ∈ univ.filter (fun i => J i = J (ρ x)) := by simp
      have h' := h hmem
      simp only [mem_filter, mem_univ, true_and] at h'
      exact lt_irrefl _ h'.1
  have e := rank_eq_start_add hJ ρ x
  omega

omit [DecidableEq α] in
theorem gOf_lt_iff {C : Finset (Finset α)} {J : Fin (Fintype.card α) → ℕ}
    {ρ : α ≃ Fin (Fintype.card α)}
    (hconst : ∀ b ∈ C, ∀ x ∈ b, ∀ y ∈ b, J (ρ x) = J (ρ y))
    {b b' : Finset α} (hb : b ∈ C) (hb' : b' ∈ C) {x y : α} (hx : x ∈ b) (hy : y ∈ b') :
    J (ρ y) < J (ρ x) ↔ gOf C J ρ b' < gOf C J ρ b := by
  unfold gOf
  constructor
  · intro hlt
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_def]
    constructor
    · intro c hc
      rw [mem_filter] at hc ⊢
      obtain ⟨hcC, z, hz, w, hw, hzw⟩ := hc
      refine ⟨hcC, z, hz, x, hx, ?_⟩
      rw [hconst b' hb' w hw y hy] at hzw
      exact hzw.trans hlt
    · intro hsub
      have hmem : b' ∈ C.filter (fun c => ∃ z ∈ c, ∃ w ∈ b, J (ρ z) < J (ρ w)) :=
        mem_filter.mpr ⟨hb', y, hy, x, hx, hlt⟩
      have h' := hsub hmem
      rw [mem_filter] at h'
      obtain ⟨-, z, hz, w, hw, hzw⟩ := h'
      rw [hconst b' hb' z hz w hw] at hzw
      exact lt_irrefl _ hzw
  · intro hlt
    by_contra hnot
    have hle : J (ρ x) ≤ J (ρ y) := not_lt.mp hnot
    refine absurd (Finset.card_le_card ?_) (not_le.mpr hlt)
    intro c hc
    rw [mem_filter] at hc ⊢
    obtain ⟨hcC, z, hz, w, hw, hzw⟩ := hc
    refine ⟨hcC, z, hz, y, hy, ?_⟩
    rw [hconst b hb w hw x hx] at hzw
    exact lt_of_lt_of_le hzw hle

omit [DecidableEq α] in
theorem gOf_lt_card {C : Finset (Finset α)} {J : Fin (Fintype.card α) → ℕ}
    {ρ : α ≃ Fin (Fintype.card α)}
    (hconst : ∀ b ∈ C, ∀ x ∈ b, ∀ y ∈ b, J (ρ x) = J (ρ y))
    {b : Finset α} (hb : b ∈ C) : gOf C J ρ b < C.card := by
  unfold gOf
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_def]
  refine ⟨filter_subset _ _, fun hsub => ?_⟩
  have h' := hsub hb
  rw [mem_filter] at h'
  obtain ⟨-, z, hz, w, hw, hzw⟩ := h'
  rw [hconst b hb z hz w hw] at hzw
  exact lt_irrefl _ hzw

/-- A configuration with `P` words splits at most `P^P · q^m` rankings into rank intervals
of length at most `q`: the ranking is determined by the weak order of the words (for each
word the number of words in earlier intervals, `< P`) and the offset of each key inside its
interval (`< q`). -/
theorem card_rankSplit {K q : ℕ} {C : Finset (Finset α)} (hC : IsConfig K C)
    (W : Finset (α ≃ Fin (Fintype.card α))) (hW : ∀ ρ ∈ W, RankSplit q C ρ) :
    W.card ≤ C.card ^ C.card * q ^ Fintype.card α := by
  classical
  unfold RankSplit at hW
  choose! J hJ using hW
  have hle : W.card ≤ ((Fintype.piFinset (fun _ : C => range C.card)) ×ˢ
      (Fintype.piFinset (fun _ : α => range q))).card := by
    refine Finset.card_le_card_of_injOn
      (fun ρ => (fun b : C => gOf C (J ρ) ρ b.1, fun x => (ρ x : ℕ) - startOf (J ρ) ρ x))
      ?_ ?_
    · intro ρ hρ
      have hρ' := hJ ρ (mem_coe.mp hρ)
      rw [mem_coe, mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset]
      refine ⟨fun b => ?_, fun x => ?_⟩
      · rw [mem_range]; exact gOf_lt_card hρ'.2.2 b.2
      · rw [mem_range]; exact rank_sub_start_lt hρ'.1 hρ'.2.1 ρ x
    · intro ρ hρ ρ' hρ' heq
      have h1 := hJ ρ (mem_coe.mp hρ)
      have h2 := hJ ρ' (mem_coe.mp hρ')
      simp only [Prod.mk.injEq] at heq
      obtain ⟨hg, hr⟩ := heq
      have hg' : ∀ b ∈ C, gOf C (J ρ) ρ b = gOf C (J ρ') ρ' b :=
        fun b hb => congrFun hg ⟨b, hb⟩
      apply Equiv.ext
      intro x
      apply Fin.ext
      obtain ⟨b, hb, hxb⟩ := hC.cover x
      have hstart : startOf (J ρ) ρ x = startOf (J ρ') ρ' x := by
        unfold startOf
        congr 1
        apply Finset.filter_congr
        intro y _
        obtain ⟨b', hb', hyb'⟩ := hC.cover y
        rw [gOf_lt_iff h1.2.2 hb hb' hxb hyb', gOf_lt_iff h2.2.2 hb hb' hxb hyb',
          hg' b hb, hg' b' hb']
      have e1 := rank_eq_start_add h1.1 ρ x
      have e2 := rank_eq_start_add h2.1 ρ' x
      have hr' : (ρ x : ℕ) - startOf (J ρ) ρ x = (ρ' x : ℕ) - startOf (J ρ') ρ' x :=
        congrFun hr x
      omega
  refine hle.trans (le_of_eq ?_)
  rw [card_product, Fintype.card_piFinset, Fintype.card_piFinset]
  simp

theorem pow_self_mono {x y : ℕ} (h : x ≤ y) : x ^ x ≤ y ^ y := by
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · have hx : x = 0 := by omega
    subst hx; exact le_rfl
  · exact (Nat.pow_le_pow_left h x).trans (Nat.pow_le_pow_right hy h)

/-- A configuration is `q`-good for at most `(2m/K)^(2m/K) · q^m` rankings. -/
theorem card_goodRank {K q : ℕ} (hK : 0 < K) {C : Finset (Finset α)} (hC : IsConfig K C)
    (W : Finset (α ≃ Fin (Fintype.card α))) (hW : ∀ ρ ∈ W, GoodRank K q C ρ) :
    W.card ≤ (2 * Fintype.card α / K) ^ (2 * Fintype.card α / K) * q ^ Fintype.card α := by
  rcases W.eq_empty_or_nonempty with rfl | ⟨ρ1, hρ1⟩
  · simp
  · have hP : C.card ≤ 2 * Fintype.card α / K :=
      (Nat.le_div_iff_mul_le hK).mpr (by
        have h2 := (hW ρ1 hρ1).2
        rw [Nat.mul_comm]; exact h2)
    exact (card_rankSplit hC W (fun ρ hρ => (hW ρ hρ).1)).trans
      (Nat.mul_le_mul_right _ (pow_self_mono hP))

/-- **Lemma MV (ii), counting form.** If for every ranking a `q`-good configuration is
reachable from the fixed start configuration in at most `T` operations of `AM(K, a)`, then
`c₀^T · (2m/K)^(2m/K) · q^m ≥ m!`. -/
theorem MV_ranks {K a q T : ℕ} (ha : 0 < a) (hK : 0 < K) {C₀ : Finset (Finset α)}
    (h0 : IsConfig K C₀)
    (h : ∀ ρ : α ≃ Fin (Fintype.card α),
      ∃ C, (∃ t ≤ T, Reach K a C₀ t C) ∧ GoodRank K q C ρ) :
    (Fintype.card α).factorial ≤
      ((Fintype.card α + 1) ^ a * a ^ (a * K)) ^ T *
        ((2 * Fintype.card α / K) ^ (2 * Fintype.card α / K) * q ^ Fintype.card α) := by
  classical
  have h1 := card_served ha h0 (fun C (ρ : α ≃ Fin (Fintype.card α)) => GoodRank K q C ρ)
    _ T (fun C hC W hW => card_goodRank hK hC W hW) univ (fun ρ _ => h ρ)
  rw [Finset.card_univ, Fintype.card_equiv (Fintype.equivFin α)] at h1
  exact h1

end Ranks

/-! ## Logarithmic forms -/

section Logs

theorem logb_factorial_ge (m : ℕ) :
    (m : ℝ) * Real.logb 2 m - m * Real.logb 2 (Real.exp 1)
      ≤ Real.logb 2 (m.factorial : ℝ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have h2 : (1 : ℝ) < 2 := one_lt_two
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hf : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have h1 := Real.pow_div_factorial_le_exp (x := (m : ℝ)) hm'.le m
  rw [div_le_iff₀ hf] at h1
  have h3 : Real.exp (m : ℝ) = Real.exp 1 ^ m := by rw [← Real.exp_nat_mul, mul_one]
  rw [h3] at h1
  have hlog := Real.logb_le_logb_of_le h2 (by positivity) h1
  rw [Real.logb_pow, Real.logb_mul (by positivity) (by positivity), Real.logb_pow] at hlog
  linarith

theorem logb_c0_pow (m a K T : ℕ) (ha : 0 < a) :
    Real.logb 2 ((((m : ℝ) + 1) ^ a * (a : ℝ) ^ (a * K)) ^ T)
      = T * a * (Real.logb 2 (m + 1) + K * Real.logb 2 a) := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  rw [Real.logb_pow, Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
    Real.logb_pow]
  push_cast
  ring

theorem MV_labels_log_aux (m a K T l P E : ℕ) (ha : 0 < a)
    (h : (2 ^ l) ^ m ≤ ((m + 1) ^ a * a ^ (a * K)) ^ T * (2 ^ l) ^ P * (m + 1) ^ E) :
    (m : ℝ) * l ≤ T * a * (Real.logb 2 (m + 1) + K * Real.logb 2 a) + P * l
      + E * Real.logb 2 (m + 1) := by
  have h2 : (1 : ℝ) < 2 := one_lt_two
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hR : ((2 : ℝ) ^ l) ^ m ≤ (((m : ℝ) + 1) ^ a * (a : ℝ) ^ (a * K)) ^ T
      * ((2 : ℝ) ^ l) ^ P * ((m : ℝ) + 1) ^ E := by
    exact_mod_cast h
  have e2 : ∀ k : ℕ, Real.logb 2 (((2 : ℝ) ^ l) ^ k) = k * l := by
    intro k
    rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one h2]; ring
  have hlog := Real.logb_le_logb_of_le h2 (by positivity) hR
  rw [e2 m, Real.logb_mul (by positivity) (by positivity),
    Real.logb_mul (by positivity) (by positivity),
    logb_c0_pow m a K T ha, e2 P, Real.logb_pow] at hlog
  exact hlog

/-- **Lemma MV (i), logarithmic form** (stronger than stated: `T` instead of `T + 1`).
`B = 2^l` labels, `m = n · 2^l` keys, logarithms to base 2. -/
theorem MV_labels_log {α : Type*} [Fintype α] [DecidableEq α] {l K a n T : ℕ}
    (ha : 0 < a) (hK : 0 < K) (hm : Fintype.card α = n * 2 ^ l)
    {C₀ : Finset (Finset α)} (h0 : IsConfig K C₀)
    (h : ∀ lab : α → Fin (2 ^ l), Balanced n lab →
      ∃ C, (∃ t ≤ T, Reach K a C₀ t C) ∧ GoodLab K C lab) :
    (Fintype.card α : ℝ) * l * (1 - 2 / K)
        - ((2 : ℝ) ^ l - 1) * Real.logb 2 (Fintype.card α + 1)
      ≤ T * a * (Real.logb 2 (Fintype.card α + 1) + K * Real.logb 2 a) := by
  have hnat := MV_labels ha hK (Nat.two_pow_pos l) hm h0 h
  have haux := MV_labels_log_aux (Fintype.card α) a K T l (2 * Fintype.card α / K)
    (2 ^ l - 1) ha hnat
  have hP : ((2 * Fintype.card α / K : ℕ) : ℝ) ≤ 2 * (Fintype.card α : ℝ) / K := by
    have hc := Nat.cast_div_le (α := ℝ) (m := 2 * Fintype.card α) (n := K)
    push_cast at hc; exact hc
  have hE : ((2 ^ l - 1 : ℕ) : ℝ) = (2 : ℝ) ^ l - 1 := by
    rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; ring
  rw [hE] at haux
  have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hPl : ((2 * Fintype.card α / K : ℕ) : ℝ) * l ≤ 2 * (Fintype.card α : ℝ) / K * l :=
    mul_le_mul_of_nonneg_right hP hl
  have e : (Fintype.card α : ℝ) * l * (1 - 2 / K)
      = (Fintype.card α : ℝ) * l - 2 * (Fintype.card α : ℝ) / K * l := by ring
  rw [e]
  linarith

/-- **Lemma MV (i), as stated in the claim** (`T + 1`). -/
theorem MV_labels_log_claim {α : Type*} [Fintype α] [DecidableEq α] {l K a n T : ℕ}
    (ha : 0 < a) (hK : 0 < K) (hm : Fintype.card α = n * 2 ^ l)
    {C₀ : Finset (Finset α)} (h0 : IsConfig K C₀)
    (h : ∀ lab : α → Fin (2 ^ l), Balanced n lab →
      ∃ C, (∃ t ≤ T, Reach K a C₀ t C) ∧ GoodLab K C lab) :
    (Fintype.card α : ℝ) * l * (1 - 2 / K)
        - ((2 : ℝ) ^ l - 1) * Real.logb 2 (Fintype.card α + 1)
      ≤ ((T : ℝ) + 1) * a * (Real.logb 2 (Fintype.card α + 1) + K * Real.logb 2 a) := by
  have h1 := MV_labels_log ha hK hm h0 h
  have hLa : 0 ≤ Real.logb 2 (a : ℝ) :=
    Real.logb_nonneg one_lt_two (by exact_mod_cast ha)
  have hLm : 0 ≤ Real.logb 2 ((Fintype.card α : ℝ) + 1) :=
    Real.logb_nonneg one_lt_two (by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card α)])
  have hD : 0 ≤ (a : ℝ) * (Real.logb 2 (Fintype.card α + 1) + K * Real.logb 2 a) := by
    positivity
  have e : ((T : ℝ) + 1) * a * (Real.logb 2 (Fintype.card α + 1) + K * Real.logb 2 a)
      = T * a * (Real.logb 2 (Fintype.card α + 1) + K * Real.logb 2 a)
        + a * (Real.logb 2 (Fintype.card α + 1) + K * Real.logb 2 a) := by ring
  rw [e]
  linarith

/-- **One band level on one unit, worst case, explicit form.** A unit of scale `s ≥ 1` with
`m = 2^(μ s)` keys is split into its `2^μ` sub-units (each label on `2^(μ(s-1))` keys) with
label-constant words, at most `2m/K` of them. Then
`T · a · (μ s + 1 + K log a) ≥ m μ (1 - 2/K) - (2^μ - 1)(μ s + 1)`. -/
theorem MV_level_log {α : Type*} [Fintype α] [DecidableEq α] {μ s K a T : ℕ}
    (ha : 0 < a) (hK : 0 < K) (hs : 1 ≤ s) (hm : Fintype.card α = 2 ^ (μ * s))
    {C₀ : Finset (Finset α)} (h0 : IsConfig K C₀)
    (h : ∀ lab : α → Fin (2 ^ μ), Balanced (2 ^ (μ * (s - 1))) lab →
      ∃ C, (∃ t ≤ T, Reach K a C₀ t C) ∧ GoodLab K C lab) :
    (2 : ℝ) ^ (μ * s) * μ * (1 - 2 / K) - ((2 : ℝ) ^ μ - 1) * (μ * s + 1)
      ≤ T * a * (μ * s + 1 + K * Real.logb 2 a) := by
  have hm' : Fintype.card α = 2 ^ (μ * (s - 1)) * 2 ^ μ := by
    rw [hm, ← pow_add]
    congr 1
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    rw [Nat.add_sub_cancel]; ring
  have h1 := MV_labels_log ha hK hm' h0 h
  rw [hm] at h1
  push_cast at h1
  have h2 : (1 : ℝ) < 2 := one_lt_two
  have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (μ * s) := one_le_pow₀ (by norm_num)
  have hL0 : 0 ≤ Real.logb 2 ((2 : ℝ) ^ (μ * s) + 1) := Real.logb_nonneg h2 (by linarith)
  have hL1 : Real.logb 2 ((2 : ℝ) ^ (μ * s) + 1) ≤ μ * s + 1 := by
    have hle : (2 : ℝ) ^ (μ * s) + 1 ≤ (2 : ℝ) ^ (μ * s + 1) := by rw [pow_succ]; linarith
    have hl := Real.logb_le_logb_of_le h2 (by linarith) hle
    rw [Real.logb_pow, Real.logb_self_eq_one h2] at hl
    push_cast at hl
    linarith
  have hE : (0 : ℝ) ≤ (2 : ℝ) ^ μ - 1 := by
    have h1' : (1 : ℝ) ≤ (2 : ℝ) ^ μ := one_le_pow₀ (by norm_num)
    linarith
  have hTa : (0 : ℝ) ≤ (T : ℝ) * a := by positivity
  generalize Real.logb 2 ((2 : ℝ) ^ (μ * s) + 1) = L at h1 hL0 hL1
  have k1 := mul_nonneg hE (sub_nonneg.mpr hL1)
  have k2 := mul_nonneg hTa (sub_nonneg.mpr hL1)
  nlinarith [h1, k1, k2]

theorem MV_ranks_log_aux (m a K T P q : ℕ) (ha : 0 < a) (hq : 0 < q) (hm : 0 < m)
    (h : m.factorial ≤ ((m + 1) ^ a * a ^ (a * K)) ^ T * (m ^ P * q ^ m)) :
    Real.logb 2 (m.factorial : ℝ)
      ≤ T * a * (Real.logb 2 (m + 1) + K * Real.logb 2 a)
        + (P * Real.logb 2 m + m * Real.logb 2 q) := by
  have h2 : (1 : ℝ) < 2 := one_lt_two
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hf : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hR : (m.factorial : ℝ) ≤ (((m : ℝ) + 1) ^ a * (a : ℝ) ^ (a * K)) ^ T
      * ((m : ℝ) ^ P * (q : ℝ) ^ m) := by
    exact_mod_cast h
  have hlog := Real.logb_le_logb_of_le h2 hf hR
  rw [Real.logb_mul (by positivity) (by positivity),
    Real.logb_mul (by positivity) (by positivity),
    logb_c0_pow m a K T ha, Real.logb_pow, Real.logb_pow] at hlog
  exact hlog

/-- Arithmetic of Lemma MV (ii): from the counting inequality to the logarithmic form. -/
theorem ranks_arith (m a K T q : ℕ) (ha : 0 < a) (hK : 2 ≤ K) (hq : 0 < q) (hm : 0 < m)
    (h : m.factorial ≤
      ((m + 1) ^ a * a ^ (a * K)) ^ T * ((2 * m / K) ^ (2 * m / K) * q ^ m)) :
    (m : ℝ) * Real.logb 2 ((m : ℝ) / q) - m * Real.logb 2 (Real.exp 1)
        - 2 * (m : ℝ) / K * Real.logb 2 m
      ≤ T * a * (Real.logb 2 (m + 1) + K * Real.logb 2 a) := by
  have hP0 : 2 * m / K ≤ m := by
    calc 2 * m / K ≤ 2 * m / 2 := Nat.div_le_div_left hK (by norm_num)
      _ = m := by omega
  have h' : m.factorial ≤ ((m + 1) ^ a * a ^ (a * K)) ^ T * (m ^ (2 * m / K) * q ^ m) :=
    h.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hP0 _)))
  have haux := MV_ranks_log_aux m a K T (2 * m / K) q ha hq hm h'
  have hfac := logb_factorial_ge m
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hLm : 0 ≤ Real.logb 2 (m : ℝ) :=
    Real.logb_nonneg one_lt_two (by exact_mod_cast hm)
  have hP : ((2 * m / K : ℕ) : ℝ) ≤ 2 * (m : ℝ) / K := by
    have hc := Nat.cast_div_le (α := ℝ) (m := 2 * m) (n := K)
    push_cast at hc; exact hc
  have hPL := mul_le_mul_of_nonneg_right hP hLm
  rw [Real.logb_div hm'.ne' hq'.ne']
  have e : (m : ℝ) * (Real.logb 2 m - Real.logb 2 q)
      = m * Real.logb 2 m - m * Real.logb 2 q := by ring
  rw [e]
  linarith

theorem logb_exp_one_le : Real.logb 2 (Real.exp 1) ≤ 3 / 2 := by
  have h := Real.log_two_gt_d9
  have hpos : 0 < Real.log 2 := by linarith
  unfold Real.logb
  rw [Real.log_exp, div_le_iff₀ hpos]
  linarith

/-- For `q ≤ √m` and `K ≥ 4` the right side of MV (ii) is at least
`m((1/2 - 2/K) log m - 2)`. -/
theorem sqrt_arith (m K q : ℕ) (hK : 4 ≤ K) (hq : 0 < q) (hqm : q * q ≤ m) :
    (m : ℝ) * ((1 / 2 - 2 / K) * Real.logb 2 m - 2)
      ≤ m * Real.logb 2 ((m : ℝ) / q) - m * Real.logb 2 (Real.exp 1)
        - 2 * (m : ℝ) / K * (Real.logb 2 m + 1) := by
  have hm : 0 < m := lt_of_lt_of_le (Nat.mul_pos hq hq) hqm
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hK' : (4 : ℝ) ≤ K := by exact_mod_cast hK
  have hKpos : (0 : ℝ) < K := by linarith
  have hlogq : 2 * Real.logb 2 q ≤ Real.logb 2 m := by
    have hR : (q : ℝ) ^ 2 ≤ m := by
      have hqm' : q ^ 2 ≤ m := by rw [sq]; exact hqm
      exact_mod_cast hqm'
    have hl := Real.logb_le_logb_of_le one_lt_two (by positivity) hR
    rw [Real.logb_pow] at hl
    push_cast at hl
    exact hl
  have he := logb_exp_one_le
  have h2K : 2 / (K : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ hKpos]; linarith
  rw [Real.logb_div hm'.ne' hq'.ne']
  have key : 0 ≤ (m : ℝ) * ((1 / 2) * Real.logb 2 m - Real.logb 2 q + 2
      - Real.logb 2 (Real.exp 1) - 2 / K) := by
    apply mul_nonneg hm'.le
    linarith
  have e : (m : ℝ) * (Real.logb 2 m - Real.logb 2 q) - m * Real.logb 2 (Real.exp 1)
        - 2 * (m : ℝ) / K * (Real.logb 2 m + 1)
        - (m : ℝ) * ((1 / 2 - 2 / K) * Real.logb 2 m - 2)
      = (m : ℝ) * ((1 / 2) * Real.logb 2 m - Real.logb 2 q + 2
        - Real.logb 2 (Real.exp 1) - 2 / K) := by ring
  linarith

/-- The constant of Corollary HOM: for `K ≥ 8`, `K log a ≤ log m`, `log m ≥ 32`,
`(1/2 - 2/K) log m - 2 ≥ (log(m+1) + K log a)/16`. -/
theorem hom_arith (m K a : ℕ) (hm : 0 < m) (hK : 8 ≤ K)
    (hKa : (K : ℝ) * Real.logb 2 a ≤ Real.logb 2 m) (hL : 32 ≤ Real.logb 2 (m : ℝ)) :
    (Real.logb 2 ((m : ℝ) + 1) + K * Real.logb 2 a) / 16
      ≤ (1 / 2 - 2 / K) * Real.logb 2 m - 2 := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hK' : (8 : ℝ) ≤ K := by exact_mod_cast hK
  have hKpos : (0 : ℝ) < K := by linarith
  have h1 : Real.logb 2 ((m : ℝ) + 1) ≤ Real.logb 2 m + 1 := by
    have hle : (m : ℝ) + 1 ≤ 2 * m := by linarith
    have hl := Real.logb_le_logb_of_le one_lt_two (by linarith) hle
    rw [Real.logb_mul (by norm_num) (by linarith), Real.logb_self_eq_one one_lt_two] at hl
    linarith
  have h2K : 2 / (K : ℝ) ≤ 1 / 4 := by
    rw [div_le_iff₀ hKpos]; linarith
  have h3 : (1 / 4 : ℝ) * Real.logb 2 m ≤ (1 / 2 - 2 / K) * Real.logb 2 m :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  linarith

/-- Arithmetic of one HS-T round: in the regime `K ≥ 8`, `K log a ≤ log m`, `log m ≥ 32`,
`q ≤ √m`, the counting inequality of MV (ii) forces `T ≥ m/(16 a)`. -/
theorem round_arith (m a K T q : ℕ) (ha : 0 < a) (hK : 8 ≤ K) (hq : 0 < q)
    (hqm : q * q ≤ m) (hKa : (K : ℝ) * Real.logb 2 a ≤ Real.logb 2 m)
    (hL : 32 ≤ Real.logb 2 (m : ℝ))
    (h : m.factorial ≤
      ((m + 1) ^ a * a ^ (a * K)) ^ T * ((2 * m / K) ^ (2 * m / K) * q ^ m)) :
    m ≤ 16 * a * T := by
  have hm : 0 < m := lt_of_lt_of_le (Nat.mul_pos hq hq) hqm
  have h1 := ranks_arith m a K T q ha (by omega) hq hm h
  have h2 := sqrt_arith m K q (by omega) hq hqm
  have h3 := hom_arith m K a hm hK hKa hL
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hK' : (0 : ℝ) < K := by
    have hK0 : 0 < K := by omega
    exact_mod_cast hK0
  have hLa : 0 ≤ Real.logb 2 (a : ℝ) :=
    Real.logb_nonneg one_lt_two (by exact_mod_cast ha)
  have hLm1 : 0 < Real.logb 2 ((m : ℝ) + 1) := Real.logb_pos one_lt_two (by linarith)
  have hDpos : 0 < Real.logb 2 ((m : ℝ) + 1) + K * Real.logb 2 a :=
    add_pos_of_pos_of_nonneg hLm1 (mul_nonneg hK'.le hLa)
  generalize Real.logb 2 ((m : ℝ) + 1) + K * Real.logb 2 a = D at h1 h3 hDpos
  have h5 : 0 ≤ 2 * (m : ℝ) / K := by positivity
  have h6 : (m : ℝ) * ((1 / 2 - 2 / K) * Real.logb 2 m - 2) ≤ T * a * D := by
    generalize 2 * (m : ℝ) / K = u at h1 h2 h5
    nlinarith [h1, h2, h5]
  have h7 : (m : ℝ) * (D / 16) ≤ T * a * D :=
    (mul_le_mul_of_nonneg_left h3 hm'.le).trans h6
  have h8 : (m : ℝ) ≤ 16 * a * T := by
    by_contra hcon
    have hcon' := not_le.mp hcon
    have hp := mul_pos (sub_pos.mpr hcon') hDpos
    nlinarith [hp]
  exact_mod_cast h8

/-- **Lemma MV (ii), logarithmic form** (stronger than stated: `T` instead of `T + 1`, and
`(2m/K) log m` instead of `(2m/K)(log m + 1)`). Logarithms to base 2. -/
theorem MV_ranks_log {α : Type*} [Fintype α] [DecidableEq α] {K a q T : ℕ}
    (ha : 0 < a) (hK : 2 ≤ K) (hq : 0 < q) (hm : 0 < Fintype.card α)
    {C₀ : Finset (Finset α)} (h0 : IsConfig K C₀)
    (h : ∀ ρ : α ≃ Fin (Fintype.card α),
      ∃ C, (∃ t ≤ T, Reach K a C₀ t C) ∧ GoodRank K q C ρ) :
    (Fintype.card α : ℝ) * Real.logb 2 ((Fintype.card α : ℝ) / q)
        - Fintype.card α * Real.logb 2 (Real.exp 1)
        - 2 * (Fintype.card α : ℝ) / K * Real.logb 2 (Fintype.card α)
      ≤ T * a * (Real.logb 2 (Fintype.card α + 1) + K * Real.logb 2 a) :=
  ranks_arith _ a K T q ha hK hq hm (MV_ranks ha (by omega) h0 h)

/-- **Lemma MV (ii), as stated in the claim.** -/
theorem MV_ranks_log_claim {α : Type*} [Fintype α] [DecidableEq α] {K a q T : ℕ}
    (ha : 0 < a) (hK : 2 ≤ K) (hq : 0 < q) (hm : 0 < Fintype.card α)
    {C₀ : Finset (Finset α)} (h0 : IsConfig K C₀)
    (h : ∀ ρ : α ≃ Fin (Fintype.card α),
      ∃ C, (∃ t ≤ T, Reach K a C₀ t C) ∧ GoodRank K q C ρ) :
    (Fintype.card α : ℝ) * Real.logb 2 ((Fintype.card α : ℝ) / q)
        - Fintype.card α * Real.logb 2 (Real.exp 1)
        - 2 * (Fintype.card α : ℝ) / K * (Real.logb 2 (Fintype.card α) + 1)
      ≤ ((T : ℝ) + 1) * a * (Real.logb 2 (Fintype.card α + 1) + K * Real.logb 2 a) := by
  have h1 := MV_ranks_log ha hK hq hm h0 h
  have hLa : 0 ≤ Real.logb 2 (a : ℝ) :=
    Real.logb_nonneg one_lt_two (by exact_mod_cast ha)
  have hLm : 0 ≤ Real.logb 2 ((Fintype.card α : ℝ) + 1) :=
    Real.logb_nonneg one_lt_two (by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card α)])
  have hD : 0 ≤ (a : ℝ) * (Real.logb 2 (Fintype.card α + 1) + K * Real.logb 2 a) := by
    positivity
  have h5 : 0 ≤ 2 * (Fintype.card α : ℝ) / K := by positivity
  have e : ((T : ℝ) + 1) * a * (Real.logb 2 (Fintype.card α + 1) + K * Real.logb 2 a)
      = T * a * (Real.logb 2 (Fintype.card α + 1) + K * Real.logb 2 a)
        + a * (Real.logb 2 (Fintype.card α + 1) + K * Real.logb 2 a) := by ring
  rw [e]
  generalize 2 * (Fintype.card α : ℝ) / K = u at h1 h5 ⊢
  nlinarith [h1, h5, hD]

/-- **Lemma MV (ii) for `q ≤ √m`, `K ≥ 4`**: `(T+1) a (log(m+1) + K log a) ≥
m((1/2 - 2/K) log m - 2)`. -/
theorem MV_ranks_sqrt {α : Type*} [Fintype α] [DecidableEq α] {K a q T : ℕ}
    (ha : 0 < a) (hK : 4 ≤ K) (hq : 0 < q) (hqm : q * q ≤ Fintype.card α)
    {C₀ : Finset (Finset α)} (h0 : IsConfig K C₀)
    (h : ∀ ρ : α ≃ Fin (Fintype.card α),
      ∃ C, (∃ t ≤ T, Reach K a C₀ t C) ∧ GoodRank K q C ρ) :
    (Fintype.card α : ℝ) * ((1 / 2 - 2 / K) * Real.logb 2 (Fintype.card α) - 2)
      ≤ ((T : ℝ) + 1) * a * (Real.logb 2 (Fintype.card α + 1) + K * Real.logb 2 a) :=
  (sqrt_arith _ K q hK hq hqm).trans
    (MV_ranks_log_claim ha (by omega) hq (lt_of_lt_of_le (Nat.mul_pos hq hq) hqm) h0 h)

/-- **One HS-T round on one group, worst case**: in the regime `K ≥ 8`, `K log a ≤ log m`,
`log m ≥ 32`, splitting every ranking into rank intervals of at most `√m` keys with at most
`2m/K` words needs `T ≥ m/(16a)` operations. -/
theorem MV_ranks_round {α : Type*} [Fintype α] [DecidableEq α] {K a q T : ℕ}
    (ha : 0 < a) (hK : 8 ≤ K) (hq : 0 < q) (hqm : q * q ≤ Fintype.card α)
    (hKa : (K : ℝ) * Real.logb 2 a ≤ Real.logb 2 (Fintype.card α))
    (hL : 32 ≤ Real.logb 2 (Fintype.card α : ℝ))
    {C₀ : Finset (Finset α)} (h0 : IsConfig K C₀)
    (h : ∀ ρ : α ≃ Fin (Fintype.card α),
      ∃ C, (∃ t ≤ T, Reach K a C₀ t C) ∧ GoodRank K q C ρ) :
    Fintype.card α ≤ 16 * a * T :=
  round_arith _ a K T q ha hK hq hqm hKa hL (MV_ranks ha (by omega) h0 h)

end Logs

/-! ## Lemma PROJ -/

section Proj

variable {α β : Type*} [DecidableEq α] [Fintype β] [DecidableEq β]

/-- The keys of the sub-instance `β` (embedded by `ι`) that lie in the word `b`. -/
def pullWord (ι : β → α) (b : Finset α) : Finset β := univ.filter (fun y => ι y ∈ b)

/-- Deleting all keys outside the sub-instance: the restricted configuration. -/
def pull (ι : β → α) (C : Finset (Finset α)) : Finset (Finset β) :=
  (C.image (pullWord ι)).erase ∅

theorem mem_pull {ι : β → α} {C : Finset (Finset α)} {d : Finset β} :
    d ∈ pull ι C ↔ d.Nonempty ∧ ∃ b ∈ C, pullWord ι b = d := by
  unfold pull
  rw [mem_erase, mem_image, nonempty_iff_ne_empty]

theorem pull_isConfig {K : ℕ} {ι : β → α} (hι : Function.Injective ι)
    {C : Finset (Finset α)} (hC : IsConfig K C) : IsConfig K (pull ι C) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d hd; exact (mem_pull.mp hd).1
  · intro d hd d' hd' hne
    obtain ⟨-, b, hb, rfl⟩ := mem_pull.mp hd
    obtain ⟨-, b', hb', rfl⟩ := mem_pull.mp hd'
    have hbb : b ≠ b' := fun h => hne (by rw [h])
    rw [Finset.disjoint_left]
    intro y hy hy'
    simp only [pullWord, mem_filter, mem_univ, true_and] at hy hy'
    exact Finset.disjoint_left.mp (hC.disjoint b hb b' hb' hbb) hy hy'
  · intro y
    obtain ⟨b, hb, hyb⟩ := hC.cover (ι y)
    have hy : y ∈ pullWord ι b := by
      simp only [pullWord, mem_filter, mem_univ, true_and]; exact hyb
    exact ⟨pullWord ι b, mem_pull.mpr ⟨⟨y, hy⟩, b, hb, rfl⟩, hy⟩
  · intro d hd
    obtain ⟨-, b, hb, rfl⟩ := mem_pull.mp hd
    refine (Finset.card_le_card_of_injOn ι ?_ hι.injOn).trans (hC.small b hb)
    intro y hy
    have hy' := mem_coe.mp hy
    simp only [pullWord, mem_filter, mem_univ, true_and] at hy'
    exact mem_coe.mpr hy'

theorem pull_sdiff_subset {ι : β → α} {C C' : Finset (Finset α)} :
    pull ι C \ pull ι C' ⊆ (C \ C').image (pullWord ι) := by
  intro d hd
  rw [mem_sdiff] at hd
  obtain ⟨hne, b, hb, rfl⟩ := mem_pull.mp hd.1
  rw [mem_image]
  exact ⟨b, mem_sdiff.mpr ⟨hb, fun hb' => hd.2 (mem_pull.mpr ⟨hne, b, hb', rfl⟩)⟩, rfl⟩

/-- **Lemma PROJ (1).** Deleting the keys outside a sub-instance turns an operation of
`AM(K, a)` into an operation of `AM(K, a)` on the sub-instance. -/
theorem Step.pull {K a : ℕ} {ι : β → α} (hι : Function.Injective ι)
    {C C' : Finset (Finset α)} (h : Step K a C C') :
    Step K a (pull ι C) (pull ι C') := by
  obtain ⟨hC, hC', h1, h2⟩ := step_iff.mp h
  exact step_iff.mpr ⟨pull_isConfig hι hC, pull_isConfig hι hC',
    ((card_le_card pull_sdiff_subset).trans card_image_le).trans h1,
    ((card_le_card pull_sdiff_subset).trans card_image_le).trans h2⟩

/-- The operation `C → C'` touches the sub-instance: a removed or created word contains one
of its keys. -/
def Touches (ι : β → α) (C C' : Finset (Finset α)) : Prop :=
  ∃ b ∈ (C \ C') ∪ (C' \ C), ∃ y, ι y ∈ b

/-- **Lemma PROJ (2).** An operation that does not touch the sub-instance does not change
the restricted configuration. -/
theorem pull_eq_of_not_touches {ι : β → α} {C C' : Finset (Finset α)}
    (h : ¬ Touches ι C C') : pull ι C = pull ι C' := by
  have key : ∀ D D' : Finset (Finset α), (¬ ∃ b ∈ D \ D', ∃ y, ι y ∈ b) →
      pull ι D ⊆ pull ι D' := by
    intro D D' hn d hd
    obtain ⟨hne, b, hb, rfl⟩ := mem_pull.mp hd
    refine mem_pull.mpr ⟨hne, b, ?_, rfl⟩
    by_contra hb'
    obtain ⟨y, hy⟩ := hne
    simp only [pullWord, mem_filter, mem_univ, true_and] at hy
    exact hn ⟨b, mem_sdiff.mpr ⟨hb, hb'⟩, y, hy⟩
  refine Finset.Subset.antisymm (key C C' ?_) (key C' C ?_)
  · rintro ⟨b, hb, y, hy⟩; exact h ⟨b, mem_union_left _ hb, y, hy⟩
  · rintro ⟨b, hb, y, hy⟩; exact h ⟨b, mem_union_right _ hb, y, hy⟩

open Classical in
/-- Number of operations among the first `T` of the run `D` that touch the sub-instance. -/
noncomputable def touchCount (ι : β → α) (D : ℕ → Finset (Finset α)) (T : ℕ) : ℕ :=
  ((range T).filter (fun i => Touches ι (D i) (D (i + 1)))).card

omit [Fintype β] [DecidableEq β] in
theorem touchCount_zero (ι : β → α) (D : ℕ → Finset (Finset α)) : touchCount ι D 0 = 0 := by
  simp [touchCount]

omit [Fintype β] [DecidableEq β] in
theorem touchCount_succ_of_touches {ι : β → α} {D : ℕ → Finset (Finset α)} {T : ℕ}
    (h : Touches ι (D T) (D (T + 1))) : touchCount ι D (T + 1) = touchCount ι D T + 1 := by
  classical
  simp [touchCount, range_add_one, filter_insert, h]

omit [Fintype β] [DecidableEq β] in
theorem touchCount_succ_of_not_touches {ι : β → α} {D : ℕ → Finset (Finset α)} {T : ℕ}
    (h : ¬ Touches ι (D T) (D (T + 1))) : touchCount ι D (T + 1) = touchCount ι D T := by
  classical
  simp [touchCount, range_add_one, filter_insert, h]

/-- **Lemma PROJ (3).** A run of `T` operations on the larger instance projects to a run on
the sub-instance whose length is the number of operations that touch it. -/
theorem reach_pull {K a : ℕ} {ι : β → α} (hι : Function.Injective ι)
    (D : ℕ → Finset (Finset α)) (T : ℕ) (hD : ∀ i < T, Step K a (D i) (D (i + 1))) :
    Reach K a (pull ι (D 0)) (touchCount ι D T) (pull ι (D T)) := by
  induction T with
  | zero => rw [touchCount_zero]; exact Reach.start
  | succ T ih =>
    have ih' := ih (fun i hi => hD i (Nat.lt_succ_of_lt hi))
    by_cases h : Touches ι (D T) (D (T + 1))
    · rw [touchCount_succ_of_touches h]
      exact Reach.step ih' ((hD T (Nat.lt_succ_self T)).pull hι)
    · rw [touchCount_succ_of_not_touches h, ← pull_eq_of_not_touches h]
      exact ih'

/-- **PROJ + counting core.** Consider any family of runs on the larger instance, one for
each input `ω`, all from the same start configuration. If every configuration of the
sub-instance is good for at most `M` inputs, then at most `c₀^t · M` inputs `ω` have a run
with at most `t` operations touching the sub-instance whose final restricted configuration is
good for `ω`. (`c₀` is computed with the size of the sub-instance.) -/
theorem card_served_proj {Ω : Type*} {K a : ℕ} (ha : 0 < a) {ι : β → α}
    (hι : Function.Injective ι) {C₀ : Finset (Finset α)} (h0 : IsConfig K C₀)
    (good : Finset (Finset β) → Ω → Prop) (M t : ℕ)
    (hM : ∀ C, IsConfig K C → ∀ W : Finset Ω, (∀ ω ∈ W, good C ω) → W.card ≤ M)
    (D : Ω → ℕ → Finset (Finset α)) (len : Ω → ℕ) (W : Finset Ω)
    (hW : ∀ ω ∈ W, D ω 0 = C₀ ∧ (∀ i < len ω, Step K a (D ω i) (D ω (i + 1))) ∧
      touchCount ι (D ω) (len ω) ≤ t ∧ good (pull ι (D ω (len ω))) ω) :
    W.card ≤ ((Fintype.card β + 1) ^ a * a ^ (a * K)) ^ t * M :=
  card_served ha (pull_isConfig hι h0) good M t hM W (fun ω hω => by
    obtain ⟨h1, h2, h3, h4⟩ := hW ω hω
    refine ⟨_, ⟨_, h3, ?_⟩, h4⟩
    have hr := reach_pull hι (D ω) (len ω) h2
    rwa [h1] at hr)

/-- **Lemma PROJ + MV (ii), one group, worst case.** If for every ranking `ρ` of the group
there is a run on the larger instance (from the fixed start) with at most `t` operations
touching the group whose final configuration, restricted to the group, is `q`-good for `ρ`,
then the counting inequality of MV (ii) holds with `T = t` and `m` the size of the group. -/
theorem MV_ranks_proj {K a q t : ℕ} (ha : 0 < a) (hK : 0 < K) {ι : β → α}
    (hι : Function.Injective ι) {C₀ : Finset (Finset α)} (h0 : IsConfig K C₀)
    (D : (β ≃ Fin (Fintype.card β)) → ℕ → Finset (Finset α))
    (len : (β ≃ Fin (Fintype.card β)) → ℕ)
    (h : ∀ ρ, D ρ 0 = C₀ ∧ (∀ i < len ρ, Step K a (D ρ i) (D ρ (i + 1))) ∧
      touchCount ι (D ρ) (len ρ) ≤ t ∧ GoodRank K q (pull ι (D ρ (len ρ))) ρ) :
    (Fintype.card β).factorial ≤
      ((Fintype.card β + 1) ^ a * a ^ (a * K)) ^ t *
        ((2 * Fintype.card β / K) ^ (2 * Fintype.card β / K) * q ^ Fintype.card β) := by
  classical
  have h1 := card_served_proj ha hι h0
    (fun C (ρ : β ≃ Fin (Fintype.card β)) => GoodRank K q C ρ) _ t
    (fun C hC W hW => card_goodRank hK hC W hW) D len univ (fun ρ _ => h ρ)
  rw [Finset.card_univ, Fintype.card_equiv (Fintype.equivFin β)] at h1
  exact h1

/-- **Lemma PROJ + MV (i), one group, worst case.** -/
theorem MV_labels_proj {B K a n t : ℕ} (ha : 0 < a) (hK : 0 < K) (hB : 0 < B)
    (hm : Fintype.card β = n * B) {ι : β → α}
    (hι : Function.Injective ι) {C₀ : Finset (Finset α)} (h0 : IsConfig K C₀)
    (D : (β → Fin B) → ℕ → Finset (Finset α)) (len : (β → Fin B) → ℕ)
    (h : ∀ lab, Balanced n lab → D lab 0 = C₀ ∧
      (∀ i < len lab, Step K a (D lab i) (D lab (i + 1))) ∧
      touchCount ι (D lab) (len lab) ≤ t ∧ GoodLab K (pull ι (D lab (len lab))) lab) :
    B ^ Fintype.card β ≤
      ((Fintype.card β + 1) ^ a * a ^ (a * K)) ^ t * B ^ (2 * Fintype.card β / K)
        * (Fintype.card β + 1) ^ (B - 1) := by
  classical
  have h1 := card_served_proj ha hι h0
    (fun C (lab : β → Fin B) => GoodLab K C lab) _ t
    (fun C hC W hW => card_goodLab hK hB hC W hW) D len
    (univ.filter (fun lab : β → Fin B => Balanced n lab))
    (fun lab hlab => h lab (mem_filter.mp hlab).2)
  exact (card_balanced_ge hB hm _ (fun lab hlab => by simp [hlab])).trans
    (Nat.mul_le_mul_right _ h1)

/-- **Lemma PROJ + one HS-T round, one group, worst case.** In the regime `K ≥ 8`,
`K log a ≤ log m`, `log m ≥ 32`, `q ≤ √m`: if for every ranking of the group some run (from
the fixed start) with at most `t` operations touching the group splits it, then
`t ≥ m/(16a)`. -/
theorem MV_ranks_round_proj {K a q t : ℕ} (ha : 0 < a) (hK : 8 ≤ K) (hq : 0 < q)
    (hqm : q * q ≤ Fintype.card β)
    (hKa : (K : ℝ) * Real.logb 2 a ≤ Real.logb 2 (Fintype.card β))
    (hL : 32 ≤ Real.logb 2 (Fintype.card β : ℝ)) {ι : β → α}
    (hι : Function.Injective ι) {C₀ : Finset (Finset α)} (h0 : IsConfig K C₀)
    (D : (β ≃ Fin (Fintype.card β)) → ℕ → Finset (Finset α))
    (len : (β ≃ Fin (Fintype.card β)) → ℕ)
    (h : ∀ ρ, D ρ 0 = C₀ ∧ (∀ i < len ρ, Step K a (D ρ i) (D ρ (i + 1))) ∧
      touchCount ι (D ρ) (len ρ) ≤ t ∧ GoodRank K q (pull ι (D ρ (len ρ))) ρ) :
    Fintype.card β ≤ 16 * a * t :=
  round_arith _ a K t q ha hK hq hqm hKa hL (MV_ranks_proj ha (by omega) hι h0 D len h)

end Proj

/-! ## Corollary HOM: group-homogeneous words -/

section HOM

variable {α β γ I : Type*} [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype γ] [DecidableEq γ] [Fintype I]

/-- Every word holds keys of one group only. -/
def Homog (grp : α → γ) (C : Finset (Finset α)) : Prop :=
  ∀ b ∈ C, ∀ x ∈ b, ∀ y ∈ b, grp x = grp y

omit [Fintype γ] [Fintype β] [DecidableEq β] in
/-- With group-homogeneous words an operation of `AM(K, a)` touches at most `a` groups. -/
theorem card_touched_le {K a : ℕ} {grp : α → γ} {ι : γ → β → α}
    (hgrp : ∀ j y, grp (ι j y) = j) {C C' : Finset (Finset α)} (h : Step K a C C')
    (hhom : Homog grp C) (J : Finset γ) (hJ : ∀ j ∈ J, Touches (ι j) C C') :
    J.card ≤ a := by
  classical
  obtain ⟨hC, hC', h1, -⟩ := step_iff.mp h
  have hsub : J ⊆ (C \ C').biUnion (fun b => b.image grp) := by
    intro j hj
    obtain ⟨b, hb, y, hy⟩ := hJ j hj
    rw [mem_biUnion]
    rcases mem_union.mp hb with hb | hb
    · exact ⟨b, hb, mem_image.mpr ⟨_, hy, hgrp j y⟩⟩
    · obtain ⟨c, hc, hyc⟩ := hC.cover (ι j y)
      refine ⟨c, mem_sdiff.mpr ⟨hc, fun hcC' => ?_⟩, mem_image.mpr ⟨_, hyc, hgrp j y⟩⟩
      have hcb : c = b := hC'.eq_of_mem hcC' (mem_sdiff.mp hb).1 hyc hy
      subst hcb
      exact (mem_sdiff.mp hb).2 hc
  calc J.card ≤ _ := card_le_card hsub
    _ ≤ ∑ b ∈ C \ C', (b.image grp).card := card_biUnion_le
    _ ≤ ∑ _b ∈ C \ C', 1 := Finset.sum_le_sum (fun b hb => by
        rw [Finset.card_le_one]
        intro u hu v hv
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
        obtain ⟨y, hy, rfl⟩ := mem_image.mp hv
        exact hhom b (mem_sdiff.mp hb).1 x hx y hy)
    _ = (C \ C').card := by simp
    _ ≤ a := h1

omit [Fintype β] [DecidableEq β] in
/-- With group-homogeneous words, the numbers `T_X` of operations touching the groups `X`
sum to at most `a · T`. -/
theorem sum_touchCount_le {K a : ℕ} {grp : α → γ} {ι : γ → β → α}
    (hgrp : ∀ j y, grp (ι j y) = j) (D : ℕ → Finset (Finset α)) (T : ℕ)
    (hD : ∀ i < T, Step K a (D i) (D (i + 1))) (hhom : ∀ i < T, Homog grp (D i)) :
    ∑ j, touchCount (ι j) D T ≤ a * T := by
  classical
  induction T with
  | zero => simp [touchCount_zero]
  | succ T ih =>
    have ih' := ih (fun i hi => hD i (by omega)) (fun i hi => hhom i (by omega))
    have hstep : ∀ j, touchCount (ι j) D (T + 1)
        = touchCount (ι j) D T + if Touches (ι j) (D T) (D (T + 1)) then 1 else 0 := by
      intro j
      by_cases h : Touches (ι j) (D T) (D (T + 1))
      · rw [touchCount_succ_of_touches h]; simp only [h, ↓reduceIte]
      · rw [touchCount_succ_of_not_touches h]; simp only [h, ↓reduceIte, add_zero]
    have hc : ∑ j, (if Touches (ι j) (D T) (D (T + 1)) then 1 else 0) ≤ a := by
      rw [← Finset.card_filter]
      exact card_touched_le hgrp (hD T (by omega)) (hhom T (by omega)) _
        (fun j hj => (mem_filter.mp hj).2)
    calc ∑ j, touchCount (ι j) D (T + 1)
        = ∑ j, touchCount (ι j) D T
          + ∑ j, (if Touches (ι j) (D T) (D (T + 1)) then 1 else 0) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun j _ => hstep j)
      _ ≤ a * T + a := Nat.add_le_add ih' hc
      _ = a * (T + 1) := by ring

/-- A family of runs of `AM(K, a)`, one for each joint input `ω` (an input `ω j : I` for
every group `j`), all starting from the same configuration `C₀` (the start configuration
does not depend on the input), with group-homogeneous words. Run `ω` has `len ω`
operations and passes through the configurations `D ω 0, …, D ω (len ω)`. -/
structure GroupRuns (K a : ℕ) (grp : α → γ) (C₀ : Finset (Finset α))
    (D : (γ → I) → ℕ → Finset (Finset α)) (len : (γ → I) → ℕ) : Prop where
  start : ∀ ω, D ω 0 = C₀
  step : ∀ ω, ∀ i < len ω, Step K a (D ω i) (D ω (i + 1))
  homog : ∀ ω, ∀ i < len ω, Homog grp (D ω i)

/-- For a fixed group `j`: among all joint inputs, at most a fraction `c₀^t · M / |I|` have a
run with at most `t` operations touching group `j` (the inputs of the groups are independent:
the joint inputs are all of `γ → I`). -/
theorem card_fast_inputs {K a : ℕ} (ha : 0 < a) {grp : α → γ} {ι : γ → β → α}
    (hι : ∀ j, Function.Injective (ι j)) {C₀ : Finset (Finset α)} (h0 : IsConfig K C₀)
    (good : Finset (Finset β) → I → Prop) (M : ℕ)
    (hM : ∀ C, IsConfig K C → ∀ W : Finset I, (∀ i ∈ W, good C i) → W.card ≤ M)
    {D : (γ → I) → ℕ → Finset (Finset α)} {len : (γ → I) → ℕ}
    (hruns : GroupRuns K a grp C₀ D len)
    (hgood : ∀ ω j, good (pull (ι j) (D ω (len ω))) (ω j))
    (j : γ) (t : ℕ) (W : Finset (γ → I))
    (hW : ∀ ω ∈ W, touchCount (ι j) (D ω) (len ω) ≤ t) :
    W.card * Fintype.card I ≤
      Fintype.card (γ → I) * (((Fintype.card β + 1) ^ a * a ^ (a * K)) ^ t * M) := by
  classical
  have hfib : ∀ r : {j' // j' ≠ j} → I,
      (W.filter (fun ω => (fun j' : {j' // j' ≠ j} => ω j'.1) = r)).card
        ≤ ((Fintype.card β + 1) ^ a * a ^ (a * K)) ^ t * M := by
    intro r
    refine card_served_proj ha (hι j) h0
      (fun C (ω : γ → I) => good C (ω j) ∧ (fun j' : {j' // j' ≠ j} => ω j'.1) = r)
      M t ?_ D len _ ?_
    · intro C hC W' hW'
      have hinj : Set.InjOn (fun ω : γ → I => ω j) (W' : Set (γ → I)) := by
        intro ω hω ω' hω' hj
        funext j'
        by_cases hjj : j' = j
        · subst hjj; exact hj
        · have h1 := (hW' ω (mem_coe.mp hω)).2
          have h2 := (hW' ω' (mem_coe.mp hω')).2
          exact congrFun (h1.trans h2.symm) ⟨j', hjj⟩
      rw [← Finset.card_image_of_injOn hinj]
      refine hM C hC _ ?_
      intro i hi
      obtain ⟨ω, hω, rfl⟩ := mem_image.mp hi
      exact (hW' ω hω).1
    · intro ω hω
      rw [mem_filter] at hω
      exact ⟨hruns.start ω, hruns.step ω, hW ω hω.1, hgood ω j, hω.2⟩
  have hsub : W ⊆ (univ : Finset ({j' // j' ≠ j} → I)).biUnion
      (fun r => W.filter (fun ω => (fun j' : {j' // j' ≠ j} => ω j'.1) = r)) := by
    intro ω hω
    rw [mem_biUnion]
    exact ⟨_, mem_univ _, mem_filter.mpr ⟨hω, rfl⟩⟩
  have hW1 : W.card ≤ Fintype.card ({j' // j' ≠ j} → I)
      * (((Fintype.card β + 1) ^ a * a ^ (a * K)) ^ t * M) := by
    calc W.card ≤ _ := card_le_card hsub
      _ ≤ ∑ r : {j' // j' ≠ j} → I,
            (W.filter (fun ω => (fun j' : {j' // j' ≠ j} => ω j'.1) = r)).card :=
          card_biUnion_le
      _ ≤ ∑ _r : {j' // j' ≠ j} → I, ((Fintype.card β + 1) ^ a * a ^ (a * K)) ^ t * M :=
          Finset.sum_le_sum (fun r _ => hfib r)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hcard : Fintype.card (γ → I)
      = Fintype.card I * Fintype.card ({j' // j' ≠ j} → I) := by
    rw [Fintype.card_congr (Equiv.funSplitAt j I), Fintype.card_prod]
  rw [hcard]
  calc W.card * Fintype.card I
      ≤ (Fintype.card ({j' // j' ≠ j} → I)
          * (((Fintype.card β + 1) ^ a * a ^ (a * K)) ^ t * M)) * Fintype.card I :=
        Nat.mul_le_mul_right _ hW1
    _ = Fintype.card I * Fintype.card ({j' // j' ≠ j} → I)
          * (((Fintype.card β + 1) ^ a * a ^ (a * K)) ^ t * M) := by ring

theorem tail_sum_le {Ω : Type*} (U : Finset Ω) (f : Ω → ℕ) (t : ℕ) :
    ∑ s ∈ range t, (U.filter (fun ω => s < f ω)).card ≤ ∑ ω ∈ U, f ω := by
  calc ∑ s ∈ range t, (U.filter (fun ω => s < f ω)).card
      = ∑ s ∈ range t, ∑ ω ∈ U, (if s < f ω then 1 else 0) := by
        simp only [Finset.card_filter]
    _ = ∑ ω ∈ U, ∑ s ∈ range t, (if s < f ω then 1 else 0) := Finset.sum_comm
    _ = ∑ ω ∈ U, ((range t).filter (fun s => s < f ω)).card := by
        simp only [Finset.card_filter]
    _ ≤ ∑ ω ∈ U, f ω := Finset.sum_le_sum (fun ω _ => by
        calc ((range t).filter (fun s => s < f ω)).card
            ≤ (range (f ω)).card := card_le_card (fun s hs => by
              rw [mem_filter] at hs; exact mem_range.mpr hs.2)
          _ = f ω := card_range _)

/-- Averaging: from the tail bounds for each group to a bound on the total length. -/
theorem avg_abstract {Ω γ : Type*} [Fintype Ω] [Fintype γ] (f : γ → Ω → ℕ) (len : Ω → ℕ)
    (a Ic M c t : ℕ) (h1 : ∀ ω, ∑ j, f j ω ≤ a * len ω)
    (h3 : ∀ j s, Fintype.card Ω * Ic ≤
      (univ.filter (fun ω => s < f j ω)).card * Ic + Fintype.card Ω * (c ^ s * M)) :
    Fintype.card γ * t * Fintype.card Ω * Ic ≤
      a * Ic * ∑ ω, len ω + Fintype.card γ * Fintype.card Ω * M * ∑ s ∈ range t, c ^ s := by
  have h2 : ∀ j, t * Fintype.card Ω * Ic ≤
      Ic * ∑ ω, f j ω + Fintype.card Ω * M * ∑ s ∈ range t, c ^ s := by
    intro j
    have hsum : ∑ _s ∈ range t, (Fintype.card Ω * Ic) ≤ ∑ s ∈ range t,
        ((univ.filter (fun ω => s < f j ω)).card * Ic + Fintype.card Ω * (c ^ s * M)) :=
      Finset.sum_le_sum (fun s _ => h3 j s)
    have eL : ∑ _s ∈ range t, (Fintype.card Ω * Ic) = t * (Fintype.card Ω * Ic) := by
      rw [Finset.sum_const, card_range, smul_eq_mul]
    have eR : ∑ s ∈ range t,
        ((univ.filter (fun ω => s < f j ω)).card * Ic + Fintype.card Ω * (c ^ s * M))
        = (∑ s ∈ range t, (univ.filter (fun ω => s < f j ω)).card) * Ic
          + Fintype.card Ω * M * ∑ s ∈ range t, c ^ s := by
      rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl (fun s _ => by ring)
    rw [eL, eR] at hsum
    have htail := tail_sum_le (univ : Finset Ω) (f j) t
    calc t * Fintype.card Ω * Ic = t * (Fintype.card Ω * Ic) := by ring
      _ ≤ (∑ s ∈ range t, (univ.filter (fun ω => s < f j ω)).card) * Ic
            + Fintype.card Ω * M * ∑ s ∈ range t, c ^ s := hsum
      _ ≤ (∑ ω, f j ω) * Ic + Fintype.card Ω * M * ∑ s ∈ range t, c ^ s :=
          Nat.add_le_add_right (Nat.mul_le_mul_right _ htail) _
      _ = Ic * ∑ ω, f j ω + Fintype.card Ω * M * ∑ s ∈ range t, c ^ s := by ring
  obtain ⟨X, hX⟩ : ∃ X, X = Fintype.card Ω * M * ∑ s ∈ range t, c ^ s := ⟨_, rfl⟩
  rw [← hX] at h2
  have hsumj : ∑ _j : γ, (t * Fintype.card Ω * Ic) ≤ ∑ j : γ, (Ic * ∑ ω, f j ω + X) :=
    Finset.sum_le_sum (fun j _ => h2 j)
  have eL : ∑ _j : γ, (t * Fintype.card Ω * Ic)
      = Fintype.card γ * (t * Fintype.card Ω * Ic) := by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have eR : ∑ j : γ, (Ic * ∑ ω, f j ω + X)
      = Ic * ∑ j : γ, ∑ ω, f j ω + Fintype.card γ * X := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      smul_eq_mul]
  rw [eL, eR] at hsumj
  have hswap : ∑ j : γ, ∑ ω, f j ω ≤ a * ∑ ω, len ω := by
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_le_sum (fun ω _ => h1 ω)
  calc Fintype.card γ * t * Fintype.card Ω * Ic
      = Fintype.card γ * (t * Fintype.card Ω * Ic) := by ring
    _ ≤ Ic * ∑ j : γ, ∑ ω, f j ω + Fintype.card γ * X := hsumj
    _ ≤ Ic * (a * ∑ ω, len ω) + Fintype.card γ * X :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ hswap) _
    _ = a * Ic * ∑ ω, len ω
          + Fintype.card γ * Fintype.card Ω * M * ∑ s ∈ range t, c ^ s := by
        rw [hX]; ring

/-- **Corollary HOM, averaged counting form.** The keys `α` are partitioned into groups
(`grp`), group `j` being a copy `ι j` of `β`. The joint inputs are all `ω : γ → I` (one input
per group, independent). For every joint input there is a run of `len ω` operations from the
fixed start `C₀` with group-homogeneous words, whose final configuration restricted to each
group `j` is good for `ω j`. If every configuration of a group is good for at most `M`
inputs, then for every `t`:
`|γ| · t · |Ω| · |I| ≤ a · |I| · Σ_ω len ω + |γ| · |Ω| · M · Σ_{s<t} c₀^s`,
i.e. `a · E[len] ≥ |γ| · (t - (M/|I|) Σ_{s<t} c₀^s)`. -/
theorem HOM_avg {K a : ℕ} (ha : 0 < a) {grp : α → γ} {ι : γ → β → α}
    (hι : ∀ j, Function.Injective (ι j)) (hgrp : ∀ j y, grp (ι j y) = j)
    {C₀ : Finset (Finset α)} (h0 : IsConfig K C₀)
    (good : Finset (Finset β) → I → Prop) (M : ℕ)
    (hM : ∀ C, IsConfig K C → ∀ W : Finset I, (∀ i ∈ W, good C i) → W.card ≤ M)
    {D : (γ → I) → ℕ → Finset (Finset α)} {len : (γ → I) → ℕ}
    (hruns : GroupRuns K a grp C₀ D len)
    (hgood : ∀ ω j, good (pull (ι j) (D ω (len ω))) (ω j)) (t : ℕ) :
    Fintype.card γ * t * Fintype.card (γ → I) * Fintype.card I ≤
      a * Fintype.card I * ∑ ω, len ω
        + Fintype.card γ * Fintype.card (γ → I) * M
          * ∑ s ∈ range t, ((Fintype.card β + 1) ^ a * a ^ (a * K)) ^ s := by
  refine avg_abstract (fun j ω => touchCount (ι j) (D ω) (len ω)) len a (Fintype.card I) M _ t
    (fun ω => sum_touchCount_le hgrp (D ω) (len ω) (hruns.step ω) (hruns.homog ω)) ?_
  intro j s
  have hc := card_fast_inputs ha hι h0 good M hM hruns hgood j s
    (univ.filter (fun ω : γ → I => ¬ s < touchCount (ι j) (D ω) (len ω)))
    (fun ω hω => not_lt.mp (mem_filter.mp hω).2)
  have hsplit := Finset.card_filter_add_card_filter_not (s := (univ : Finset (γ → I)))
    (fun ω : γ → I => s < touchCount (ι j) (D ω) (len ω))
  rw [Finset.card_univ] at hsplit
  calc Fintype.card (γ → I) * Fintype.card I
      = ((univ.filter (fun ω : γ → I => s < touchCount (ι j) (D ω) (len ω))).card
          + (univ.filter (fun ω : γ → I => ¬ s < touchCount (ι j) (D ω) (len ω))).card)
          * Fintype.card I := by rw [hsplit]
    _ = (univ.filter (fun ω : γ → I => s < touchCount (ι j) (D ω) (len ω))).card
          * Fintype.card I
        + (univ.filter (fun ω : γ → I => ¬ s < touchCount (ι j) (D ω) (len ω))).card
          * Fintype.card I := Nat.add_mul _ _ _
    _ ≤ _ := Nat.add_le_add_left hc _

theorem geom_le {c : ℕ} (hc : 2 ≤ c) (t : ℕ) : ∑ s ∈ range t, c ^ s ≤ c ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, pow_succ]
    calc ∑ s ∈ range t, c ^ s + c ^ t ≤ c ^ t + c ^ t := Nat.add_le_add_right ih _
      _ = c ^ t * 2 := by ring
      _ ≤ c ^ t * c := Nat.mul_le_mul_left _ hc

theorem final_arith (g W m a t F S M G : ℕ) (hF : 0 < F)
    (hA : g * t * W * F ≤ a * F * S + g * W * M * G) (hMG : M * G ≤ F)
    (ht : m ≤ 16 * a * t + 16 * a) :
    g * W * m ≤ 16 * a * a * S + 32 * a * g * W := by
  have h1 : g * t * W * F ≤ (a * S + g * W) * F := by
    calc g * t * W * F ≤ a * F * S + g * W * M * G := hA
      _ = a * S * F + g * W * (M * G) := by ring
      _ ≤ a * S * F + g * W * F := Nat.add_le_add_left (Nat.mul_le_mul_left _ hMG) _
      _ = (a * S + g * W) * F := by ring
  have h2 : g * t * W ≤ a * S + g * W := Nat.le_of_mul_le_mul_right h1 hF
  calc g * W * m ≤ g * W * (16 * a * t + 16 * a) := Nat.mul_le_mul_left _ ht
    _ = 16 * a * (g * t * W) + 16 * a * g * W := by ring
    _ ≤ 16 * a * (a * S + g * W) + 16 * a * g * W :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ h2) _
    _ = 16 * a * a * S + 32 * a * g * W := by ring

/-- **Corollary HOM (a): one HS-T round, in expectation.** `|γ|` groups of `m = |β|` keys;
the joint inputs are all tuples of within-group rankings (independent, uniform); for every
joint input a run of `len ω` operations of `AM(K, a)` from the fixed start `C₀`, with
group-homogeneous words, splits every group into rank intervals of at most `q ≤ √m` keys with
at most `2m/K` words per group. In the regime `K ≥ 8`, `K log a ≤ log m`, `log m ≥ 32`:
`16 a² · Σ_ω len ω + 32 a · |γ| · |Ω| ≥ |γ| · |Ω| · m`, i.e. the expected number of
operations per key is at least `1/(16 a²) - 2/(a m)`. -/
theorem HOM_round {K a q : ℕ} (ha : 0 < a) (hK : 8 ≤ K) (hq : 0 < q)
    (hqm : q * q ≤ Fintype.card β)
    (hKa : (K : ℝ) * Real.logb 2 a ≤ Real.logb 2 (Fintype.card β))
    (hL : 32 ≤ Real.logb 2 (Fintype.card β : ℝ))
    {grp : α → γ} {ι : γ → β → α}
    (hι : ∀ j, Function.Injective (ι j)) (hgrp : ∀ j y, grp (ι j y) = j)
    {C₀ : Finset (Finset α)} (h0 : IsConfig K C₀)
    {D : (γ → (β ≃ Fin (Fintype.card β))) → ℕ → Finset (Finset α)}
    {len : (γ → (β ≃ Fin (Fintype.card β))) → ℕ}
    (hruns : GroupRuns K a grp C₀ D len)
    (hgood : ∀ ω j, GoodRank K q (pull (ι j) (D ω (len ω))) (ω j)) :
    Fintype.card γ * Fintype.card (γ → (β ≃ Fin (Fintype.card β))) * Fintype.card β
      ≤ 16 * a * a * ∑ ω, len ω
        + 32 * a * Fintype.card γ * Fintype.card (γ → (β ≃ Fin (Fintype.card β))) := by
  have hm : 0 < Fintype.card β := lt_of_lt_of_le (Nat.mul_pos hq hq) hqm
  obtain ⟨t, ht1, ht2⟩ : ∃ t, 16 * a * t < Fintype.card β ∧
      Fintype.card β ≤ 16 * a * t + 16 * a := by
    refine ⟨(Fintype.card β - 1) / (16 * a), ?_, ?_⟩
    · have hdiv := Nat.mul_div_le (Fintype.card β - 1) (16 * a)
      omega
    · have hdiv := Nat.lt_mul_div_succ (Fintype.card β - 1) (show 0 < 16 * a by omega)
      rw [Nat.mul_add, Nat.mul_one] at hdiv
      omega
  have hlt : ((Fintype.card β + 1) ^ a * a ^ (a * K)) ^ t *
      ((2 * Fintype.card β / K) ^ (2 * Fintype.card β / K) * q ^ Fintype.card β)
      < (Fintype.card β).factorial := by
    by_contra hcon
    have hr := round_arith (Fintype.card β) a K t q ha hK hq hqm hKa hL (not_lt.mp hcon)
    omega
  have hc0 : 2 ≤ (Fintype.card β + 1) ^ a * a ^ (a * K) := by
    have h1 : Fintype.card β + 1 ≤ (Fintype.card β + 1) ^ a :=
      Nat.le_self_pow (by omega) _
    have h2 : 1 ≤ a ^ (a * K) := Nat.one_le_pow _ _ ha
    calc 2 ≤ Fintype.card β + 1 := by omega
      _ ≤ (Fintype.card β + 1) ^ a := h1
      _ = (Fintype.card β + 1) ^ a * 1 := (Nat.mul_one _).symm
      _ ≤ (Fintype.card β + 1) ^ a * a ^ (a * K) := Nat.mul_le_mul_left _ h2
  have hgeom := geom_le hc0 t
  have hMG : ((2 * Fintype.card β / K) ^ (2 * Fintype.card β / K) * q ^ Fintype.card β)
      * ∑ s ∈ range t, ((Fintype.card β + 1) ^ a * a ^ (a * K)) ^ s
      ≤ (Fintype.card β).factorial := by
    calc ((2 * Fintype.card β / K) ^ (2 * Fintype.card β / K) * q ^ Fintype.card β)
          * ∑ s ∈ range t, ((Fintype.card β + 1) ^ a * a ^ (a * K)) ^ s
        ≤ ((2 * Fintype.card β / K) ^ (2 * Fintype.card β / K) * q ^ Fintype.card β)
          * ((Fintype.card β + 1) ^ a * a ^ (a * K)) ^ t := Nat.mul_le_mul_left _ hgeom
      _ = ((Fintype.card β + 1) ^ a * a ^ (a * K)) ^ t *
          ((2 * Fintype.card β / K) ^ (2 * Fintype.card β / K) * q ^ Fintype.card β) :=
          Nat.mul_comm _ _
      _ ≤ (Fintype.card β).factorial := hlt.le
  have hA := HOM_avg ha hι hgrp h0
    (fun C (ρ : β ≃ Fin (Fintype.card β)) => GoodRank K q C ρ) _
    (fun C hC W hW => card_goodRank (by omega) hC W hW) hruns hgood t
  rw [Fintype.card_equiv (Fintype.equivFin β)] at hA
  exact final_arith _ _ _ a t _ _ _ _ (Nat.factorial_pos _) hA hMG ht2

open Classical in
/-- The balanced labellings (as a type of inputs) are at least a `(m+1)^-(B-1)` fraction of
all labellings. -/
theorem card_balanced_subtype_ge {B n : ℕ} (hB : 0 < B) (hm : Fintype.card β = n * B) :
    B ^ Fintype.card β ≤
      Fintype.card {lab : β → Fin B // Balanced n lab} * (Fintype.card β + 1) ^ (B - 1) := by
  rw [Fintype.card_subtype]
  exact card_balanced_ge hB hm _ (fun lab hlab => by simp [hlab])

open Classical in
/-- **Corollary HOM (b): one band level, averaged counting form.** Every group (unit) of
`m = n·B` keys is split into its `B` sub-units (a balanced labelling) with label-constant
words, at most `2m/K` per group. With `I` the balanced labellings (`|I| ≥ B^m/(m+1)^(B-1)`
by `card_balanced_subtype_ge`), for every `t`:
`|γ| · t · |Ω| · |I| ≤ a · |I| · Σ_ω len ω + |γ| · |Ω| · B^(2m/K) · Σ_{s<t} c₀^s`. -/
theorem HOM_level {B K a n : ℕ} (ha : 0 < a) (hK : 0 < K) (hB : 0 < B)
    {grp : α → γ} {ι : γ → β → α}
    (hι : ∀ j, Function.Injective (ι j)) (hgrp : ∀ j y, grp (ι j y) = j)
    {C₀ : Finset (Finset α)} (h0 : IsConfig K C₀)
    {D : (γ → {lab : β → Fin B // Balanced n lab}) → ℕ → Finset (Finset α)}
    {len : (γ → {lab : β → Fin B // Balanced n lab}) → ℕ}
    (hruns : GroupRuns K a grp C₀ D len)
    (hgood : ∀ ω j, GoodLab K (pull (ι j) (D ω (len ω))) (ω j).1) (t : ℕ) :
    Fintype.card γ * t * Fintype.card (γ → {lab : β → Fin B // Balanced n lab})
        * Fintype.card {lab : β → Fin B // Balanced n lab} ≤
      a * Fintype.card {lab : β → Fin B // Balanced n lab} * ∑ ω, len ω
        + Fintype.card γ * Fintype.card (γ → {lab : β → Fin B // Balanced n lab})
          * B ^ (2 * Fintype.card β / K)
          * ∑ s ∈ range t, ((Fintype.card β + 1) ^ a * a ^ (a * K)) ^ s := by
  refine HOM_avg ha hι hgrp h0
    (fun C (lab : {lab : β → Fin B // Balanced n lab}) => GoodLab K C lab.1) _ ?_
    hruns hgood t
  intro C hC W hW
  rw [← Finset.card_image_of_injective W Subtype.val_injective]
  exact card_goodLab hK hB hC _ (fun lab hlab => by
    obtain ⟨l', hl', rfl⟩ := mem_image.mp hlab
    exact hW l' hl')

end HOM

/-! ## Axiom check -/

#print axioms card_successors
#print axioms card_reach
#print axioms MV_labels
#print axioms MV_labels_log
#print axioms MV_labels_log_claim
#print axioms MV_ranks
#print axioms MV_level_log
#print axioms MV_ranks_log
#print axioms MV_ranks_log_claim
#print axioms MV_ranks_sqrt
#print axioms MV_ranks_round
#print axioms Step.pull
#print axioms pull_eq_of_not_touches
#print axioms reach_pull
#print axioms MV_ranks_proj
#print axioms MV_labels_proj
#print axioms MV_ranks_round_proj
#print axioms sum_touchCount_le
#print axioms HOM_avg
#print axioms HOM_round
#print axioms card_balanced_subtype_ge
#print axioms HOM_level

end V65MVHOM
