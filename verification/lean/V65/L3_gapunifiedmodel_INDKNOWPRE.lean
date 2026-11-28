import Mathlib.Algebra.Group.End
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Fold
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.PSeries

/-!
# Claim IND-KNOW-PRE (v65, explorer "gap_unified_model"), deterministic core

The claim has four parts.  All of them are statements about the restricted model U of
the note; nothing here is a word-RAM statement.

* **Lemma KNOW** (label-driven algorithms satisfy IND).  The input order is a bijection
  `π : α ≃ β` (atoms `α`, keys `β`), uniformly random.  `V` is a set of keys (a unit).
  If the history before a stage on `V` is a function of the classes `c (π atom)` for a
  classification `c` that is constant on `V`, and of `π` outside `π⁻¹(V)` (which includes the
  set `π⁻¹(V)` itself), then given the history the placement of `V`'s keys is a uniformly
  random bijection.  The probabilistic statement is formalized as the counting statements it
  rests on (`π` is uniform, so probabilities are ratios of cardinalities):
  `know_invariant`, `KNOW_class_card`, `KNOW_fiber_card`, `KNOW_cond_prob`,
  `KNOW_placement_count`.
* **Membership** (BD, TBT, TB, PD "by inspection").  The inspection itself is not formal.
  What is formalized is what the inspection reduces to: class labels, the data outside
  `π⁻¹(V)` and folds (OR-folds) over buckets that contain all of `V`'s atoms or none of them
  are invariant, and a machine that is driven by such data only has all its memory states
  invariant (`labelDriven_know`, `bucket_image_invariant`, `bucket_fold_invariant`,
  `truncated_history_know`).
* **Strategy PRE** (IND cannot be dropped).  In the LANE(K) cell model, one step per atom
  moves every atom to the cell of its final unit (`PRE_first_stage`); afterwards the end
  condition (R1) of every later stage already holds, so every later stage takes 0 steps
  (`PRE_later_stage_R1`, `PRE_total`), while the "sum of per-stage bounds"
  `(n/4) ∑_s 1/(s+2)` is unbounded (`additive_sum_exceeds`).  The arrangement PRE leaves
  behind reveals a classification that is not constant on `V`; then the conclusion of KNOW
  fails (`PRE_violates_IND`, `PRE_fiber_card_lt`, `PRE_cond_prob_zero`).
* **Toy** (N = 8 atoms, K = 2, two binary levels; an illustration, not an instance of U).
  The enumeration is re-done by kernel evaluation: `D1 = 8/7`, `D2 = 4/3`, `J = 244/105`,
  `I = 52/21`, `J < D1 + D2`, `I = D1 + D2` (`Toy.toy_N8`), for the true step distances
  (`Toy.IsDist`, `Toy.toy_dist_exists`).  N = 12 is not formalized.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace V65.INDKNOW

open Finset

/-! ## 1. Lemma KNOW -/

section Know

variable {α β γ δ : Type*}

/-- `π'` differs from `π` at most in the placement of the keys of `V`:
every atom whose key is outside `V` has the same key under `π'`. -/
def AgreeOutside (V : Set β) (π π' : α ≃ β) : Prop :=
  ∀ a, π a ∉ V → π' a = π a

/-- If `π'` agrees with `π` outside `V`, the atoms of `V` are the same set: `π'⁻¹(V) = π⁻¹(V)`. -/
lemma AgreeOutside.mem_iff {V : Set β} {π π' : α ≃ β} (h : AgreeOutside V π π') (a : α) :
    π' a ∈ V ↔ π a ∈ V := by
  constructor
  · intro h'
    by_contra hn
    rw [h a hn] at h'
    exact hn h'
  · intro hV
    by_contra hn
    have h1 : π (π.symm (π' a)) ∉ V := by simpa using hn
    have h2 := h _ h1
    rw [Equiv.apply_symm_apply] at h2
    have h3 : π.symm (π' a) = a := π'.injective h2
    rw [← h3, Equiv.apply_symm_apply] at hV
    exact hn hV

lemma AgreeOutside.refl (V : Set β) (π : α ≃ β) : AgreeOutside V π π := fun _ _ => rfl

lemma AgreeOutside.symm {V : Set β} {π π' : α ≃ β} (h : AgreeOutside V π π') :
    AgreeOutside V π' π := by
  intro a ha
  have : π a ∉ V := fun h' => ha ((h.mem_iff a).2 h')
  exact (h a this).symm

lemma AgreeOutside.trans {V : Set β} {π π' π'' : α ≃ β} (h : AgreeOutside V π π')
    (h' : AgreeOutside V π' π'') : AgreeOutside V π π'' := by
  intro a ha
  have : π' a ∉ V := fun hh => ha ((h.mem_iff a).1 hh)
  rw [h' a this, h a ha]

open Classical in
/-- The data "`π⁻¹(V)` and `π` outside `π⁻¹(V)`": `none` on the atoms of `V`,
the key itself elsewhere. -/
noncomputable def outside (V : Set β) (π : α ≃ β) : α → Option β :=
  fun a => if π a ∈ V then none else some (π a)

lemma outside_of_mem {V : Set β} {π : α ≃ β} {a : α} (h : π a ∈ V) : outside V π a = none := by
  simp [outside, h]

lemma outside_of_not_mem {V : Set β} {π : α ≃ β} {a : α} (h : π a ∉ V) :
    outside V π a = some (π a) := by
  simp [outside, h]

lemma outside_eq_iff {V : Set β} {π π' : α ≃ β} :
    outside V π = outside V π' ↔ AgreeOutside V π π' := by
  constructor
  · intro h a ha
    have h1 := congrFun h a
    rw [outside_of_not_mem ha] at h1
    by_cases h2 : π' a ∈ V
    · rw [outside_of_mem h2] at h1
      exact absurd h1 (by simp)
    · rw [outside_of_not_mem h2] at h1
      exact (Option.some.inj h1).symm
  · intro h
    funext a
    by_cases ha : π a ∈ V
    · rw [outside_of_mem ha, outside_of_mem ((h.mem_iff a).2 ha)]
    · rw [outside_of_not_mem ha, outside_of_not_mem (fun h' => ha ((h.mem_iff a).1 h')), h a ha]

/-- The knowledge hypothesis in its invariant form: the history `H` takes the same value
on any two input orders that differ only in the placement of `V`'s keys. -/
def SetKnow (V : Set β) (H : (α ≃ β) → γ) : Prop :=
  ∀ π π', AgreeOutside V π π' → H π = H π'

/-- `SetKnow` says exactly: `H` is a function of (`π⁻¹(V)`, `π` outside `π⁻¹(V)`). -/
theorem setKnow_iff_factors (V : Set β) (H : (α ≃ β) → γ) :
    SetKnow V H ↔ Function.FactorsThrough H (outside V) := by
  constructor
  · intro h π π' e
    exact h π π' (outside_eq_iff.1 e)
  · intro h π π' e
    exact h (outside_eq_iff.2 e)

theorem setKnow_iff_exists [Nonempty γ] (V : Set β) (H : (α ≃ β) → γ) :
    SetKnow V H ↔ ∃ F : (α → Option β) → γ, H = F ∘ outside V := by
  rw [setKnow_iff_factors, Function.factorsThrough_iff]

/-- A classification that is constant on `V` gives the same class map `atom ↦ c (π atom)`
for two input orders that differ only in the placement of `V`'s keys. -/
theorem label_invariant {V : Set β} (c : β → δ) (hc : ∀ b ∈ V, ∀ b' ∈ V, c b = c b')
    {π π' : α ≃ β} (h : AgreeOutside V π π') : c ∘ π = c ∘ π' := by
  funext a
  by_cases ha : π a ∈ V
  · exact hc _ ha _ ((h.mem_iff a).2 ha)
  · simp only [Function.comp_apply]
    rw [h a ha]

/-- **Lemma KNOW, hypothesis reduction.**  A history that is a function of the class map
`atom ↦ c (π atom)` (with `c` constant on `V`) and of `π` outside `π⁻¹(V)` satisfies `SetKnow`. -/
theorem labelKnow_setKnow {V : Set β} (c : β → δ) (hc : ∀ b ∈ V, ∀ b' ∈ V, c b = c b')
    (H : (α ≃ β) → γ) (F : (α → δ) → (α → Option β) → γ)
    (hH : ∀ π, H π = F (c ∘ π) (outside V π)) : SetKnow V H := by
  intro π π' h
  rw [hH, hH, label_invariant c hc h, outside_eq_iff.2 h]

/-- Re-placing `V`'s keys by a permutation `σ` of the keys that fixes every key outside `V`
gives an input order that agrees with the old one outside `V`. -/
theorem agreeOutside_trans_perm {V : Set β} (π : α ≃ β) (σ : Equiv.Perm β)
    (hσ : ∀ b, b ∉ V → σ b = b) : AgreeOutside V π (π.trans σ) := by
  intro a ha
  simp [hσ _ ha]

/-- **Lemma KNOW, the symmetry step of the note.**  For a permutation `σ` of `V`
(a permutation of the keys fixing every key outside `V`), replacing `π` by `σ ∘ π`
leaves the history unchanged. -/
theorem know_invariant {V : Set β} (c : β → δ) (hc : ∀ b ∈ V, ∀ b' ∈ V, c b = c b')
    (H : (α ≃ β) → γ) (F : (α → δ) → (α → Option β) → γ)
    (hH : ∀ π, H π = F (c ∘ π) (outside V π))
    (σ : Equiv.Perm β) (hσ : ∀ b, b ∉ V → σ b = b) (π : α ≃ β) :
    H (π.trans σ) = H π :=
  (labelKnow_setKnow c hc H F hH π _ (agreeOutside_trans_perm π σ hσ)).symm

/-- The history "start time `a` and the memory states `M t` at all times `t ≤ a`":
it satisfies `SetKnow` as soon as the start time does and the memory states up to the start
time do. -/
theorem truncated_history_know {V : Set β} (a : (α ≃ β) → ℕ) (M : ℕ → (α ≃ β) → γ)
    (ha : SetKnow V a)
    (hM : ∀ π π', AgreeOutside V π π' → ∀ t, t ≤ a π → M t π = M t π') :
    SetKnow V (fun π => (a π, fun t => if t ≤ a π then some (M t π) else none)) := by
  intro π π' h
  have e := ha π π' h
  refine Prod.ext e ?_
  funext t
  show (if t ≤ a π then some (M t π) else none) = (if t ≤ a π' then some (M t π') else none)
  rw [← e]
  by_cases ht : t ≤ a π
  · simp [ht, hM π π' h t ht]
  · simp [ht]

/-! ### Counting form of the conclusion (`π` uniform on a finite set of input orders) -/

section Counting

open Classical

variable [Fintype α] [Fintype β]

/-- The set of input orders that differ from `π₀` only in the placement of `V`'s keys is
in bijection with the permutations of `V`: it has exactly `|V|!` elements. -/
theorem KNOW_class_card (V : Finset β) (π₀ : α ≃ β) :
    (univ.filter fun π : α ≃ β => AgreeOutside (V : Set β) π₀ π).card = V.card.factorial := by
  have key : (univ : Finset (Equiv.Perm {b // b ∈ V})).card
      = (univ.filter fun π : α ≃ β => AgreeOutside (V : Set β) π₀ π).card := by
    refine Finset.card_bij (fun σ _ => π₀.trans (Equiv.Perm.ofSubtype σ)) ?_ ?_ ?_
    · intro σ _
      simp only [mem_filter, mem_univ, true_and]
      refine agreeOutside_trans_perm π₀ _ ?_
      intro b hb
      exact Equiv.Perm.ofSubtype_apply_of_not_mem σ (by simpa using hb)
    · intro σ _ σ' _ e
      apply Equiv.Perm.ofSubtype_injective
      ext b
      have := congrArg (fun f : α ≃ β => f (π₀.symm b)) e
      simpa using this
    · intro π hπ
      simp only [mem_filter, mem_univ, true_and] at hπ
      -- the permutation `π ∘ π₀⁻¹` of the keys fixes every key outside `V`
      have hfix : ∀ b, b ∉ V → (π₀.symm.trans π) b = b := by
        intro b hb
        have h1 : π₀ (π₀.symm b) ∉ (V : Set β) := by simpa using hb
        have h2 := hπ _ h1
        simpa using h2
      have h₂ : ∀ b, (π₀.symm.trans π) b ≠ b → b ∈ V := by
        intro b hb
        by_contra hn
        exact hb (hfix b hn)
      have h₁ : ∀ b, (π₀.symm.trans π) b ∈ V ↔ b ∈ V := by
        intro b
        constructor
        · intro hb
          by_contra hn
          rw [hfix b hn] at hb
          exact hn hb
        · intro hb
          by_contra hn
          have h3 := hfix _ hn
          have h4 : (π₀.symm.trans π) b = b := (π₀.symm.trans π).injective h3
          rw [h4] at hn
          exact hn hb
      refine ⟨Equiv.Perm.subtypePerm (π₀.symm.trans π) h₁, mem_univ _, ?_⟩
      rw [Equiv.Perm.ofSubtype_subtypePerm h₁ h₂]
      ext a
      simp
  rw [← key, Finset.card_univ, Fintype.card_perm, Fintype.card_coe]

/-- **Lemma KNOW, counting form 1.**  Under the knowledge hypothesis, every one of the `|V|!`
placements of `V`'s keys that is consistent with the data outside `V` is consistent with the
history as well. -/
theorem KNOW_fiber_card (V : Finset β) (H : (α ≃ β) → γ) (hH : SetKnow (V : Set β) H)
    (π₀ : α ≃ β) :
    (univ.filter fun π : α ≃ β => H π = H π₀ ∧ AgreeOutside (V : Set β) π₀ π).card
      = V.card.factorial := by
  rw [← KNOW_class_card V π₀]
  congr 1
  ext π
  simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
  intro h
  exact (hH π₀ π h).symm

/-- **Lemma KNOW, counting form 2 (the conditional law is uniform).**  Given the history
`H π = H π₀` and the data outside `V` (the set `π⁻¹(V)` and `π` outside it), every placement
`π₁` of `V`'s keys has conditional probability exactly `1 / |V|!`:
`#{π = π₁, history, outside data} * |V|! = #{history, outside data}`. -/
theorem KNOW_cond_prob (V : Finset β) (H : (α ≃ β) → γ) (hH : SetKnow (V : Set β) H)
    (π₀ π₁ : α ≃ β) (h₁ : AgreeOutside (V : Set β) π₀ π₁) :
    (univ.filter fun π : α ≃ β =>
        (H π = H π₀ ∧ AgreeOutside (V : Set β) π₀ π) ∧ π = π₁).card * V.card.factorial
      = (univ.filter fun π : α ≃ β => H π = H π₀ ∧ AgreeOutside (V : Set β) π₀ π).card := by
  rw [KNOW_fiber_card V H hH π₀]
  have : (univ.filter fun π : α ≃ β =>
        (H π = H π₀ ∧ AgreeOutside (V : Set β) π₀ π) ∧ π = π₁) = {π₁} := by
    ext π
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · exact fun h => h.2
    · rintro rfl
      exact ⟨⟨(hH π₀ π h₁).symm, h₁⟩, rfl⟩
  rw [this, card_singleton, one_mul]

private lemma placement_count_le (V : Finset β) (H : (α ≃ β) → γ) (hH : SetKnow (V : Set β) H)
    (h : γ) (S : Finset α) (f g : {a // a ∈ S} ≃ {b // b ∈ V}) :
    (univ.filter fun π : α ≃ β => H π = h ∧ ∀ a : {a // a ∈ S}, π a = f a).card
      ≤ (univ.filter fun π : α ≃ β => H π = h ∧ ∀ a : {a // a ∈ S}, π a = g a).card := by
  -- the permutation of the keys that is `g ∘ f⁻¹` on `V` and the identity elsewhere
  let σ : Equiv.Perm β := Equiv.Perm.ofSubtype (f.symm.trans g)
  have hσ : ∀ b, b ∉ (V : Set β) → σ b = b := by
    intro b hb
    exact Equiv.Perm.ofSubtype_apply_of_not_mem _ (by simpa using hb)
  refine Finset.card_le_card_of_injOn (fun π => π.trans σ) ?_ ?_
  · intro π hπ
    rw [mem_coe, mem_filter] at hπ ⊢
    refine ⟨mem_univ _, ?_⟩
    replace hπ := hπ.2
    refine ⟨?_, ?_⟩
    · rw [← hπ.1]
      exact (hH π _ (agreeOutside_trans_perm π σ hσ)).symm
    · intro a
      show σ (π a) = g a
      rw [hπ.2 a]
      show Equiv.Perm.ofSubtype (f.symm.trans g) (f a : β) = g a
      rw [Equiv.Perm.ofSubtype_apply_coe]
      simp
  · intro π _ π' _ e
    ext a
    have := congrArg (fun p : α ≃ β => p a) e
    simpa using this

/-- **Lemma KNOW, counting form 3 (the placement is a uniformly random bijection).**
Let `S` be a set of atoms and `f, g : S → V` two bijections (two placements of `V`'s keys on
the atoms `S`).  Under the knowledge hypothesis, for every value `h` of the history the
number of input orders with history `h` and placement `f` equals the number with history `h`
and placement `g`.  So, given the history and the set `π⁻¹(V) = S`, all bijections `S → V`
are equally likely. -/
theorem KNOW_placement_count (V : Finset β) (H : (α ≃ β) → γ) (hH : SetKnow (V : Set β) H)
    (h : γ) (S : Finset α) (f g : {a // a ∈ S} ≃ {b // b ∈ V}) :
    (univ.filter fun π : α ≃ β => H π = h ∧ ∀ a : {a // a ∈ S}, π a = f a).card
      = (univ.filter fun π : α ≃ β => H π = h ∧ ∀ a : {a // a ∈ S}, π a = g a).card :=
  le_antisymm (placement_count_le V H hH h S f g) (placement_count_le V H hH h S g f)

/-- Lemma KNOW in the form of the note: history a function of the class map (classification
constant on `V`) and of `π` outside `π⁻¹(V)`; conclusion: equally many input orders for any
two placements of `V`'s keys. -/
theorem KNOW (V : Finset β) (c : β → δ) (hc : ∀ b ∈ V, ∀ b' ∈ V, c b = c b')
    (H : (α ≃ β) → γ) (F : (α → δ) → (α → Option β) → γ)
    (hH : ∀ π, H π = F (c ∘ π) (outside (V : Set β) π))
    (h : γ) (S : Finset α) (f g : {a // a ∈ S} ≃ {b // b ∈ V}) :
    (univ.filter fun π : α ≃ β => H π = h ∧ ∀ a : {a // a ∈ S}, π a = f a).card
      = (univ.filter fun π : α ≃ β => H π = h ∧ ∀ a : {a // a ∈ S}, π a = g a).card :=
  KNOW_placement_count V H
    (labelKnow_setKnow (V := (V : Set β)) c (by simpa using hc) H F hH) h S f g

end Counting

/-! ### Membership: what "label-driven" reduces to -/

/-- A deterministic machine whose step reads only the class map `atom ↦ c (π atom)` and the
data outside `π⁻¹(V)`. -/
noncomputable def runMachine (V : Set β) (c : β → δ) (init : γ)
    (step : ℕ → γ → (α → δ) → (α → Option β) → γ) : ℕ → (α ≃ β) → γ
  | 0, _ => init
  | t + 1, π => step t (runMachine V c init step t π) (c ∘ π) (outside V π)

/-- Every memory state of a label-driven machine satisfies the knowledge hypothesis. -/
theorem labelDriven_know {V : Set β} (c : β → δ) (hc : ∀ b ∈ V, ∀ b' ∈ V, c b = c b')
    (init : γ) (step : ℕ → γ → (α → δ) → (α → Option β) → γ) (t : ℕ) :
    SetKnow V (runMachine V c init step t) := by
  induction t with
  | zero => intro π π' _; rfl
  | succ t ih =>
    intro π π' h
    show step t _ _ _ = step t _ _ _
    rw [ih π π' h, label_invariant c hc h, outside_eq_iff.2 h]

/-- A whole bucket: a set `B` of atoms that contains every atom of `V`.  The set of keys in
the bucket does not depend on the placement of `V`'s keys. -/
theorem bucket_image_invariant {V : Set β} {π π' : α ≃ β} (h : AgreeOutside V π π')
    (B : Set α) (hB : ∀ a, π a ∈ V → a ∈ B) : π' '' B = π '' B := by
  have one : ∀ {ρ ρ' : α ≃ β}, AgreeOutside V ρ ρ' → (∀ a, ρ a ∈ V → a ∈ B) →
      ρ '' B ⊆ ρ' '' B := by
    intro ρ ρ' hρ hBρ b hb
    obtain ⟨a, haB, rfl⟩ := hb
    by_cases ha : ρ a ∈ V
    · refine ⟨ρ'.symm (ρ a), hBρ _ ?_, by simp⟩
      have : ρ' (ρ'.symm (ρ a)) ∈ V := by simpa using ha
      exact (hρ.mem_iff _).1 this
    · exact ⟨a, haB, hρ a ha⟩
  apply Set.Subset.antisymm
  · exact one h.symm (fun a ha => hB a ((h.mem_iff a).1 ha))
  · exact one h hB

/-- A bucket that contains no atom of `V`: its keys are the same atom by atom. -/
theorem bucket_disjoint_invariant {V : Set β} {π π' : α ≃ β} (h : AgreeOutside V π π')
    (B : Set α) (hB : ∀ a ∈ B, π a ∉ V) : ∀ a ∈ B, π' a = π a :=
  fun a ha => h a (hB a ha)

/-- Folds over a whole bucket (for instance the OR of a field `k` of all keys in the bucket)
do not depend on the placement of `V`'s keys. -/
theorem bucket_fold_invariant {κ : Type*} (op : κ → κ → κ) [Std.Commutative op]
    [Std.Associative op] (e : κ) (k : β → κ)
    {V : Set β} {π π' : α ≃ β} (h : AgreeOutside V π π')
    (B : Finset α) (hB : ∀ a, π a ∈ V → a ∈ B) :
    B.fold op e (fun a => k (π' a)) = B.fold op e (fun a => k (π a)) := by
  classical
  have him : B.image π' = B.image π := by
    apply Finset.coe_injective
    rw [coe_image, coe_image]
    exact bucket_image_invariant h (B : Set α) (by simpa using hB)
  have e1 : (B.image π').fold op e k = B.fold op e (k ∘ π') :=
    Finset.fold_image (fun x _ y _ hxy => π'.injective hxy)
  have e2 : (B.image π).fold op e k = B.fold op e (k ∘ π) :=
    Finset.fold_image (fun x _ y _ hxy => π.injective hxy)
  show B.fold op e (k ∘ π') = B.fold op e (k ∘ π)
  rw [← e1, ← e2, him]

end Know

/-! ## 2. Strategy PRE violates IND, and then the conclusion of KNOW fails -/

section Violation

open Classical

variable {α β γ δ : Type*}

/-- **PRE violates IND.**  Suppose the history determines the class map `atom ↦ c' (π atom)`
of a classification `c'` that is *not* constant on `V` (two keys `b₁, b₂ ∈ V` in different
classes).  Then swapping `b₁` and `b₂` gives an input order that differs only in the
placement of `V`'s keys but has a different history. -/
theorem PRE_violates_IND {V : Set β} (c' : β → δ) {b₁ b₂ : β} (h₁ : b₁ ∈ V) (h₂ : b₂ ∈ V)
    (hne : c' b₁ ≠ c' b₂) (H : (α ≃ β) → γ) (G : γ → α → δ)
    (hG : ∀ π : α ≃ β, c' ∘ π = G (H π)) (π₀ : α ≃ β) :
    AgreeOutside V π₀ (π₀.trans (Equiv.swap b₁ b₂)) ∧
      H (π₀.trans (Equiv.swap b₁ b₂)) ≠ H π₀ := by
  constructor
  · apply agreeOutside_trans_perm
    intro b hb
    apply Equiv.swap_apply_of_ne_of_ne
    · rintro rfl; exact hb h₁
    · rintro rfl; exact hb h₂
  · intro e
    have e1 : c' ∘ (π₀.trans (Equiv.swap b₁ b₂)) = c' ∘ π₀ := by rw [hG, hG, e]
    have e2 := congrFun e1 (π₀.symm b₁)
    simp at e2
    exact hne e2.symm

/-- In particular the knowledge hypothesis fails. -/
theorem PRE_not_setKnow [Nonempty (α ≃ β)] {V : Set β} (c' : β → δ) {b₁ b₂ : β}
    (h₁ : b₁ ∈ V) (h₂ : b₂ ∈ V) (hne : c' b₁ ≠ c' b₂) (H : (α ≃ β) → γ) (G : γ → α → δ)
    (hG : ∀ π : α ≃ β, c' ∘ π = G (H π)) : ¬ SetKnow V H := by
  intro hK
  obtain ⟨π₀⟩ := ‹Nonempty (α ≃ β)›
  obtain ⟨ha, hH⟩ := PRE_violates_IND c' h₁ h₂ hne H G hG π₀
  exact hH (hK _ _ ha).symm

/-- The arrangement that PRE leaves behind: atom `a` sits in cell `g π a`, and every cell
belongs to one final unit (`u cell`), namely the final unit `c' (π a)` of the key of the atom.
A history that contains this arrangement determines `c' ∘ π`. -/
theorem PRE_arrangement_violates {C : Type*} {V : Set β} (c' : β → δ) {b₁ b₂ : β}
    (h₁ : b₁ ∈ V) (h₂ : b₂ ∈ V) (hne : c' b₁ ≠ c' b₂)
    (g : (α ≃ β) → α → C) (u : C → δ) (hg : ∀ π a, u (g π a) = c' (π a)) (π₀ : α ≃ β) :
    AgreeOutside V π₀ (π₀.trans (Equiv.swap b₁ b₂)) ∧
      g (π₀.trans (Equiv.swap b₁ b₂)) ≠ g π₀ :=
  PRE_violates_IND c' h₁ h₂ hne g (fun arr a => u (arr a))
    (fun π => funext fun a => (hg π a).symm) π₀

section Counting

variable [Fintype α] [Fintype β]

/-- After PRE, strictly fewer than `|V|!` placements of `V`'s keys are consistent with the
history (compare `KNOW_fiber_card`). -/
theorem PRE_fiber_card_lt (V : Finset β) (c' : β → δ) {b₁ b₂ : β} (h₁ : b₁ ∈ V) (h₂ : b₂ ∈ V)
    (hne : c' b₁ ≠ c' b₂) (H : (α ≃ β) → γ) (G : γ → α → δ)
    (hG : ∀ π : α ≃ β, c' ∘ π = G (H π)) (π₀ : α ≃ β) :
    (univ.filter fun π : α ≃ β => H π = H π₀ ∧ AgreeOutside (V : Set β) π₀ π).card
      < V.card.factorial := by
  rw [← KNOW_class_card V π₀]
  apply Finset.card_lt_card
  obtain ⟨ha, hH⟩ := PRE_violates_IND (V := (V : Set β)) c' (by simpa using h₁)
    (by simpa using h₂) hne H G hG π₀
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨π₀.trans (Equiv.swap b₁ b₂), ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and]
      exact ha
    · simp only [mem_filter, mem_univ, true_and, not_and]
      intro e
      exact absurd e hH
  · intro π hπ
    simp only [mem_filter, mem_univ, true_and] at hπ ⊢
    exact hπ.2

/-- After PRE the conditional law of the placement is not uniform: the placement obtained
from `π₀` by swapping `b₁` and `b₂` is consistent with the data outside `V` but has
conditional probability 0 given the history of `π₀`, while `π₀` itself has positive
probability (compare `KNOW_cond_prob`). -/
theorem PRE_cond_prob_zero (V : Finset β) (c' : β → δ) {b₁ b₂ : β} (h₁ : b₁ ∈ V) (h₂ : b₂ ∈ V)
    (hne : c' b₁ ≠ c' b₂) (H : (α ≃ β) → γ) (G : γ → α → δ)
    (hG : ∀ π : α ≃ β, c' ∘ π = G (H π)) (π₀ : α ≃ β) :
    AgreeOutside (V : Set β) π₀ (π₀.trans (Equiv.swap b₁ b₂)) ∧
    (univ.filter fun π : α ≃ β => (H π = H π₀ ∧ AgreeOutside (V : Set β) π₀ π) ∧
        π = π₀.trans (Equiv.swap b₁ b₂)).card = 0 ∧
    (univ.filter fun π : α ≃ β => (H π = H π₀ ∧ AgreeOutside (V : Set β) π₀ π) ∧
        π = π₀).card = 1 := by
  obtain ⟨ha, hH⟩ := PRE_violates_IND (V := (V : Set β)) c' (by simpa using h₁)
    (by simpa using h₂) hne H G hG π₀
  refine ⟨ha, ?_, ?_⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro π _ ⟨⟨e, _⟩, rfl⟩
    exact hH e
  · have : (univ.filter fun π : α ≃ β =>
        (H π = H π₀ ∧ AgreeOutside (V : Set β) π₀ π) ∧ π = π₀) = {π₀} := by
      ext π
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · exact fun h => h.2
      · rintro rfl
        exact ⟨⟨rfl, AgreeOutside.refl _ _⟩, rfl⟩
    rw [this, card_singleton]

end Counting

end Violation

/-! ## 3. Strategy PRE in the LANE(K) cell model: per-stage bounds do not add -/

section PRE

open Classical

variable {α C W U : Type*} [Fintype α]

/-- Number of atoms in cell `c` under the arrangement `g` (atom `a` is in cell `g a`). -/
noncomputable def load (g : α → C) (c : C) : ℕ := (univ.filter fun a => g a = c).card

/-- Every cell holds at most `K` atoms. -/
def CapOK (K : ℕ) (g : α → C) : Prop := ∀ c, load g c ≤ K

/-- A LANE(K) step: name two cells and redistribute their atoms between them arbitrarily,
at most `K` atoms per cell afterwards.  (One of the two cells may be empty.) -/
def LaneStep (K : ℕ) (g g' : α → C) : Prop :=
  ∃ c₁ c₂ : C, (∀ a, g a ≠ c₁ → g a ≠ c₂ → g' a = g a) ∧
    (∀ a, (g a = c₁ ∨ g a = c₂) → (g' a = c₁ ∨ g' a = c₂)) ∧ CapOK K g'

/-- `g'` is reachable from `g` by at most `k` LANE(K) steps. -/
inductive ReachLE (K : ℕ) : ℕ → (α → C) → (α → C) → Prop
  | refl (k : ℕ) (g : α → C) : ReachLE K k g g
  | step {k : ℕ} {g g' g'' : α → C} : ReachLE K k g g' → LaneStep K g' g'' →
      ReachLE K (k + 1) g g''

/-- Atoms in `T` already moved to their target cell, the others still in their old cell. -/
noncomputable def mix (g₀ g₁ : α → C) (T : Finset α) : α → C :=
  fun a => if a ∈ T then g₁ a else g₀ a

lemma mix_of_mem (g₀ g₁ : α → C) {T : Finset α} {a : α} (h : a ∈ T) :
    mix g₀ g₁ T a = g₁ a := by simp [mix, h]

lemma mix_of_not_mem (g₀ g₁ : α → C) {T : Finset α} {a : α} (h : a ∉ T) :
    mix g₀ g₁ T a = g₀ a := by simp [mix, h]

lemma mix_capOK (K : ℕ) (g₀ g₁ : α → C) (h₀ : CapOK K g₀) (h₁ : CapOK K g₁)
    (hfresh : ∀ a a', g₀ a ≠ g₁ a') (T : Finset α) : CapOK K (mix g₀ g₁ T) := by
  intro c
  by_cases hc : ∃ y, g₁ y = c
  · obtain ⟨y, hy⟩ := hc
    refine le_trans (Finset.card_le_card ?_) (h₁ c)
    intro x hx
    rw [mem_filter] at hx ⊢
    refine ⟨mem_univ _, ?_⟩
    replace hx := hx.2
    by_cases hxT : x ∈ T
    · rwa [mix_of_mem g₀ g₁ hxT] at hx
    · rw [mix_of_not_mem g₀ g₁ hxT] at hx
      exact absurd (hx.trans hy.symm) (hfresh x y)
  · refine le_trans (Finset.card_le_card ?_) (h₀ c)
    intro x hx
    rw [mem_filter] at hx ⊢
    refine ⟨mem_univ _, ?_⟩
    replace hx := hx.2
    by_cases hxT : x ∈ T
    · rw [mix_of_mem g₀ g₁ hxT] at hx
      exact absurd ⟨x, hx⟩ hc
    · rwa [mix_of_not_mem g₀ g₁ hxT] at hx

lemma reach_mix (K : ℕ) (g₀ g₁ : α → C) (h₀ : CapOK K g₀) (h₁ : CapOK K g₁)
    (hfresh : ∀ a a', g₀ a ≠ g₁ a') (T : Finset α) :
    ReachLE K T.card g₀ (mix g₀ g₁ T) := by
  induction T using Finset.induction_on with
  | empty =>
    have : mix g₀ g₁ ∅ = g₀ := by funext a; simp [mix]
    rw [this]
    exact ReachLE.refl _ _
  | insert a T ha ih =>
    rw [Finset.card_insert_of_notMem ha]
    refine ReachLE.step ih ⟨g₀ a, g₁ a, ?_, ?_, mix_capOK K g₀ g₁ h₀ h₁ hfresh _⟩
    · intro x hx1 hx2
      by_cases hxa : x = a
      · subst hxa
        exact absurd (mix_of_not_mem g₀ g₁ ha) hx1
      · by_cases hxT : x ∈ T
        · rw [mix_of_mem g₀ g₁ hxT, mix_of_mem g₀ g₁ (Finset.mem_insert_of_mem hxT)]
        · rw [mix_of_not_mem g₀ g₁ hxT,
            mix_of_not_mem g₀ g₁ (fun h => (Finset.mem_insert.1 h).elim hxa hxT)]
    · intro x hx
      by_cases hxa : x = a
      · subst hxa
        right
        exact mix_of_mem g₀ g₁ (Finset.mem_insert_self _ _)
      · have : mix g₀ g₁ (insert a T) x = mix g₀ g₁ T x := by
          by_cases hxT : x ∈ T
          · rw [mix_of_mem g₀ g₁ hxT, mix_of_mem g₀ g₁ (Finset.mem_insert_of_mem hxT)]
          · rw [mix_of_not_mem g₀ g₁ hxT,
              mix_of_not_mem g₀ g₁ (fun h => (Finset.mem_insert.1 h).elim hxa hxT)]
        rw [this]
        exact hx

/-- **PRE, first stage.**  From any arrangement `g₀` every target arrangement `g₁` in fresh
cells (at most `K` atoms per cell) is reached by at most `n = |atoms|` LANE(K) steps: one
step per atom. -/
theorem PRE_first_stage (K : ℕ) (g₀ g₁ : α → C) (h₀ : CapOK K g₀) (h₁ : CapOK K g₁)
    (hfresh : ∀ a a', g₀ a ≠ g₁ a') : ReachLE K (Fintype.card α) g₀ g₁ := by
  have h := reach_mix K g₀ g₁ h₀ h₁ hfresh univ
  have e : mix g₀ g₁ univ = g₁ := by funext a; simp [mix]
  rwa [e, Finset.card_univ] at h

/-- Every cell holds atoms of one class only (`lab a` is the class of the key of atom `a`). -/
def Pure (g : α → C) (lab : α → W) : Prop := ∀ a a', g a = g a' → lab a = lab a'

/-- Purity for the final units implies purity for every coarser level. -/
theorem pure_coarsen (g : α → C) (lab : α → W) (r : W → U) (h : Pure g lab) :
    Pure g (r ∘ lab) := fun a a' e => congrArg r (h a a' e)

/-- If the cells are pure for a labelling and every used cell is full (`K` atoms), then each
class `u` occupies exactly `|u| / K` cells. -/
theorem cells_mul_eq (K : ℕ) (g : α → C) (lab : α → U) (hpure : Pure g lab)
    (hfull : ∀ a, load g (g a) = K) (u : U) :
    ((univ.filter fun a => lab a = u).image g).card * K
      = (univ.filter fun a => lab a = u).card := by
  rw [Finset.card_eq_sum_card_image g (univ.filter fun a => lab a = u)]
  rw [← smul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro c hc
  obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.1 hc
  rw [← hfull a₀]
  unfold load
  congr 1
  ext a
  simp only [mem_filter, mem_univ, true_and] at ha₀ ⊢
  constructor
  · intro e
    exact ⟨(hpure a a₀ e).trans ha₀, e⟩
  · exact fun e => e.2

/-- **PRE, later stages: condition (R1) already holds.**  Let `g` be the arrangement PRE
leaves behind: cells pure for the final units `lab`, all used cells full (this is the case
"`K` divides the unit sizes").  Then for every coarser level `r ∘ lab` and every unit `u` of
that level: the cells that hold atoms of `u` hold atoms of `u` only, and their number is at
most `⌈|u| / K⌉ + 1`.  So a stage on that level can end at the moment it starts. -/
theorem PRE_later_stage_R1 (K : ℕ) (hK : 0 < K) (g : α → C) (lab : α → W) (r : W → U)
    (hpure : Pure g lab) (hfull : ∀ a, load g (g a) = K) (u : U) :
    (∀ a a', r (lab a) = u → g a' = g a → r (lab a') = u) ∧
    ((univ.filter fun a => r (lab a) = u).image g).card
      ≤ ((univ.filter fun a => r (lab a) = u).card + K - 1) / K + 1 := by
  constructor
  · intro a a' ha e
    rw [← ha]
    exact congrArg r (hpure a' a e)
  · have h := cells_mul_eq K g (r ∘ lab) (pure_coarsen g lab r hpure) hfull u
    simp only [Function.comp_apply] at h
    rw [← h]
    have : ((univ.filter fun a => r (lab a) = u).image g).card
        ≤ (((univ.filter fun a => r (lab a) = u).image g).card * K + K - 1) / K := by
      rw [Nat.le_div_iff_mul_le hK]
      omega
    omega

/-- **Strategy PRE, total.**  Start `g₀`, PRE's target `g₁` (fresh cells, pure for the final
units, all cells full).  Then `g₁` is reached within `n` steps, and in `g₁` condition (R1)
holds for every level of every coarsening chain: all later stages take 0 steps
(`ReachLE K 0 g₁ g₁`), so the whole schedule takes at most `n` steps. -/
theorem PRE_total (K : ℕ) (hK : 0 < K) (g₀ g₁ : α → C) (lab : α → W)
    (h₀ : CapOK K g₀) (hfresh : ∀ a a', g₀ a ≠ g₁ a')
    (hpure : Pure g₁ lab) (hfull : ∀ a, load g₁ (g₁ a) = K) :
    ReachLE K (Fintype.card α) g₀ g₁ ∧ ReachLE K 0 g₁ g₁ ∧
    ∀ (U : Type*) (r : W → U) (u : U),
      (∀ a a', r (lab a) = u → g₁ a' = g₁ a → r (lab a') = u) ∧
      ((univ.filter fun a => r (lab a) = u).image g₁).card
        ≤ ((univ.filter fun a => r (lab a) = u).card + K - 1) / K + 1 := by
  have h₁ : CapOK K g₁ := by
    intro c
    by_cases hc : ∃ a, g₁ a = c
    · obtain ⟨a, rfl⟩ := hc
      exact (hfull a).le
    · have : load g₁ c = 0 := by
        unfold load
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro a _ e
        exact hc ⟨a, e⟩
      omega
  exact ⟨PRE_first_stage K g₀ g₁ h₀ h₁ hfresh, ReachLE.refl _ _,
    fun U r u => PRE_later_stage_R1 K hK g₁ lab r hpure hfull u⟩

/-- The "sum of the per-stage bounds" `(n/4) ∑_{s < L} 1/(s+2)` of the note exceeds PRE's
total `n` for large `L` (the harmonic series diverges): per-stage bounds do not add under
free control. -/
theorem additive_sum_exceeds (n : ℕ) (hn : 0 < n) :
    ∃ L : ℕ, (n : ℝ) < (n : ℝ) / 4 * ∑ s ∈ Finset.range L, 1 / ((s : ℝ) + 2) := by
  have ht := Real.tendsto_sum_range_one_div_nat_succ_atTop
  obtain ⟨m, hm⟩ := (ht.eventually (Filter.eventually_gt_atTop (5 : ℝ))).exists
  refine ⟨m, ?_⟩
  have hsum : ∑ i ∈ Finset.range (m + 1), 1 / ((i : ℝ) + 1)
      = 1 + ∑ s ∈ Finset.range m, 1 / ((s : ℝ) + 2) := by
    rw [Finset.sum_range_succ']
    have : ∀ s : ℕ, 1 / (((s + 1 : ℕ) : ℝ) + 1) = 1 / ((s : ℝ) + 2) := by
      intro s; push_cast; ring_nf
    simp only [this]
    simp [add_comm]
  have hle : ∑ i ∈ Finset.range m, 1 / ((i : ℝ) + 1)
      ≤ ∑ i ∈ Finset.range (m + 1), 1 / ((i : ℝ) + 1) := by
    rw [Finset.sum_range_succ]
    have : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) := by positivity
    linarith
  have h4 : (4 : ℝ) < ∑ s ∈ Finset.range m, 1 / ((s : ℝ) + 2) := by linarith
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  nlinarith

end PRE

/-! ## 4. The toy enumeration, N = 8 atoms, K = 2, two binary levels

This is the enumeration of `u_enum.py`, part 1, re-done inside the Lean kernel
(`decide +kernel`: the kernel evaluates the definitions; no compiler is trusted).
It is an illustration and not an instance of U
(K = 2, compact end states, no free rearrangement between stages).

* A state is a partition of the 8 atoms into cells of at most 2 atoms.  It is coded as a
  number with 8 base-8 digits: digit `x` is the other atom in the cell of `x`, or `x` itself
  if `x` is alone.
* `nbrs p` lists the results of one LANE(2) step from `p`: name two cells (or one cell and an
  empty cell) and redistribute their atoms over two cells of at most 2 atoms.
  `Step s t` means `t ∈ nbrs s`; `ReachLE k s t` means "at most `k` steps"; `IsDist s t d`
  means "`d` is the least number of steps from `s` to `t`".
* Level 1 is a labelling `c` (the 4 atoms of class 0; 70 labellings).  The 9 compact states
  whose cells are pure for `c` are `pureStates c`.  Stage 1 goes from `S0` to one of them;
  the final state (level 2) is uniform among the same 9 states.

The list functions are written with recursors because the kernel evaluates those much faster
than functions compiled from pattern matching; each has its membership lemma below.
-/

namespace Toy

/-! ### List functions that the kernel evaluates fast -/

/-- membership test -/
noncomputable def elemR (x : Nat) (l : List Nat) : Bool :=
  List.rec false (fun y _ ih => Bool.rec ih true (Nat.beq x y)) l

/-- append -/
noncomputable def appR (l₁ l₂ : List Nat) : List Nat := List.rec l₂ (fun a _ ih => a :: ih) l₁

/-- flatMap -/
noncomputable def flatMapR (f : Nat → List Nat) (l : List Nat) : List Nat :=
  List.rec [] (fun a _ ih => appR (f a) ih) l

/-- any -/
noncomputable def anyR (f : Nat → Bool) (l : List Nat) : Bool :=
  List.rec false (fun a _ ih => Bool.rec ih true (f a)) l

/-- all -/
noncomputable def allR (f : Nat → Bool) (l : List Nat) : Bool :=
  List.rec true (fun a _ ih => Bool.rec false ih (f a)) l

/-- remove duplicates -/
noncomputable def dedup (l : List Nat) : List Nat :=
  List.rec [] (fun x _ ih => Bool.rec (x :: ih) ih (elemR x ih)) l

theorem elemR_iff (x : Nat) (l : List Nat) : elemR x l = true ↔ x ∈ l := by
  induction l with
  | nil => exact ⟨fun h => Bool.noConfusion (h : false = true), fun h => absurd h List.not_mem_nil⟩
  | cons y t ih =>
    cases hb : Nat.beq x y with
    | true =>
      have hxy : x = y := Nat.eq_of_beq_eq_true hb
      have e : elemR x (y :: t) = true := by
        show (Bool.rec (elemR x t) true (Nat.beq x y) : Bool) = true
        rw [hb]
      rw [e, hxy]
      exact ⟨fun _ => List.mem_cons_self, fun _ => rfl⟩
    | false =>
      have hne : x ≠ y := Nat.ne_of_beq_eq_false hb
      have e : elemR x (y :: t) = elemR x t := by
        show (Bool.rec (elemR x t) true (Nat.beq x y) : Bool) = _
        rw [hb]
      rw [e, ih, List.mem_cons]
      exact ⟨fun h => Or.inr h, fun h => h.resolve_left hne⟩

theorem mem_appR (x : Nat) (l₁ l₂ : List Nat) : x ∈ appR l₁ l₂ ↔ x ∈ l₁ ∨ x ∈ l₂ := by
  induction l₁ with
  | nil =>
    show x ∈ l₂ ↔ _
    exact ⟨fun h => Or.inr h, fun h => h.elim (fun h' => absurd h' List.not_mem_nil) id⟩
  | cons a t ih =>
    show x ∈ a :: appR t l₂ ↔ _
    rw [List.mem_cons, ih, List.mem_cons, or_assoc]

theorem mem_flatMapR (x : Nat) (f : Nat → List Nat) (l : List Nat) :
    x ∈ flatMapR f l ↔ ∃ a, a ∈ l ∧ x ∈ f a := by
  induction l with
  | nil =>
    show x ∈ ([] : List Nat) ↔ _
    exact ⟨fun h => absurd h List.not_mem_nil, fun ⟨a, ha, _⟩ => absurd ha List.not_mem_nil⟩
  | cons a t ih =>
    show x ∈ appR (f a) (flatMapR f t) ↔ _
    rw [mem_appR, ih]
    constructor
    · rintro (h | ⟨b, hb, hx⟩)
      · exact ⟨a, List.mem_cons_self, h⟩
      · exact ⟨b, List.mem_cons_of_mem _ hb, hx⟩
    · rintro ⟨b, hb, hx⟩
      rcases List.mem_cons.1 hb with rfl | hb'
      · exact Or.inl hx
      · exact Or.inr ⟨b, hb', hx⟩

theorem anyR_iff (f : Nat → Bool) (l : List Nat) :
    anyR f l = true ↔ ∃ a, a ∈ l ∧ f a = true := by
  induction l with
  | nil => exact ⟨fun h => Bool.noConfusion (h : false = true),
      fun ⟨a, ha, _⟩ => absurd ha List.not_mem_nil⟩
  | cons a t ih =>
    cases hb : f a with
    | true =>
      have e : anyR f (a :: t) = true := by
        show (Bool.rec (anyR f t) true (f a) : Bool) = true
        rw [hb]
      rw [e]
      exact ⟨fun _ => ⟨a, List.mem_cons_self, hb⟩, fun _ => rfl⟩
    | false =>
      have e : anyR f (a :: t) = anyR f t := by
        show (Bool.rec (anyR f t) true (f a) : Bool) = _
        rw [hb]
      rw [e, ih]
      constructor
      · rintro ⟨b, hb', hfb⟩
        exact ⟨b, List.mem_cons_of_mem _ hb', hfb⟩
      · rintro ⟨b, hb', hfb⟩
        rcases List.mem_cons.1 hb' with rfl | hb''
        · rw [hb] at hfb
          exact Bool.noConfusion hfb
        · exact ⟨b, hb'', hfb⟩

theorem allR_iff (f : Nat → Bool) (l : List Nat) :
    allR f l = true ↔ ∀ a, a ∈ l → f a = true := by
  induction l with
  | nil => exact ⟨fun _ a ha => absurd ha List.not_mem_nil, fun _ => rfl⟩
  | cons a t ih =>
    cases hb : f a with
    | true =>
      have e : allR f (a :: t) = allR f t := by
        show (Bool.rec false (allR f t) (f a) : Bool) = _
        rw [hb]
      rw [e, ih]
      constructor
      · intro h b hb'
        rcases List.mem_cons.1 hb' with rfl | hb''
        · exact hb
        · exact h b hb''
      · intro h b hb'
        exact h b (List.mem_cons_of_mem _ hb')
    | false =>
      have e : allR f (a :: t) = false := by
        show (Bool.rec false (allR f t) (f a) : Bool) = _
        rw [hb]
      rw [e]
      constructor
      · intro h
        exact Bool.noConfusion h
      · intro h
        have h' := h a List.mem_cons_self
        rw [hb] at h'
        exact Bool.noConfusion h'

theorem mem_dedup (x : Nat) (l : List Nat) : x ∈ dedup l ↔ x ∈ l := by
  induction l with
  | nil => exact Iff.rfl
  | cons y t ih =>
    cases hb : elemR y (dedup t) with
    | true =>
      have e : dedup (y :: t) = dedup t := by
        show (Bool.rec (y :: dedup t) (dedup t) (elemR y (dedup t)) : List Nat) = _
        rw [hb]
      have hy' : y ∈ dedup t := (elemR_iff y (dedup t)).1 hb
      rw [e, List.mem_cons]
      constructor
      · exact fun h => Or.inr (ih.1 h)
      · rintro (rfl | h)
        · exact hy'
        · exact ih.2 h
    | false =>
      have e : dedup (y :: t) = y :: dedup t := by
        show (Bool.rec (y :: dedup t) (dedup t) (elemR y (dedup t)) : List Nat) = _
        rw [hb]
      rw [e, List.mem_cons, ih, List.mem_cons]

/-! ### States and steps -/

/-- partner of atom `x` in the state `p` (base-8 digit `x`) -/
def gp (p x : Nat) : Nat := p / 8 ^ x % 8

/-- replace digit `x` (currently `old`) by `new` -/
def rp (p x old new : Nat) : Nat := p + new * 8 ^ x - old * 8 ^ x

def atoms : List Nat := [0, 1, 2, 3, 4, 5, 6, 7]

/-- all atoms alone: digit `x` is `x` -/
def E : Nat := 0 + 1 * 8 + 2 * 8 ^ 2 + 3 * 8 ^ 3 + 4 * 8 ^ 4 + 5 * 8 ^ 5 + 6 * 8 ^ 6 + 7 * 8 ^ 7

/-- put the single atoms `x` and `y` into one cell -/
def join (p x y : Nat) : Nat := rp (rp p x x y) y y x

/-- separate the atoms `x` and `y` of one cell -/
def cut (p x y : Nat) : Nat := rp (rp p x y x) y x y

/-- the start state: cells `{0,1}, {2,3}, {4,5}, {6,7}` -/
def S0 : Nat := join (join (join (join E 0 1) 2 3) 4 5) 6 7

/-- results of a step on the cell `{a, a'}` and the cell `{b, b'}` (two different cells;
`a = a'` or `b = b'` means a cell with one atom): all ways to put these atoms into two cells
of at most 2 atoms. -/
def moves2 (p a a' b b' : Nat) : List Nat :=
  cond (Nat.beq a a')
    (cond (Nat.beq b b') [p, join p a b]
      [p, join (cut p b b') a b, join (cut p b b') a b'])
    (cond (Nat.beq b b') [p, join (cut p a a') a b, join (cut p a a') a' b]
      [p, join (join (cut (cut p a a') b b') a b) a' b',
        join (join (cut (cut p a a') b b') a b') a' b])

/-- results of a step on the cell `{a, a'}` and an empty cell -/
def moves1 (p a a' : Nat) : List Nat := cond (Nat.beq a a') [p] [p, cut p a a']

/-- steps whose first cell is the cell of `a` (named by its smallest atom `a`, partner `a'`);
the second cell is empty or the cell of a larger smallest atom `b` -/
noncomputable def nbrsA (p a a' : Nat) : List Nat :=
  cond (Nat.ble a a')
    (appR (moves1 p a a') (flatMapR (fun b =>
      cond (Nat.blt a b && Nat.ble b (gp p b)) (moves2 p a a' b (gp p b)) []) atoms))
    []

/-- all results of one LANE(2) step from `p` (`p` itself included) -/
noncomputable def nbrs (p : Nat) : List Nat := flatMapR (fun a => nbrsA p a (gp p a)) atoms

/-- one LANE(2) step -/
def Step (s t : Nat) : Prop := elemR t (nbrs s) = true

theorem step_iff {s t : Nat} : Step s t ↔ t ∈ nbrs s := elemR_iff _ _

/-- `t` is reachable from `s` by at most `k` steps -/
inductive ReachLE : Nat → Nat → Nat → Prop
  | refl (k s : Nat) : ReachLE k s s
  | step {k s m t : Nat} : ReachLE k s m → Step m t → ReachLE (k + 1) s t

/-- `d` is the least number of steps from `s` to `t` -/
def IsDist (s t d : Nat) : Prop := ReachLE d s t ∧ ∀ k, k < d → ¬ ReachLE k s t

theorem reach_zero {s t : Nat} (h : ReachLE 0 s t) : s = t := by
  cases h
  rfl

theorem reach_succ {k s t : Nat} (h : ReachLE (k + 1) s t) :
    s = t ∨ ∃ m, ReachLE k s m ∧ Step m t := by
  cases h with
  | refl => exact Or.inl rfl
  | step h1 h2 => exact Or.inr ⟨_, h1, h2⟩

theorem reach_mono {k s t : Nat} (h : ReachLE k s t) : ∀ k', k ≤ k' → ReachLE k' s t := by
  induction h with
  | refl k s =>
    intro k' _
    exact ReachLE.refl _ _
  | step h1 h2 ih =>
    intro k' hk
    obtain ⟨j, rfl⟩ : ∃ j, k' = j + 1 := ⟨k' - 1, by omega⟩
    exact ReachLE.step (ih j (by omega)) h2

theorem isDist_unique {s t d d' : Nat} (h : IsDist s t d) (h' : IsDist s t d') : d = d' := by
  rcases Nat.lt_trichotomy d d' with hlt | heq | hgt
  · exact absurd h.1 (h'.2 d hlt)
  · exact heq
  · exact absurd h'.1 (h.2 d' hgt)

/-! ### Distances from the start state (balls of radius 1 and 2) -/

/-- the states within 1 step of `S0` -/
noncomputable def B1 : List Nat := dedup (nbrs S0)

/-- the states within 2 steps of `S0` -/
noncomputable def B2 : List Nat := dedup (flatMapR nbrs B1)

theorem mem_B1 {t : Nat} : t ∈ B1 ↔ Step S0 t := by
  show t ∈ dedup (nbrs S0) ↔ _
  rw [mem_dedup, step_iff]

theorem mem_B2 {t : Nat} : t ∈ B2 ↔ ∃ m, Step S0 m ∧ Step m t := by
  show t ∈ dedup (flatMapR nbrs B1) ↔ _
  rw [mem_dedup, mem_flatMapR]
  constructor
  · rintro ⟨m, hm, ht⟩
    exact ⟨m, mem_B1.1 hm, step_iff.2 ht⟩
  · rintro ⟨m, hm, ht⟩
    exact ⟨m, mem_B1.2 hm, step_iff.1 ht⟩

/-- certificate "within 3 steps of `S0`": `s` is a neighbour of a state of `B2` -/
noncomputable def in3 (s : Nat) : Bool := anyR (fun m => elemR s (nbrs m)) B2

/-- distance from `S0`, computed (correct for states within 3 steps) -/
noncomputable def d0c (s : Nat) : Nat :=
  cond (Nat.beq s S0) 0 (cond (elemR s B1) 1 (cond (elemR s B2) 2 3))

theorem d0c_isDist {s : Nat} (h3 : in3 s = true) : IsDist S0 s (d0c s) := by
  have hd : d0c s = cond (Nat.beq s S0) 0 (cond (elemR s B1) 1 (cond (elemR s B2) 2 3)) := rfl
  cases h1 : Nat.beq s S0 with
  | true =>
    have e : s = S0 := Nat.eq_of_beq_eq_true h1
    rw [hd, h1]
    show IsDist S0 s 0
    rw [e]
    exact ⟨ReachLE.refl _ _, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  | false =>
    have hne : S0 ≠ s := fun e => (Nat.ne_of_beq_eq_false h1) e.symm
    cases h2 : elemR s B1 with
    | true =>
      rw [hd, h1, h2]
      show IsDist S0 s 1
      have hs : Step S0 s := mem_B1.1 ((elemR_iff _ _).1 h2)
      refine ⟨ReachLE.step (ReachLE.refl 0 S0) hs, fun k hk hr => ?_⟩
      have hk0 : k = 0 := by omega
      rw [hk0] at hr
      exact hne (reach_zero hr)
    | false =>
      have hnB1 : ¬ Step S0 s := by
        intro hs
        have h := (elemR_iff _ _).2 (mem_B1.2 hs)
        rw [h2] at h
        exact Bool.noConfusion h
      have no1 : ¬ ReachLE 1 S0 s := by
        intro hr
        rcases reach_succ hr with e | ⟨m, hm, hms⟩
        · exact hne e
        · have e := reach_zero hm
          rw [← e] at hms
          exact hnB1 hms
      cases h2' : elemR s B2 with
      | true =>
        rw [hd, h1, h2, h2']
        show IsDist S0 s 2
        obtain ⟨m, hm1, hm2⟩ := mem_B2.1 ((elemR_iff _ _).1 h2')
        refine ⟨ReachLE.step (ReachLE.step (ReachLE.refl 0 S0) hm1) hm2, fun k hk hr => ?_⟩
        exact no1 (reach_mono hr 1 (by omega))
      | false =>
        rw [hd, h1, h2, h2']
        show IsDist S0 s 3
        have hnB2 : ¬ ∃ m, Step S0 m ∧ Step m s := by
          intro hs
          have h := (elemR_iff _ _).2 (mem_B2.2 hs)
          rw [h2'] at h
          exact Bool.noConfusion h
        obtain ⟨m, hmB2, hms⟩ := (anyR_iff _ _).1 h3
        obtain ⟨m1, ha, hb⟩ := mem_B2.1 hmB2
        refine ⟨ReachLE.step (ReachLE.step (ReachLE.step (ReachLE.refl 0 S0) ha) hb) hms,
          fun k hk hr => ?_⟩
        have hr2 := reach_mono hr 2 (by omega)
        rcases reach_succ hr2 with e | ⟨m, hm, hms⟩
        · exact hne e
        · rcases reach_succ hm with e | ⟨m', hm', hm'm⟩
          · rw [← e] at hms
            exact hnB1 hms
          · have e := reach_zero hm'
            rw [← e] at hm'm
            exact hnB2 ⟨m, hm'm, hms⟩

/-! ### Distances between two states at most 2 steps apart -/

/-- distance from `s` to `f`, computed (correct for states within 2 steps) -/
noncomputable def dPc (s f : Nat) : Nat := cond (Nat.beq s f) 0 (cond (elemR f (nbrs s)) 1 2)

theorem dPc_isDist {s f : Nat} (h2 : ∃ m, Step s m ∧ Step m f) : IsDist s f (dPc s f) := by
  have hd : dPc s f = cond (Nat.beq s f) 0 (cond (elemR f (nbrs s)) 1 2) := rfl
  cases h1 : Nat.beq s f with
  | true =>
    have e : s = f := Nat.eq_of_beq_eq_true h1
    rw [hd, h1]
    show IsDist s f 0
    rw [e]
    exact ⟨ReachLE.refl _ _, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  | false =>
    have hne : s ≠ f := Nat.ne_of_beq_eq_false h1
    cases h3 : elemR f (nbrs s) with
    | true =>
      rw [hd, h1, h3]
      show IsDist s f 1
      refine ⟨ReachLE.step (ReachLE.refl 0 s) h3, fun k hk hr => ?_⟩
      have hk0 : k = 0 := by omega
      rw [hk0] at hr
      exact hne (reach_zero hr)
    | false =>
      rw [hd, h1, h3]
      show IsDist s f 2
      obtain ⟨m, hm1, hm2⟩ := h2
      refine ⟨ReachLE.step (ReachLE.step (ReachLE.refl 0 s) hm1) hm2, fun k hk hr => ?_⟩
      have hr1 := reach_mono hr 1 (by omega)
      rcases reach_succ hr1 with e | ⟨m', hm', hs⟩
      · exact hne e
      · have e := reach_zero hm'
        rw [← e] at hs
        have h : elemR f (nbrs s) = true := hs
        rw [h3] at h
        exact Bool.noConfusion h

/-! ### Labellings, pure states, the four expectations -/

/-- the `k`-element sublists -/
def choose : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, x :: t => (choose k t).map (x :: ·) ++ choose (k + 1) t

/-- level-1 labellings: the 4 atoms of class 0 -/
def labelings : List (List Nat) := choose 4 atoms

/-- the atoms of class 1 -/
def comp (c : List Nat) : List Nat := atoms.filter fun x => !c.elem x

/-- the three ways to put four atoms `[w, x, y, z]` into two cells of two:
`[w, x, y, z]` stands for the cells `{w, x}, {y, z}` -/
def m3 : List Nat → List (List Nat)
  | [w, x, y, z] => [[w, x, y, z], [w, y, x, z], [w, z, x, y]]
  | _ => []

/-- add the cells `{w, x}, {y, z}` -/
def pair2 (p : Nat) : List Nat → Nat
  | [w, x, y, z] => join (join p w x) y z
  | _ => p

/-- the compact state with the cells of `A` (class 0) and of `B` (class 1) -/
def st (A B : List Nat) : Nat := pair2 (pair2 E A) B

/-- the 9 compact states (4 cells of 2 atoms) whose cells are pure for the labelling `c` -/
def pureStates (c : List Nat) : List Nat :=
  (m3 c).flatMap fun A => (m3 (comp c)).map fun B => st A B

def minL : List Nat → Nat
  | [] => 0
  | [x] => x
  | x :: t => Nat.min x (minL t)

def sumL (l : List Nat) : Nat := l.foldr (· + ·) 0

/-- `70 · D1`: sum over the labellings of the optimal number of steps of stage 1
(from `S0` to a pure state) -/
def SD1 (d0 : Nat → Nat) : Nat := sumL (labelings.map fun c => minL ((pureStates c).map d0))

/-- `630 · D2`: sum over the labellings of the best stage-2 cost from a start `s` that does
not depend on the final state `f` (the cost is summed over the 9 final states) -/
def SD2 (d : Nat → Nat → Nat) : Nat := sumL (labelings.map fun c =>
  minL ((pureStates c).map fun s => sumL ((pureStates c).map fun f => d s f)))

/-- `630 · J`: free control; for every (labelling, final state) the best staged schedule,
stage 1 ending in any pure state `s` chosen with knowledge of `f` -/
def SJ (d0 : Nat → Nat) (d : Nat → Nat → Nat) : Nat := sumL (labelings.map fun c =>
  sumL ((pureStates c).map fun f => minL ((pureStates c).map fun s => d0 s + d s f)))

/-- `630 · J` again: the distance from `S0` straight to the final state -/
def SJ0 (d0 : Nat → Nat) : Nat := sumL (labelings.map fun c => sumL ((pureStates c).map d0))

/-- `630 · I`: under IND the end state `s` of stage 1 depends on the labelling only -/
def SI (d0 : Nat → Nat) (d : Nat → Nat → Nat) : Nat := sumL (labelings.map fun c =>
  minL ((pureStates c).map fun s => 9 * d0 s + sumL ((pureStates c).map fun f => d s f)))

/-- certificate 1: every pure state is within 3 steps of `S0` -/
noncomputable def C1 : Bool := labelings.all fun c => allR in3 (pureStates c)

/-- certificate 2: two pure states `st A B`, `st A' B'` of one labelling are joined by the
two steps `st A B → st A' B → st A' B'` -/
noncomputable def C2 : Bool := labelings.all fun c =>
  (m3 c).all fun A => (m3 (comp c)).all fun B => (m3 c).all fun A' => (m3 (comp c)).all fun B' =>
    elemR (st A' B) (nbrs (st A B)) && elemR (st A' B') (nbrs (st A' B))

theorem C1_true : C1 = true := by decide +kernel

theorem C2_true : C2 = true := by decide +kernel

/-- cross-check with `out_u_enum.txt`: 17 states within 1 step of `S0`, 115 within 2 steps;
70 labellings -/
theorem counts : (B1.length, B2.length, labelings.length) = (17, 115, 70) := by decide +kernel

/-- every labelling has exactly 9 pure states -/
theorem pureStates_length :
    (labelings.all fun c => Nat.beq (pureStates c).length 9) = true := by decide +kernel

/-- the computed distances from `S0` are the true distances for all pure states -/
theorem dist0_ok : ∀ c, c ∈ labelings → ∀ s, s ∈ pureStates c → IsDist S0 s (d0c s) := by
  intro c hc s hs
  have h := List.all_eq_true.1 C1_true c hc
  exact d0c_isDist ((allR_iff _ _).1 h s hs)

/-- the computed distances between two pure states of one labelling are the true distances -/
theorem distP_ok : ∀ c, c ∈ labelings → ∀ s, s ∈ pureStates c → ∀ f, f ∈ pureStates c →
    IsDist s f (dPc s f) := by
  intro c hc s hs f hf
  obtain ⟨A, hA, hs⟩ := List.mem_flatMap.1 hs
  obtain ⟨B, hB, rfl⟩ := List.mem_map.1 hs
  obtain ⟨A', hA', hf⟩ := List.mem_flatMap.1 hf
  obtain ⟨B', hB', rfl⟩ := List.mem_map.1 hf
  have h := List.all_eq_true.1 C2_true c hc
  have h := List.all_eq_true.1 h A hA
  have h := List.all_eq_true.1 h B hB
  have h := List.all_eq_true.1 h A' hA'
  have h := List.all_eq_true.1 h B' hB'
  rw [Bool.and_eq_true] at h
  exact dPc_isDist ⟨st A' B, h.1, h.2⟩

theorem sums_computed :
    (SD1 d0c, SD2 dPc, SJ d0c dPc, SJ0 d0c, SI d0c dPc) = (80, 840, 1464, 1464, 1560) := by
  decide +kernel

/-- **Toy, N = 8, K = 2 (natural-number form).**  For any functions `d0`, `d` that give the
least number of LANE(2) steps from `S0` to a pure state and between two pure states of one
labelling:
`70·D1 = 80`, `630·D2 = 840`, `630·J = 1464` (both forms), `630·I = 1560`. -/
theorem toy_sums (d0 : Nat → Nat) (d : Nat → Nat → Nat)
    (h0 : ∀ c, c ∈ labelings → ∀ s, s ∈ pureStates c → IsDist S0 s (d0 s))
    (h : ∀ c, c ∈ labelings → ∀ s, s ∈ pureStates c → ∀ f, f ∈ pureStates c →
      IsDist s f (d s f)) :
    SD1 d0 = 80 ∧ SD2 d = 840 ∧ SJ d0 d = 1464 ∧ SJ0 d0 = 1464 ∧ SI d0 d = 1560 := by
  have e0 : ∀ c, c ∈ labelings → ∀ s, s ∈ pureStates c → d0 s = d0c s :=
    fun c hc s hs => isDist_unique (h0 c hc s hs) (dist0_ok c hc s hs)
  have e : ∀ c, c ∈ labelings → ∀ s, s ∈ pureStates c → ∀ f, f ∈ pureStates c →
      d s f = dPc s f :=
    fun c hc s hs f hf => isDist_unique (h c hc s hs f hf) (distP_ok c hc s hs f hf)
  have r1 : SD1 d0 = SD1 d0c :=
    congrArg sumL (List.map_congr_left fun c hc =>
      congrArg minL (List.map_congr_left fun s hs => e0 c hc s hs))
  have r2 : SD2 d = SD2 dPc :=
    congrArg sumL (List.map_congr_left fun c hc =>
      congrArg minL (List.map_congr_left fun s hs =>
        congrArg sumL (List.map_congr_left fun f hf => e c hc s hs f hf)))
  have r3 : SJ d0 d = SJ d0c dPc :=
    congrArg sumL (List.map_congr_left fun c hc =>
      congrArg sumL (List.map_congr_left fun f hf =>
        congrArg minL (List.map_congr_left fun s hs =>
          (show d0 s + d s f = d0c s + dPc s f by rw [e0 c hc s hs, e c hc s hs f hf]))))
  have r4 : SJ0 d0 = SJ0 d0c :=
    congrArg sumL (List.map_congr_left fun c hc =>
      congrArg sumL (List.map_congr_left fun s hs => e0 c hc s hs))
  have r5 : SI d0 d = SI d0c dPc :=
    congrArg sumL (List.map_congr_left fun c hc =>
      congrArg minL (List.map_congr_left fun s hs =>
        (show 9 * d0 s + sumL ((pureStates c).map fun f => d s f)
            = 9 * d0c s + sumL ((pureStates c).map fun f => dPc s f) by
          have hm : (pureStates c).map (fun f => d s f) = (pureStates c).map (fun f => dPc s f) :=
            List.map_congr_left fun f hf => e c hc s hs f hf
          rw [e0 c hc s hs, hm])))
  obtain ⟨c1, hc⟩ := Prod.mk.inj sums_computed
  obtain ⟨c2, hc⟩ := Prod.mk.inj hc
  obtain ⟨c3, hc⟩ := Prod.mk.inj hc
  obtain ⟨c4, c5⟩ := Prod.mk.inj hc
  exact ⟨r1.trans c1, r2.trans c2, r3.trans c3, r4.trans c4, r5.trans c5⟩

/-- cross-check: the stage-2 cost is the same from every admissible start: for every
labelling and every pure state `s`, the distances to the 9 final states add up to 12
(mean `4/3`).  This is why `I = D1 + D2` holds with equality in this toy. -/
theorem stage2_cost_computed : (labelings.all fun c => (pureStates c).all fun s =>
    Nat.beq (sumL ((pureStates c).map fun f => dPc s f)) 12) = true := by decide +kernel

theorem stage2_cost_const (d : Nat → Nat → Nat)
    (h : ∀ c, c ∈ labelings → ∀ s, s ∈ pureStates c → ∀ f, f ∈ pureStates c →
      IsDist s f (d s f)) :
    ∀ c, c ∈ labelings → ∀ s, s ∈ pureStates c → sumL ((pureStates c).map fun f => d s f) = 12 := by
  intro c hc s hs
  have hm : (pureStates c).map (fun f => d s f) = (pureStates c).map (fun f => dPc s f) :=
    List.map_congr_left fun f hf => isDist_unique (h c hc s hs f hf) (distP_ok c hc s hs f hf)
  rw [hm]
  have h1 := List.all_eq_true.1 stage2_cost_computed c hc
  have h2 := List.all_eq_true.1 h1 s hs
  exact Nat.eq_of_beq_eq_true h2

theorem minL_cons_cons (x y : Nat) (t : List Nat) :
    minL (x :: y :: t) = Nat.min x (minL (y :: t)) := rfl

theorem sumL_cons (x : Nat) (t : List Nat) : sumL (x :: t) = x + sumL t := rfl

theorem minL_add_le {α : Type} (a b : α → Nat) : ∀ l : List α,
    9 * minL (l.map a) + minL (l.map b) ≤ minL (l.map fun s => 9 * a s + b s)
  | [] => Nat.le_refl 0
  | [x] => Nat.le_refl _
  | x :: y :: t => by
    have ih : 9 * minL (a y :: List.map a t) + minL (b y :: List.map b t)
        ≤ minL ((9 * a y + b y) :: List.map (fun s => 9 * a s + b s) t) :=
      minL_add_le a b (y :: t)
    show 9 * Nat.min (a x) (minL (a y :: List.map a t))
          + Nat.min (b x) (minL (b y :: List.map b t))
        ≤ Nat.min (9 * a x + b x)
            (minL ((9 * a y + b y) :: List.map (fun s => 9 * a s + b s) t))
    have h1 : Nat.min (a x) (minL (a y :: List.map a t)) ≤ a x := Nat.min_le_left _ _
    have h2 : Nat.min (a x) (minL (a y :: List.map a t)) ≤ minL (a y :: List.map a t) :=
      Nat.min_le_right _ _
    have h3 : Nat.min (b x) (minL (b y :: List.map b t)) ≤ b x := Nat.min_le_left _ _
    have h4 : Nat.min (b x) (minL (b y :: List.map b t)) ≤ minL (b y :: List.map b t) :=
      Nat.min_le_right _ _
    refine Nat.le_min.2 ⟨?_, ?_⟩
    · exact Nat.add_le_add (Nat.mul_le_mul_left 9 h1) h3
    · exact Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left 9 h2) h4) ih

theorem sumL_add_le {β : Type} (f g h : β → Nat) : ∀ L : List β,
    (∀ c, c ∈ L → 9 * g c + h c ≤ f c) →
    9 * sumL (L.map g) + sumL (L.map h) ≤ sumL (L.map f)
  | [], _ => Nat.le_refl 0
  | c :: t, hyp => by
    have ih := sumL_add_le f g h t (fun c' hc' => hyp c' (List.mem_cons_of_mem _ hc'))
    have h0 := hyp c List.mem_cons_self
    rw [List.map_cons, List.map_cons, List.map_cons, sumL_cons, sumL_cons, sumL_cons]
    omega

/-- `I ≥ D1 + D2` holds for every pair of functions `d0`, `d` (it is a tautology:
a minimum of sums is at least the sum of the minima). -/
theorem I_ge_D1_add_D2 (d0 : Nat → Nat) (d : Nat → Nat → Nat) :
    9 * SD1 d0 + SD2 d ≤ SI d0 d :=
  sumL_add_le
    (fun c => minL ((pureStates c).map fun s => 9 * d0 s + sumL ((pureStates c).map fun f => d s f)))
    (fun c => minL ((pureStates c).map d0))
    (fun c => minL ((pureStates c).map fun s => sumL ((pureStates c).map fun f => d s f)))
    labelings
    (fun c _ => minL_add_le d0 (fun s => sumL ((pureStates c).map fun f => d s f)) (pureStates c))

/-- The hypotheses of `toy_sums` are satisfiable: the computed distances are true distances. -/
theorem toy_dist_exists : ∃ (d0 : Nat → Nat) (d : Nat → Nat → Nat),
    (∀ c, c ∈ labelings → ∀ s, s ∈ pureStates c → IsDist S0 s (d0 s)) ∧
    (∀ c, c ∈ labelings → ∀ s, s ∈ pureStates c → ∀ f, f ∈ pureStates c →
      IsDist s f (d s f)) :=
  ⟨d0c, dPc, dist0_ok, distP_ok⟩

/-- **Toy, N = 8, K = 2.**  `D1 = 8/7`, `D2 = 4/3`, `J = 244/105`, `I = 52/21`,
`J < D1 + D2` (per-stage optima do not add under free control) and `I = D1 + D2`.
There are 70 labellings and 9 equally likely final states per labelling. -/
theorem toy_N8 (d0 : Nat → Nat) (d : Nat → Nat → Nat)
    (h0 : ∀ c, c ∈ labelings → ∀ s, s ∈ pureStates c → IsDist S0 s (d0 s))
    (h : ∀ c, c ∈ labelings → ∀ s, s ∈ pureStates c → ∀ f, f ∈ pureStates c →
      IsDist s f (d s f)) :
    (SD1 d0 : ℚ) / 70 = 8 / 7 ∧ (SD2 d : ℚ) / 630 = 4 / 3 ∧
    (SJ d0 d : ℚ) / 630 = 244 / 105 ∧ (SI d0 d : ℚ) / 630 = 52 / 21 ∧
    (SJ d0 d : ℚ) / 630 < (SD1 d0 : ℚ) / 70 + (SD2 d : ℚ) / 630 ∧
    (SI d0 d : ℚ) / 630 = (SD1 d0 : ℚ) / 70 + (SD2 d : ℚ) / 630 := by
  obtain ⟨a1, a2, a3, _, a5⟩ := toy_sums d0 d h0 h
  rw [a1, a2, a3, a5]
  norm_num

end Toy

end V65.INDKNOW

#print axioms V65.INDKNOW.KNOW
#print axioms V65.INDKNOW.KNOW_cond_prob
#print axioms V65.INDKNOW.KNOW_fiber_card
#print axioms V65.INDKNOW.labelDriven_know
#print axioms V65.INDKNOW.bucket_fold_invariant
#print axioms V65.INDKNOW.PRE_violates_IND
#print axioms V65.INDKNOW.PRE_fiber_card_lt
#print axioms V65.INDKNOW.PRE_cond_prob_zero
#print axioms V65.INDKNOW.PRE_total
#print axioms V65.INDKNOW.additive_sum_exceeds
#print axioms V65.INDKNOW.Toy.toy_N8
#print axioms V65.INDKNOW.Toy.toy_sums
#print axioms V65.INDKNOW.Toy.toy_dist_exists
#print axioms V65.INDKNOW.Toy.stage2_cost_const
#print axioms V65.INDKNOW.Toy.I_ge_D1_add_D2
#print axioms V65.INDKNOW.KNOW_placement_count
#print axioms V65.INDKNOW.KNOW_class_card
#print axioms V65.INDKNOW.PRE_first_stage
#print axioms V65.INDKNOW.PRE_later_stage_R1
