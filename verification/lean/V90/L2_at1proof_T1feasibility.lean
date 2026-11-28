import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic

/-!
# V90, auditor `a_t1_proof`, claim T1-feasibility (Theorem F and Theorem R+ of the audit note)

Abstract envelope-and-capacity problem.  Records `R` (a finite type) carry codes
`code : R → α`.  Terminals `T` (a finite type) have envelopes `E : T → Set α` and capacities
`cap : T → ℕ` (zero and unequal capacities are allowed; equal envelopes are allowed).  A valid
assignment is `f : R → T` with `code r ∈ E (f r)` for every record and exactly `cap t` records
sent to every terminal `t` (`Valid`).

* `supply code I`  = `c(I)` = number of records with code in `I`.
* `demand E cap I` = `d(I)` = sum of the capacities of the terminals with `E t ⊆ I`.
* `Laminar E`: any two envelopes are nested or disjoint.
* `Tight code E cap I`: `c(I) = d(I)`.

The root (the whole code domain) is not a separate object here: its supply is the number of
records and its demand is the total capacity (`supply_univ`, `demand_univ`, and
`supply_of_forall_mem`, `demand_of_forall_subset` for an explicit domain `D`).

Main statements (all deterministic; no probability and no running time):

* `demand_le_supply_of_valid`, `card_eq_total_of_valid` (necessity; no laminarity is used and
  the inequality holds at every set `I`, node or not).
* `exists_valid_of_node_inequalities` (sufficiency, by Hall's theorem on unit slots, through
  `laminar_union_bound`).
* `valid_iff_node_inequalities` (Theorem F).
* `no_stray_record`, `demand_le_supply_all_sets` (two consequences named in the note).
* `assigned_inside_of_tight` (a tight set forces containment).
* `feasible_label_iff` (Theorem R+, the exact feasible-label rule, with the hypothesis
  `1 ≤ cap j` that the audit added), `feasible_label_iff_smallest_tight` (the same rule
  phrased with the smallest tight node), `exists_smallest_tight_node` (on a feasible laminar
  instance that node exists and is an envelope, so no virtual root is needed in the rule).
* `zero_capacity_counterexample` (the rule without `1 ≤ cap j` is false).
* `dyadic_laminar` (aligned dyadic intervals `[G 2^a, (G+1) 2^a)` form a laminar family, so
  every statement applies to the projected envelopes of the count certificate).

Not in this file: the projection lemma, the sweep, the persistent versions, the raw-endpoint
search and every cost statement of target T1.  Nothing here is a sorting or running-time claim.
-/

namespace V90.T1Feasibility

open Finset

noncomputable section

open Classical

variable {α : Type*} {R : Type*} {T : Type*} [Fintype R] [Fintype T]

/-- `c(I)`: the number of records whose code lies in `I`. -/
def supply (code : R → α) (I : Set α) : ℕ :=
  (univ.filter fun r => code r ∈ I).card

/-- The terminals whose envelope is contained in `I`. -/
def below (E : T → Set α) (I : Set α) : Finset T :=
  univ.filter fun t => E t ⊆ I

/-- `d(I)`: the total capacity of the terminals whose envelope is contained in `I`. -/
def demand (E : T → Set α) (cap : T → ℕ) (I : Set α) : ℕ :=
  ∑ t ∈ below E I, cap t

/-- Any two envelopes are nested or disjoint. -/
def Laminar (E : T → Set α) : Prop :=
  ∀ s t, E s ⊆ E t ∨ E t ⊆ E s ∨ Disjoint (E s) (E t)

/-- A valid assignment: every record goes to a terminal whose envelope contains its code, and
terminal `t` receives exactly `cap t` records. -/
def Valid (code : R → α) (E : T → Set α) (cap : T → ℕ) (f : R → T) : Prop :=
  (∀ r, code r ∈ E (f r)) ∧ ∀ t, (univ.filter fun r => f r = t).card = cap t

/-- `I` is tight: `c(I) = d(I)`. -/
def Tight (code : R → α) (E : T → Set α) (cap : T → ℕ) (I : Set α) : Prop :=
  supply code I = demand E cap I

variable {code : R → α} {E : T → Set α} {cap : T → ℕ}

/-! ### The root -/

theorem supply_univ (code : R → α) : supply code Set.univ = Fintype.card R := by
  simp [supply]

theorem demand_univ (E : T → Set α) (cap : T → ℕ) : demand E cap Set.univ = ∑ t, cap t := by
  simp [demand, below]

/-- If every code lies in the domain `D`, the supply of `D` is the number of records. -/
theorem supply_of_forall_mem (code : R → α) (D : Set α) (h : ∀ r, code r ∈ D) :
    supply code D = Fintype.card R := by
  simp [supply, h]

/-- If every envelope lies in the domain `D`, the demand of `D` is the total capacity. -/
theorem demand_of_forall_subset (E : T → Set α) (cap : T → ℕ) (D : Set α) (h : ∀ t, E t ⊆ D) :
    demand E cap D = ∑ t, cap t := by
  simp [demand, below, h]

/-! ### Necessity -/

/-- The records sent to terminals inside `I` number exactly `d(I)`. -/
theorem assigned_below_card {f : R → T} (hf : Valid code E cap f) (I : Set α) :
    (univ.filter fun r => f r ∈ below E I).card = demand E cap I := by
  unfold demand
  rw [Finset.card_eq_sum_card_fiberwise (f := f) (s := univ.filter fun r => f r ∈ below E I)
    (t := below E I) (fun r hr => (mem_filter.1 (Finset.mem_coe.1 hr)).2)]
  apply Finset.sum_congr rfl
  intro t ht
  rw [← hf.2 t]
  congr 1
  ext r
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨h ▸ ht, h⟩

/-- Necessity of the inequality, at every set `I` (nodes and non-nodes alike). -/
theorem demand_le_supply_of_valid {f : R → T} (hf : Valid code E cap f) (I : Set α) :
    demand E cap I ≤ supply code I := by
  rw [← assigned_below_card hf I]
  apply Finset.card_le_card
  intro r hr
  simp only [mem_filter, mem_univ, true_and, below] at hr ⊢
  exact hr (hf.1 r)

/-- Necessity of root equality: the number of records is the total capacity. -/
theorem card_eq_total_of_valid {f : R → T} (hf : Valid code E cap f) :
    Fintype.card R = ∑ t, cap t := by
  rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := f) (t := univ)
    (fun _ _ => mem_univ _)]
  exact Finset.sum_congr rfl fun t _ => hf.2 t

/-! ### Sufficiency -/

/-- The terminals whose envelope lies inside the envelope of some member of `A`. -/
def downset (E : T → Set α) (A : Finset T) : Finset T :=
  univ.filter fun t => ∃ a ∈ A, E t ⊆ E a

/-- The records whose code lies in the envelope of some member of `A`. -/
def covered (code : R → α) (E : T → Set α) (A : Finset T) : Finset R :=
  univ.filter fun r => ∃ a ∈ A, code r ∈ E a

/-- Core of Hall's condition.  In a laminar family with `c ≥ d` at every envelope, the records
adjacent to a set `A` of terminals number at least the total capacity below `A`. -/
theorem laminar_union_bound (hlam : Laminar E)
    (hnode : ∀ t, demand E cap (E t) ≤ supply code (E t)) (A : Finset T) :
    ∑ t ∈ downset E A, cap t ≤ (covered code E A).card := by
  induction A using Finset.strongInduction with
  | H s ih =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · simp [downset, covered]
    by_cases hcase : ∃ b ∈ s, b ≠ a ∧ E a ⊆ E b
    · obtain ⟨b, hb, hba, hab⟩ := hcase
      have h1 : downset E s = downset E (s.erase a) := by
        ext t
        simp only [downset, mem_filter, mem_univ, true_and, mem_erase]
        constructor
        · rintro ⟨c, hc, hct⟩
          by_cases hca : c = a
          · exact ⟨b, ⟨hba, hb⟩, hct.trans (hca ▸ hab)⟩
          · exact ⟨c, ⟨hca, hc⟩, hct⟩
        · rintro ⟨c, ⟨_, hc⟩, hct⟩
          exact ⟨c, hc, hct⟩
      have h2 : covered code E s = covered code E (s.erase a) := by
        ext r
        simp only [covered, mem_filter, mem_univ, true_and, mem_erase]
        constructor
        · rintro ⟨c, hc, hct⟩
          by_cases hca : c = a
          · exact ⟨b, ⟨hba, hb⟩, hab (hca ▸ hct)⟩
          · exact ⟨c, ⟨hca, hc⟩, hct⟩
        · rintro ⟨c, ⟨_, hc⟩, hct⟩
          exact ⟨c, hc, hct⟩
      rw [h1, h2]
      exact ih _ (Finset.erase_ssubset ha)
    · push Not at hcase
      have hA2 : s.filter (fun b => ¬ E b ⊆ E a) ⊂ s := by
        refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.filter_subset _ _, fun h => ?_⟩
        have : a ∈ s.filter (fun b => ¬ E b ⊆ E a) := by
          rw [h]
          exact ha
        exact (mem_filter.1 this).2 subset_rfl
      have hdisj : ∀ b ∈ s.filter (fun b => ¬ E b ⊆ E a), Disjoint (E b) (E a) := by
        intro b hb
        obtain ⟨hbs, hnb⟩ := mem_filter.1 hb
        have hba : b ≠ a := fun h => hnb (h ▸ subset_rfl)
        rcases hlam b a with h | h | h
        · exact absurd h hnb
        · exact absurd h (hcase b hbs hba)
        · exact h
      have hsub : downset E s ⊆ downset E (s.filter (fun b => ¬ E b ⊆ E a)) ∪ below E (E a) := by
        intro t ht
        simp only [downset, below, mem_filter, mem_univ, true_and, mem_union] at ht ⊢
        obtain ⟨c, hc, hct⟩ := ht
        by_cases hca : E c ⊆ E a
        · exact Or.inr (hct.trans hca)
        · exact Or.inl ⟨c, ⟨hc, hca⟩, hct⟩
      have hcov : covered code E (s.filter (fun b => ¬ E b ⊆ E a)) ∪
          (univ.filter fun r => code r ∈ E a) ⊆ covered code E s := by
        intro r hr
        simp only [covered, mem_filter, mem_univ, true_and, mem_union] at hr ⊢
        rcases hr with ⟨c, ⟨hc, _⟩, hrc⟩ | hr
        · exact ⟨c, hc, hrc⟩
        · exact ⟨a, ha, hr⟩
      have hd : Disjoint (covered code E (s.filter (fun b => ¬ E b ⊆ E a)))
          (univ.filter fun r => code r ∈ E a) := by
        rw [Finset.disjoint_left]
        intro r hr1 hr2
        simp only [covered, mem_filter, mem_univ, true_and] at hr1 hr2
        obtain ⟨c, hc, hrc⟩ := hr1
        exact Set.disjoint_left.1 (hdisj c (mem_filter.2 hc)) hrc hr2
      have hih := ih _ hA2
      have hna := hnode a
      have hunion := Finset.sum_union_inter
        (s₁ := downset E (s.filter (fun b => ¬ E b ⊆ E a))) (s₂ := below E (E a)) (f := cap)
      have h1 : ∑ t ∈ downset E s, cap t ≤
          ∑ t ∈ downset E (s.filter (fun b => ¬ E b ⊆ E a)) ∪ below E (E a), cap t :=
        Finset.sum_le_sum_of_subset hsub
      have h2 := Finset.card_le_card hcov
      rw [Finset.card_union_of_disjoint hd] at h2
      unfold demand supply at hna
      omega

/-- The unit slots: terminal `t` is split into `cap t` slots. -/
abbrev Slot (cap : T → ℕ) : Type _ := Σ t : T, Fin (cap t)

theorem card_slot (cap : T → ℕ) : Fintype.card (Slot cap) = ∑ t, cap t := by
  simp [Slot]

theorem card_slot_fiber (cap : T → ℕ) (t : T) :
    (univ.filter fun s : Slot cap => s.1 = t).card = cap t := by
  have h : (univ.filter fun s : Slot cap => s.1 = t) =
      ({t} : Finset T).sigma (fun t' => (univ : Finset (Fin (cap t')))) := by
    ext s
    simp
  rw [h, Finset.card_sigma]
  simp

/-- Sufficiency (Theorem F, "if" direction): in a laminar family, the node inequalities and
root equality give a valid assignment. -/
theorem exists_valid_of_node_inequalities (hlam : Laminar E)
    (hnode : ∀ t, demand E cap (E t) ≤ supply code (E t))
    (hroot : Fintype.card R = ∑ t, cap t) : ∃ f : R → T, Valid code E cap f := by
  have hall : ∀ S : Finset (Slot cap),
      S.card ≤ (S.biUnion fun s => univ.filter fun r => code r ∈ E s.1).card := by
    intro S
    have h1 : S.card ≤ ∑ t ∈ S.image Sigma.fst, cap t := by
      have hsub : S ⊆ (S.image Sigma.fst).sigma (fun t => (univ : Finset (Fin (cap t)))) := by
        intro s hs
        simp only [Finset.mem_sigma, mem_univ, and_true]
        exact Finset.mem_image_of_mem _ hs
      calc S.card ≤ ((S.image Sigma.fst).sigma
              (fun t => (univ : Finset (Fin (cap t))))).card := Finset.card_le_card hsub
        _ = ∑ t ∈ S.image Sigma.fst, cap t := by simp [Finset.card_sigma]
    have h2 : ∑ t ∈ S.image Sigma.fst, cap t ≤ ∑ t ∈ downset E (S.image Sigma.fst), cap t := by
      apply Finset.sum_le_sum_of_subset
      intro t ht
      simp only [downset, mem_filter, mem_univ, true_and]
      exact ⟨t, ht, subset_rfl⟩
    have h3 := laminar_union_bound (code := code) hlam hnode (S.image Sigma.fst)
    have h4 : covered code E (S.image Sigma.fst) =
        S.biUnion fun s => univ.filter fun r => code r ∈ E s.1 := by
      ext r
      simp only [covered, mem_filter, mem_univ, true_and, mem_image, mem_biUnion]
      constructor
      · rintro ⟨a, ⟨s, hs, rfl⟩, hr⟩
        exact ⟨s, hs, hr⟩
      · rintro ⟨s, hs, hr⟩
        exact ⟨s.1, ⟨s, hs, rfl⟩, hr⟩
    rw [h4] at h3
    omega
  obtain ⟨g, hginj, hg⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective
    (fun s : Slot cap => univ.filter fun r => code r ∈ E s.1)).1 hall
  have hcard : Fintype.card (Slot cap) = Fintype.card R := by rw [card_slot, hroot]
  have hbij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).2 ⟨hginj, hcard⟩
  refine ⟨fun r => ((Equiv.ofBijective g hbij).symm r).1, ?_, ?_⟩
  · intro r
    have h := hg ((Equiv.ofBijective g hbij).symm r)
    have hr : g ((Equiv.ofBijective g hbij).symm r) = r :=
      (Equiv.ofBijective g hbij).apply_symm_apply r
    rw [hr] at h
    exact (mem_filter.1 h).2
  · intro t
    rw [← card_slot_fiber cap t]
    refine Finset.card_bij (fun r _ => (Equiv.ofBijective g hbij).symm r) ?_ ?_ ?_
    · intro r hr
      simpa using hr
    · intro r₁ _ r₂ _ h
      exact (Equiv.ofBijective g hbij).symm.injective h
    · intro s hs
      refine ⟨(Equiv.ofBijective g hbij) s, ?_, by simp⟩
      simpa using hs

/-- **Theorem F.**  In a laminar family a valid assignment exists if and only if `c(I) ≥ d(I)`
at every envelope node and the number of records equals the total capacity (root equality). -/
theorem valid_iff_node_inequalities (hlam : Laminar E) :
    (∃ f : R → T, Valid code E cap f) ↔
      (∀ t, demand E cap (E t) ≤ supply code (E t)) ∧ Fintype.card R = ∑ t, cap t := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨fun t => demand_le_supply_of_valid hf (E t), card_eq_total_of_valid hf⟩
  · rintro ⟨hnode, hroot⟩
    exact exists_valid_of_node_inequalities hlam hnode hroot

/-- Theorem F with the root written as an explicit node `D` (the whole code domain). -/
theorem valid_iff_node_inequalities_domain (hlam : Laminar E) (D : Set α)
    (hcode : ∀ r, code r ∈ D) (henv : ∀ t, E t ⊆ D) :
    (∃ f : R → T, Valid code E cap f) ↔
      (∀ t, demand E cap (E t) ≤ supply code (E t)) ∧ supply code D = demand E cap D := by
  rw [valid_iff_node_inequalities hlam, supply_of_forall_mem code D hcode,
    demand_of_forall_subset E cap D henv]

/-- The node inequalities with root equality leave no record outside every envelope. -/
theorem no_stray_record (hlam : Laminar E)
    (hnode : ∀ t, demand E cap (E t) ≤ supply code (E t))
    (hroot : Fintype.card R = ∑ t, cap t) (r : R) : ∃ t, code r ∈ E t := by
  obtain ⟨f, hf⟩ := exists_valid_of_node_inequalities hlam hnode hroot
  exact ⟨f r, hf.1 r⟩

/-- The inequality at arbitrary sets (in particular at non-node dyadic intervals) follows from
the node inequalities and root equality. -/
theorem demand_le_supply_all_sets (hlam : Laminar E)
    (hnode : ∀ t, demand E cap (E t) ≤ supply code (E t))
    (hroot : Fintype.card R = ∑ t, cap t) (I : Set α) : demand E cap I ≤ supply code I := by
  obtain ⟨f, hf⟩ := exists_valid_of_node_inequalities hlam hnode hroot
  exact demand_le_supply_of_valid hf I

/-! ### The exact feasible-label rule -/

/-- A tight set forces containment: every record with code in a tight `I` is sent to a terminal
whose envelope lies inside `I`.  No laminarity is used. -/
theorem assigned_inside_of_tight {f : R → T} (hf : Valid code E cap f) {I : Set α}
    (ht : Tight code E cap I) {r : R} (hr : code r ∈ I) : E (f r) ⊆ I := by
  have hsub : (univ.filter fun r => f r ∈ below E I) ⊆ univ.filter fun r => code r ∈ I := by
    intro r hr
    simp only [mem_filter, mem_univ, true_and, below] at hr ⊢
    exact hr (hf.1 r)
  have hcard : (univ.filter fun r => code r ∈ I).card ≤
      (univ.filter fun r => f r ∈ below E I).card := by
    rw [assigned_below_card hf I]
    exact le_of_eq ht
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  have hr' : r ∈ univ.filter fun r => f r ∈ below E I := by
    rw [heq]
    simp [hr]
  simpa [below] using hr'

/-- Removing one record: counts over the remaining records. -/
theorem card_filter_subtype_ne (r₀ : R) (P : R → Prop) :
    (univ.filter fun r' : {r : R // r ≠ r₀} => P r'.1).card + (if P r₀ then 1 else 0) =
      (univ.filter P).card := by
  have h : (univ.filter fun r' : {r : R // r ≠ r₀} => P r'.1).map
      (Function.Embedding.subtype _) = (univ.filter P).erase r₀ := by
    ext r
    simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coe_subtype,
      mem_erase]
    constructor
    · rintro ⟨⟨r', hr'⟩, hP, rfl⟩
      exact ⟨hr', hP⟩
    · rintro ⟨hne, hP⟩
      exact ⟨⟨r, hne⟩, hP, rfl⟩
  have h2 := congrArg Finset.card h
  rw [Finset.card_map] at h2
  rw [h2]
  split_ifs with hp
  · exact Finset.card_erase_add_one (by simp [hp])
  · rw [Finset.erase_eq_of_notMem (by simp [hp])]
    rfl

/-- Necessity in Theorem R+: a feasible label has positive capacity, its envelope contains the
code, and the envelope lies inside every tight set containing the code. -/
theorem rule_of_feasible_label {f : R → T} (hf : Valid code E cap f) (r₀ : R) :
    1 ≤ cap (f r₀) ∧ code r₀ ∈ E (f r₀) ∧
      ∀ I : Set α, code r₀ ∈ I → Tight code E cap I → E (f r₀) ⊆ I := by
  refine ⟨?_, hf.1 r₀, fun I hI ht => assigned_inside_of_tight hf ht hI⟩
  rw [← hf.2 (f r₀)]
  exact Finset.card_pos.2 ⟨r₀, by simp⟩

/-- Sufficiency in Theorem R+: on a feasible laminar instance, a terminal of positive capacity
whose envelope contains the code and lies inside every tight envelope node containing the code
is a feasible label. -/
theorem feasible_label_of_rule (hlam : Laminar E) (hfeas : ∃ f : R → T, Valid code E cap f)
    (r₀ : R) (j : T) (hcap : 1 ≤ cap j) (hy : code r₀ ∈ E j)
    (hmin : ∀ t, code r₀ ∈ E t → Tight code E cap (E t) → E j ⊆ E t) :
    ∃ f : R → T, Valid code E cap f ∧ f r₀ = j := by
  obtain ⟨f₀, hf₀⟩ := hfeas
  have hcap' : ∀ t, cap t = Function.update cap j (cap j - 1) t + if t = j then 1 else 0 := by
    intro t
    by_cases h : t = j
    · subst h
      simp only [Function.update_self, ite_true]
      omega
    · simp [h]
  have hs : ∀ I : Set α, supply (fun r' : {r : R // r ≠ r₀} => code r'.1) I +
      (if code r₀ ∈ I then 1 else 0) = supply code I :=
    fun I => card_filter_subtype_ne r₀ (fun r => code r ∈ I)
  have hd : ∀ I : Set α, demand E (Function.update cap j (cap j - 1)) I +
      (if E j ⊆ I then 1 else 0) = demand E cap I := by
    intro I
    unfold demand
    rw [Finset.sum_congr rfl (fun t _ => hcap' t), Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp [below]
  have hnode' : ∀ t, demand E (Function.update cap j (cap j - 1)) (E t) ≤
      supply (fun r' : {r : R // r ≠ r₀} => code r'.1) (E t) := by
    intro t
    have h1 := hs (E t)
    have h2 := hd (E t)
    have h3 := demand_le_supply_of_valid hf₀ (E t)
    by_cases hyt : code r₀ ∈ E t
    · by_cases hjt : E j ⊆ E t
      · simp only [hyt, hjt, ite_true] at h1 h2
        omega
      · have hstrict : demand E cap (E t) < supply code (E t) :=
          lt_of_le_of_ne h3 fun heq => hjt (hmin t hyt heq.symm)
        simp only [hyt, hjt, ite_true, ite_false] at h1 h2
        omega
    · simp only [hyt, ite_false] at h1
      split_ifs at h2 <;> omega
  have hroot' : Fintype.card {r : R // r ≠ r₀} =
      ∑ t, Function.update cap j (cap j - 1) t := by
    have h1 := hs Set.univ
    have h2 := hd Set.univ
    have h3 := card_eq_total_of_valid hf₀
    rw [supply_univ, supply_univ] at h1
    rw [demand_univ, demand_univ] at h2
    simp only [Set.mem_univ, Set.subset_univ, ite_true] at h1 h2
    omega
  obtain ⟨f', hf'⟩ := exists_valid_of_node_inequalities hlam hnode' hroot'
  refine ⟨fun r => if h : r = r₀ then j else f' ⟨r, h⟩, ⟨?_, ?_⟩, by simp⟩
  · intro r
    by_cases h : r = r₀
    · simp only [h, ↓reduceDIte]
      exact hy
    · simp only [h, ↓reduceDIte]
      exact hf'.1 ⟨r, h⟩
  · intro t
    have hc := card_filter_subtype_ne r₀
      (fun r => (if h : r = r₀ then j else f' ⟨r, h⟩) = t)
    have hfil : (univ.filter fun r' : {r : R // r ≠ r₀} =>
        (if h : r'.1 = r₀ then j else f' ⟨r'.1, h⟩) = t) = univ.filter fun r' => f' r' = t := by
      apply Finset.filter_congr
      intro r' _
      simp [r'.2]
    rw [hfil, hf'.2 t] at hc
    simp only [↓reduceDIte] at hc
    rw [← hc, hcap' t]
    simp [eq_comm]

/-- **Theorem R+ (exact feasible-label rule).**  On a feasible laminar instance, terminal `j`
is a feasible label for record `r₀` if and only if `cap j ≥ 1`, the code of `r₀` lies in the
envelope of `j`, and that envelope lies inside every tight envelope node containing the code
(equivalently, inside the smallest one; see `feasible_label_iff_smallest_tight`). -/
theorem feasible_label_iff (hlam : Laminar E) (hfeas : ∃ f : R → T, Valid code E cap f)
    (r₀ : R) (j : T) :
    (∃ f : R → T, Valid code E cap f ∧ f r₀ = j) ↔
      1 ≤ cap j ∧ code r₀ ∈ E j ∧
        ∀ t, code r₀ ∈ E t → Tight code E cap (E t) → E j ⊆ E t := by
  constructor
  · rintro ⟨f, hf, rfl⟩
    obtain ⟨h1, h2, h3⟩ := rule_of_feasible_label hf r₀
    exact ⟨h1, h2, fun t ht htt => h3 (E t) ht htt⟩
  · rintro ⟨h1, h2, h3⟩
    exact feasible_label_of_rule hlam hfeas r₀ j h1 h2 h3

/-- The rule phrased with the smallest tight node `E tstar` containing the code. -/
theorem feasible_label_iff_smallest_tight (hlam : Laminar E)
    (hfeas : ∃ f : R → T, Valid code E cap f) (r₀ : R) (j : T) (tstar : T)
    (hmem : code r₀ ∈ E tstar) (htight : Tight code E cap (E tstar))
    (hsmall : ∀ t, code r₀ ∈ E t → Tight code E cap (E t) → E tstar ⊆ E t) :
    (∃ f : R → T, Valid code E cap f ∧ f r₀ = j) ↔
      1 ≤ cap j ∧ code r₀ ∈ E j ∧ E j ⊆ E tstar := by
  rw [feasible_label_iff hlam hfeas r₀ j]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, h3 tstar hmem htight⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun t ht htt => h3.trans (hsmall t ht htt)⟩

omit [Fintype T] in
/-- A nonempty finite chain of envelopes has a smallest member. -/
theorem exists_min_of_chain (F : T → Set α) (S : Finset T) (hS : S.Nonempty)
    (hchain : ∀ s ∈ S, ∀ t ∈ S, F s ⊆ F t ∨ F t ⊆ F s) : ∃ m ∈ S, ∀ t ∈ S, F m ⊆ F t := by
  induction S using Finset.induction_on with
  | empty => exact absurd hS (by simp)
  | insert a S _ ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨a, by simp, by simp⟩
    · obtain ⟨m, hm, hmin⟩ := ih hne
        (fun s hs t ht => hchain s (mem_insert_of_mem hs) t (mem_insert_of_mem ht))
      rcases hchain a (mem_insert_self a S) m (mem_insert_of_mem hm) with h | h
      · refine ⟨a, mem_insert_self a S, fun t ht => ?_⟩
        rcases mem_insert.1 ht with rfl | ht
        · exact subset_rfl
        · exact h.trans (hmin t ht)
      · refine ⟨m, mem_insert_of_mem hm, fun t ht => ?_⟩
        rcases mem_insert.1 ht with rfl | ht
        · exact h
        · exact hmin t ht

omit [Fintype T] in
/-- The envelopes containing a fixed code form a chain. -/
theorem chain_of_mem (hlam : Laminar E) {y : α} {s t : T} (hs : y ∈ E s) (ht : y ∈ E t) :
    E s ⊆ E t ∨ E t ⊆ E s := by
  rcases hlam s t with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact absurd ht (Set.disjoint_left.1 h hs)

/-- On a feasible laminar instance the largest envelope containing a record's code is tight. -/
theorem exists_tight_node (hlam : Laminar E) {f : R → T} (hf : Valid code E cap f) (r₀ : R) :
    ∃ t, code r₀ ∈ E t ∧ Tight code E cap (E t) := by
  obtain ⟨m, hm, hmax⟩ := exists_min_of_chain (fun t => (E t)ᶜ)
    (univ.filter fun t => code r₀ ∈ E t) ⟨f r₀, by simp [hf.1 r₀]⟩
    (by
      intro s hs t ht
      rcases chain_of_mem hlam (mem_filter.1 hs).2 (mem_filter.1 ht).2 with h | h
      · exact Or.inr (Set.compl_subset_compl.2 h)
      · exact Or.inl (Set.compl_subset_compl.2 h))
  have hm' : code r₀ ∈ E m := (mem_filter.1 hm).2
  refine ⟨m, hm', le_antisymm ?_ (demand_le_supply_of_valid hf (E m))⟩
  rw [← assigned_below_card hf (E m)]
  apply Finset.card_le_card
  intro r hr
  simp only [mem_filter, mem_univ, true_and, below] at hr ⊢
  rcases chain_of_mem hlam hr (hf.1 r) with h | h
  · exact Set.compl_subset_compl.1 (hmax (f r) (by simp [h hm']))
  · exact h

/-- On a feasible laminar instance the smallest tight node containing a record's code exists
and is an envelope node. -/
theorem exists_smallest_tight_node (hlam : Laminar E) {f : R → T} (hf : Valid code E cap f)
    (r₀ : R) :
    ∃ tstar, code r₀ ∈ E tstar ∧ Tight code E cap (E tstar) ∧
      ∀ t, code r₀ ∈ E t → Tight code E cap (E t) → E tstar ⊆ E t := by
  obtain ⟨t₀, ht₀, htt₀⟩ := exists_tight_node hlam hf r₀
  obtain ⟨m, hm, hmin⟩ := exists_min_of_chain E
    (univ.filter fun t => code r₀ ∈ E t ∧ Tight code E cap (E t)) ⟨t₀, by simp [ht₀, htt₀]⟩
    (fun s hs t ht => chain_of_mem hlam (mem_filter.1 hs).2.1 (mem_filter.1 ht).2.1)
  exact ⟨m, (mem_filter.1 hm).2.1, (mem_filter.1 hm).2.2,
    fun t ht htt => hmin t (by simp [ht, htt])⟩

end

/-! ### The hypothesis `1 ≤ cap j` cannot be dropped -/

/-- Counterexample of the audit note.  One code, one record, two terminals `false`, `true` with
the same envelope and capacities `0`, `1`.  The instance is laminar and feasible, the envelope
of `false` contains the code and lies inside every tight node containing it, and `false` is not
a feasible label. -/
theorem zero_capacity_counterexample :
    ∃ (code : Unit → Unit) (E : Bool → Set Unit) (cap : Bool → ℕ),
      Laminar E ∧ (∃ f, Valid code E cap f) ∧
      (code () ∈ E false ∧ ∀ t, code () ∈ E t → Tight code E cap (E t) → E false ⊆ E t) ∧
      ¬ ∃ f, Valid code E cap f ∧ f () = false := by
  refine ⟨fun _ => (), fun _ => Set.univ, fun b => if b then 1 else 0, ?_, ?_, ?_, ?_⟩
  · intro s t
    exact Or.inl subset_rfl
  · refine ⟨fun _ => true, fun _ => Set.mem_univ _, fun t => ?_⟩
    cases t <;> simp
  · exact ⟨Set.mem_univ _, fun _ _ _ => subset_rfl⟩
  · rintro ⟨f, hf, hfalse⟩
    have h := (rule_of_feasible_label hf ()).1
    rw [hfalse] at h
    simp at h

/-! ### Aligned dyadic intervals are laminar -/

theorem mem_dyadic_iff (G a x : ℕ) :
    x ∈ Set.Ico (G * 2 ^ a) ((G + 1) * 2 ^ a) ↔ x / 2 ^ a = G := by
  have hpos : 0 < 2 ^ a := by positivity
  rw [Set.mem_Ico, ← Nat.le_div_iff_mul_le hpos, ← Nat.div_lt_iff_lt_mul hpos]
  omega

theorem dyadic_nested_or_disjoint (G a H b : ℕ) (hab : a ≤ b) :
    Set.Ico (G * 2 ^ a) ((G + 1) * 2 ^ a) ⊆ Set.Ico (H * 2 ^ b) ((H + 1) * 2 ^ b) ∨
      Disjoint (Set.Ico (G * 2 ^ a) ((G + 1) * 2 ^ a))
        (Set.Ico (H * 2 ^ b) ((H + 1) * 2 ^ b)) := by
  have key : ∀ x, x / 2 ^ b = x / 2 ^ a / 2 ^ (b - a) := by
    intro x
    rw [Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_cancel' hab]
  by_cases h : G / 2 ^ (b - a) = H
  · left
    intro x hx
    rw [mem_dyadic_iff] at hx ⊢
    rw [key, hx, h]
  · right
    rw [Set.disjoint_left]
    intro x hx hx'
    rw [mem_dyadic_iff] at hx hx'
    rw [key, hx] at hx'
    exact h hx'

/-- A family of aligned dyadic intervals `[G t · 2^(a t), (G t + 1) · 2^(a t))` is laminar. -/
theorem dyadic_laminar {T : Type*} (G a : T → ℕ) :
    Laminar (fun t => Set.Ico (G t * 2 ^ a t) ((G t + 1) * 2 ^ a t)) := by
  intro s t
  rcases le_total (a s) (a t) with h | h
  · rcases dyadic_nested_or_disjoint (G s) (a s) (G t) (a t) h with h' | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inr h')
  · rcases dyadic_nested_or_disjoint (G t) (a t) (G s) (a s) h with h' | h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr h'.symm)

/-- Theorem F for the count certificate: terminals with aligned dyadic envelopes. -/
theorem dyadic_valid_iff_node_inequalities {R T : Type*} [Fintype R] [Fintype T]
    (code : R → ℕ) (G a : T → ℕ) (cap : T → ℕ) :
    (∃ f : R → T, Valid code (fun t => Set.Ico (G t * 2 ^ a t) ((G t + 1) * 2 ^ a t)) cap f) ↔
      (∀ t, demand (fun t => Set.Ico (G t * 2 ^ a t) ((G t + 1) * 2 ^ a t)) cap
          (Set.Ico (G t * 2 ^ a t) ((G t + 1) * 2 ^ a t)) ≤
        supply code (Set.Ico (G t * 2 ^ a t) ((G t + 1) * 2 ^ a t))) ∧
      Fintype.card R = ∑ t, cap t :=
  valid_iff_node_inequalities (dyadic_laminar G a)

end V90.T1Feasibility

#print axioms V90.T1Feasibility.demand_le_supply_of_valid
#print axioms V90.T1Feasibility.card_eq_total_of_valid
#print axioms V90.T1Feasibility.laminar_union_bound
#print axioms V90.T1Feasibility.exists_valid_of_node_inequalities
#print axioms V90.T1Feasibility.valid_iff_node_inequalities
#print axioms V90.T1Feasibility.valid_iff_node_inequalities_domain
#print axioms V90.T1Feasibility.no_stray_record
#print axioms V90.T1Feasibility.demand_le_supply_all_sets
#print axioms V90.T1Feasibility.assigned_inside_of_tight
#print axioms V90.T1Feasibility.feasible_label_iff
#print axioms V90.T1Feasibility.feasible_label_iff_smallest_tight
#print axioms V90.T1Feasibility.exists_smallest_tight_node
#print axioms V90.T1Feasibility.zero_capacity_counterexample
#print axioms V90.T1Feasibility.dyadic_laminar
#print axioms V90.T1Feasibility.dyadic_valid_iff_node_inequalities
