import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic

/-!
# V90, auditor `a_t1_proof`, claim T1-feasible-rule (Theorem R+ and Lemma D of the audit note)

Self-contained file (it does not import the sibling file on Theorem F; the part of Theorem F
that the rule needs is proved again here, by Hall's theorem on unit slots).

Abstract envelope-and-capacity problem.  Records `R` (a finite type) carry codes
`code : R → α`.  Terminals `T` (a finite type) have envelopes `E : T → Set α` and capacities
`cap : T → ℕ`.  Zero capacities, unequal capacities and equal envelopes are all allowed.

* `supply code I`  = `c(I)` = number of records with code in `I`.
* `demand E cap I` = `d(I)` = sum of the capacities of the terminals with `E t ⊆ I`.
* `Laminar E`: any two envelopes are nested or disjoint.
* `Valid code E cap f`: `f` sends every record to a terminal whose envelope contains its code,
  and terminal `t` receives exactly `cap t` records.
* `Certificate code E cap`: `c(E t) ≥ d(E t)` at every envelope node and root equality
  (number of records = total capacity).  `certificate_iff_domain` rewrites root equality as
  `c(D) = d(D)` for an explicit root domain `D`.
* `Tight code E cap I`: `c(I) = d(I)`.
* `FeasibleLabel code E cap r₀ j`: some valid assignment sends the record `r₀` to `j`.
* `nodes E D`: the envelopes together with the root `D`.
* `IsSmallestTight code E cap 𝒞 y I`: `I` is in the class `𝒞`, contains `y`, is tight, and is
  contained in every tight member of `𝒞` that contains `y`.

Main statements (deterministic; no probability and no running time):

* `feasible_label_rule_root` (the referee-corrected sentence): on a laminar instance with the
  node inequalities and root equality, the feasible labels of a record with code `y` are exactly
  the terminals of positive capacity whose envelope contains `y` and lies inside the smallest
  tight node containing `y`.
* `feasible_label_rule` (the same, existence of the smallest tight node included; that node is
  an envelope of a positive-capacity terminal and it is the smallest tight set among all sets).
* `feasibleLabel_iff_of_isSmallestTight` (the same rule for any class `𝒞` of sets that
  contains the envelopes of the positive-capacity terminals: all nodes, pruned nodes, all
  dyadic intervals, all sets) and `isSmallestTight_eq_envelope` (Lemma D: the smallest tight
  member of such a class is an envelope node).
* `rule_as_written_counterexample` (the sentence without "of positive capacity" is false),
  `rule_as_written_iff_of_pos` (it is true when every capacity is at least 1),
  `rule_as_written_superset` and `rule_as_written_error_iff_zero_cap` (without the hypothesis
  the candidate set is a superset of the truth and its wrong members are exactly the
  zero-capacity terminals in it), `pruned_rule` (after removing zero-capacity terminals the
  rule is exact), `demand_prune` (removal does not change any demand).
* `dyadic_feasible_label_rule` (the rule for aligned dyadic envelopes, the count certificate).

Not in this file: the projection lemma, the sweep, the persistent versions, the raw-endpoint
search and every cost statement of target T1.  Nothing here is a sorting or running-time claim.
-/

namespace V90.T1FeasibleRule

open Finset

/-- Lean candidate 1 of the note (slack update).  If the supply drops by `[a]`, the demand by
`[b]`, `d ≤ c` held before, and `d + 1 ≤ c` held whenever `a` and not `b`, then `d' ≤ c'`. -/
theorem slack_update (c c' d d' : ℕ) (a b : Prop) [Decidable a] [Decidable b]
    (hc : c' + (if a then 1 else 0) = c) (hd : d' + (if b then 1 else 0) = d)
    (hle : d ≤ c) (hstrict : a → ¬ b → d + 1 ≤ c) : d' ≤ c' := by
  by_cases ha : a
  · by_cases hb : b
    · simp only [ha, hb, ite_true] at hc hd
      omega
    · have := hstrict ha hb
      simp only [ha, hb, ite_true, ite_false] at hc hd
      omega
  · simp only [ha, ite_false] at hc
    split_ifs at hd <;> omega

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

/-- The count certificate: `c ≥ d` at every envelope node and root equality. -/
def Certificate (code : R → α) (E : T → Set α) (cap : T → ℕ) : Prop :=
  (∀ t, demand E cap (E t) ≤ supply code (E t)) ∧ Fintype.card R = ∑ t, cap t

/-- `j` is a feasible label for the record `r₀`: some valid assignment sends `r₀` to `j`. -/
def FeasibleLabel (code : R → α) (E : T → Set α) (cap : T → ℕ) (r₀ : R) (j : T) : Prop :=
  ∃ f : R → T, Valid code E cap f ∧ f r₀ = j

/-- The nodes: the envelopes together with the root `D` (the whole code domain). -/
def nodes (E : T → Set α) (D : Set α) : Set (Set α) :=
  insert D (Set.range E)

/-- `I` is the smallest tight member of the class `𝒞` that contains `y`. -/
def IsSmallestTight (code : R → α) (E : T → Set α) (cap : T → ℕ) (𝒞 : Set (Set α)) (y : α)
    (I : Set α) : Prop :=
  I ∈ 𝒞 ∧ y ∈ I ∧ Tight code E cap I ∧ ∀ J ∈ 𝒞, y ∈ J → Tight code E cap J → I ⊆ J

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

/-- Root equality written at an explicit root node `D`. -/
theorem certificate_iff_domain (D : Set α) (hcode : ∀ r, code r ∈ D) (henv : ∀ t, E t ⊆ D) :
    Certificate code E cap ↔
      (∀ t, demand E cap (E t) ≤ supply code (E t)) ∧ supply code D = demand E cap D := by
  unfold Certificate
  rw [supply_of_forall_mem code D hcode, demand_of_forall_subset E cap D henv]

/-! ### Necessity of the node inequalities -/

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

theorem certificate_of_valid {f : R → T} (hf : Valid code E cap f) : Certificate code E cap :=
  ⟨fun t => demand_le_supply_of_valid hf (E t), card_eq_total_of_valid hf⟩

omit [Fintype T] in
/-- A terminal that receives a record has positive capacity. -/
theorem cap_pos_of_valid {f : R → T} (hf : Valid code E cap f) (r : R) : 1 ≤ cap (f r) := by
  rw [← hf.2 (f r)]
  exact Finset.card_pos.2 ⟨r, by simp⟩

/-! ### Sufficiency of the node inequalities (Hall on unit slots) -/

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
    · have hcase' : ∀ b ∈ s, b ≠ a → ¬ E a ⊆ E b := by
        intro b hb hba hab
        exact hcase ⟨b, hb, hba, hab⟩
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
        · exact absurd h (hcase' b hbs hba)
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

/-- Sufficiency in Theorem F: in a laminar family, the certificate gives a valid assignment. -/
theorem exists_valid_of_certificate (hlam : Laminar E) (hcert : Certificate code E cap) :
    ∃ f : R → T, Valid code E cap f := by
  obtain ⟨hnode, hroot⟩ := hcert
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

/-- **Theorem F** (used here as the definition of a feasible instance): in a laminar family the
certificate holds if and only if a valid assignment exists. -/
theorem certificate_iff_exists_valid (hlam : Laminar E) :
    Certificate code E cap ↔ ∃ f : R → T, Valid code E cap f :=
  ⟨exists_valid_of_certificate hlam, fun ⟨_, hf⟩ => certificate_of_valid hf⟩

/-! ### Necessity in the rule: a tight set forces containment -/

/-- Lean candidate 2 of the note.  Every record with code in a tight set `I` is sent to a
terminal whose envelope lies inside `I`.  No laminarity is used and `I` need not be a node. -/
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

/-- Necessity in Theorem R+: a feasible label has positive capacity, its envelope contains the
code, and the envelope lies inside every tight set containing the code. -/
theorem rule_of_feasibleLabel {r₀ : R} {j : T} (h : FeasibleLabel code E cap r₀ j) :
    1 ≤ cap j ∧ code r₀ ∈ E j ∧
      ∀ I : Set α, code r₀ ∈ I → Tight code E cap I → E j ⊆ I := by
  obtain ⟨f, hf, rfl⟩ := h
  exact ⟨cap_pos_of_valid hf r₀, hf.1 r₀, fun I hI ht => assigned_inside_of_tight hf ht hI⟩

/-! ### Sufficiency in the rule: delete the record and one unit of capacity -/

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

/-- Sufficiency in Theorem R+: on a feasible laminar instance, a terminal of positive capacity
whose envelope contains the code and lies inside every tight envelope node containing the code
is a feasible label. -/
theorem feasibleLabel_of_rule (hlam : Laminar E) (hcert : Certificate code E cap)
    (r₀ : R) (j : T) (hcap : 1 ≤ cap j) (hy : code r₀ ∈ E j)
    (hmin : ∀ t, code r₀ ∈ E t → Tight code E cap (E t) → E j ⊆ E t) :
    FeasibleLabel code E cap r₀ j := by
  have hcap' : ∀ t, cap t = Function.update cap j (cap j - 1) t + if t = j then 1 else 0 := by
    intro t
    by_cases h : t = j
    · subst h
      simp only [Function.update_self, ite_true]
      omega
    · simp [h]
  -- residual supplies and demands
  have hs : ∀ I : Set α, supply (fun r' : {r : R // r ≠ r₀} => code r'.1) I +
      (if code r₀ ∈ I then 1 else 0) = supply code I :=
    fun I => card_filter_subtype_ne r₀ (fun r => code r ∈ I)
  have hd : ∀ I : Set α, demand E (Function.update cap j (cap j - 1)) I +
      (if E j ⊆ I then 1 else 0) = demand E cap I := by
    intro I
    unfold demand
    rw [Finset.sum_congr rfl (fun t _ => hcap' t), Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp [below]
  -- a node loses slack only if it contains the code and not the envelope of `j`; such a node
  -- is not tight
  have hnode' : ∀ t, demand E (Function.update cap j (cap j - 1)) (E t) ≤
      supply (fun r' : {r : R // r ≠ r₀} => code r'.1) (E t) := fun t =>
    slack_update _ _ _ _ (code r₀ ∈ E t) (E j ⊆ E t) (hs (E t)) (hd (E t)) (hcert.1 t)
      (fun hyt hjt => Nat.succ_le_of_lt
        (lt_of_le_of_ne (hcert.1 t) fun heq => hjt (hmin t hyt heq.symm)))
  have hroot' : Fintype.card {r : R // r ≠ r₀} =
      ∑ t, Function.update cap j (cap j - 1) t := by
    have h1 := hs Set.univ
    have h2 := hd Set.univ
    have h3 := hcert.2
    rw [supply_univ, supply_univ] at h1
    rw [demand_univ, demand_univ] at h2
    simp only [Set.mem_univ, Set.subset_univ, ite_true] at h1 h2
    omega
  obtain ⟨f', hf'⟩ := exists_valid_of_certificate hlam ⟨hnode', hroot'⟩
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

/-- **Theorem R+**, form without a chosen smallest node: `j` is a feasible label for `r₀` if
and only if `cap j ≥ 1`, the code lies in the envelope of `j`, and that envelope lies inside
every tight envelope node containing the code. -/
theorem feasibleLabel_iff_forall_tight (hlam : Laminar E) (hcert : Certificate code E cap)
    (r₀ : R) (j : T) :
    FeasibleLabel code E cap r₀ j ↔
      1 ≤ cap j ∧ code r₀ ∈ E j ∧
        ∀ t, code r₀ ∈ E t → Tight code E cap (E t) → E j ⊆ E t := by
  constructor
  · intro h
    obtain ⟨h1, h2, h3⟩ := rule_of_feasibleLabel h
    exact ⟨h1, h2, fun t ht htt => h3 (E t) ht htt⟩
  · rintro ⟨h1, h2, h3⟩
    exact feasibleLabel_of_rule hlam hcert r₀ j h1 h2 h3

/-! ### The smallest tight node, and Lemma D -/

omit [Fintype T] in
/-- A nonempty finite chain of sets has a smallest member. -/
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

/-- **Lemma D.**  On a feasible laminar instance, every tight set `I` (a node or not) that
contains the code of a record contains a tight envelope of a positive-capacity terminal that
also contains that code. -/
theorem exists_tight_envelope_inside (hlam : Laminar E) {f : R → T} (hf : Valid code E cap f)
    (r₀ : R) {I : Set α} (hI : code r₀ ∈ I) (htI : Tight code E cap I) :
    ∃ t, 1 ≤ cap t ∧ code r₀ ∈ E t ∧ E t ⊆ I ∧ Tight code E cap (E t) := by
  obtain ⟨m, hm, hmax⟩ := exists_min_of_chain (fun t => (E t)ᶜ)
    (univ.filter fun t => 1 ≤ cap t ∧ code r₀ ∈ E t ∧ E t ⊆ I)
    ⟨f r₀, mem_filter.2 ⟨mem_univ _, cap_pos_of_valid hf r₀, hf.1 r₀,
      assigned_inside_of_tight hf htI hI⟩⟩
    (by
      intro s hs t ht
      rcases chain_of_mem hlam (mem_filter.1 hs).2.2.1 (mem_filter.1 ht).2.2.1 with h | h
      · exact Or.inr (Set.compl_subset_compl.2 h)
      · exact Or.inl (Set.compl_subset_compl.2 h))
  obtain ⟨hm1, hm2, hm3⟩ := (mem_filter.1 hm).2
  refine ⟨m, hm1, hm2, hm3, le_antisymm ?_ (demand_le_supply_of_valid hf (E m))⟩
  rw [← assigned_below_card hf (E m)]
  apply Finset.card_le_card
  intro r hr
  simp only [mem_filter, mem_univ, true_and, below] at hr ⊢
  rcases chain_of_mem hlam hr (hf.1 r) with h | h
  · exact Set.compl_subset_compl.1 (hmax (f r) (mem_filter.2 ⟨mem_univ _, cap_pos_of_valid hf r,
      h hm2, assigned_inside_of_tight hf htI (hm3 hr)⟩))
  · exact h

/-- On a feasible laminar instance the smallest tight node containing a record's code exists.
It is the envelope of a positive-capacity terminal and it is contained in every tight set that
contains the code (so it is the smallest tight set in every class that contains it). -/
theorem exists_smallest_tight (hlam : Laminar E) (hcert : Certificate code E cap) (r₀ : R) :
    ∃ tstar, 1 ≤ cap tstar ∧ code r₀ ∈ E tstar ∧ Tight code E cap (E tstar) ∧
      ∀ J : Set α, code r₀ ∈ J → Tight code E cap J → E tstar ⊆ J := by
  obtain ⟨f, hf⟩ := exists_valid_of_certificate hlam hcert
  have huniv : Tight code E cap Set.univ := by
    unfold Tight
    rw [supply_univ, demand_univ]
    exact hcert.2
  obtain ⟨t₀, h1, h2, -, h4⟩ := exists_tight_envelope_inside hlam hf r₀ (Set.mem_univ _) huniv
  obtain ⟨m, hm, hmin⟩ := exists_min_of_chain E
    (univ.filter fun t => 1 ≤ cap t ∧ code r₀ ∈ E t ∧ Tight code E cap (E t))
    ⟨t₀, mem_filter.2 ⟨mem_univ _, h1, h2, h4⟩⟩
    (fun s hs t ht => chain_of_mem hlam (mem_filter.1 hs).2.2.1 (mem_filter.1 ht).2.2.1)
  obtain ⟨hm1, hm2, hm3⟩ := (mem_filter.1 hm).2
  refine ⟨m, hm1, hm2, hm3, fun J hJ htJ => ?_⟩
  obtain ⟨t, ht1, ht2, ht3, ht4⟩ := exists_tight_envelope_inside hlam hf r₀ hJ htJ
  exact (hmin t (mem_filter.2 ⟨mem_univ _, ht1, ht2, ht4⟩)).trans ht3

/-- The smallest tight member of a class `𝒞` is unique. -/
theorem isSmallestTight_unique {𝒞 : Set (Set α)} {y : α} {I J : Set α}
    (hI : IsSmallestTight code E cap 𝒞 y I) (hJ : IsSmallestTight code E cap 𝒞 y J) : I = J :=
  Set.Subset.antisymm (hI.2.2.2 J hJ.1 hJ.2.1 hJ.2.2.1) (hJ.2.2.2 I hI.1 hI.2.1 hI.2.2.1)

/-- **Lemma D, as used.**  If the class `𝒞` contains the envelopes of the positive-capacity
terminals (for example: all nodes, or all dyadic intervals, or all sets), then the smallest
tight member of `𝒞` containing a record's code is the envelope of a positive-capacity
terminal. -/
theorem isSmallestTight_eq_envelope (hlam : Laminar E) (hcert : Certificate code E cap)
    (𝒞 : Set (Set α)) (h𝒞 : ∀ t, 1 ≤ cap t → E t ∈ 𝒞) (r₀ : R) (I : Set α)
    (h : IsSmallestTight code E cap 𝒞 (code r₀) I) : ∃ t, 1 ≤ cap t ∧ I = E t := by
  obtain ⟨f, hf⟩ := exists_valid_of_certificate hlam hcert
  obtain ⟨t, ht1, ht2, ht3, ht4⟩ := exists_tight_envelope_inside hlam hf r₀ h.2.1 h.2.2.1
  exact ⟨t, ht1, Set.Subset.antisymm (h.2.2.2 (E t) (h𝒞 t ht1) ht2 ht4) ht3⟩

/-- On a feasible laminar instance, for every class `𝒞` that contains the envelopes of the
positive-capacity terminals, the smallest tight member of `𝒞` containing the code exists. -/
theorem exists_isSmallestTight (hlam : Laminar E) (hcert : Certificate code E cap)
    (𝒞 : Set (Set α)) (h𝒞 : ∀ t, 1 ≤ cap t → E t ∈ 𝒞) (r₀ : R) :
    ∃ tstar, 1 ≤ cap tstar ∧ IsSmallestTight code E cap 𝒞 (code r₀) (E tstar) := by
  obtain ⟨tstar, h1, h2, h3, h4⟩ := exists_smallest_tight hlam hcert r₀
  exact ⟨tstar, h1, h𝒞 tstar h1, h2, h3, fun J _ hJ htJ => h4 J hJ htJ⟩

/-! ### The exact feasible-label rule -/

/-- **Theorem R+**, general form.  `Istar` is any tight set containing the code that lies
inside every tight envelope of a positive-capacity terminal containing the code. -/
theorem feasibleLabel_iff_of_tight_lower_bound (hlam : Laminar E)
    (hcert : Certificate code E cap) (r₀ : R) (Istar : Set α) (hmem : code r₀ ∈ Istar)
    (htight : Tight code E cap Istar)
    (hsmall : ∀ t, 1 ≤ cap t → code r₀ ∈ E t → Tight code E cap (E t) → Istar ⊆ E t) (j : T) :
    FeasibleLabel code E cap r₀ j ↔ 1 ≤ cap j ∧ code r₀ ∈ E j ∧ E j ⊆ Istar := by
  constructor
  · intro h
    obtain ⟨h1, h2, h3⟩ := rule_of_feasibleLabel h
    exact ⟨h1, h2, h3 Istar hmem htight⟩
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨f₀, hf₀⟩ := exists_valid_of_certificate hlam hcert
    refine feasibleLabel_of_rule hlam hcert r₀ j h1 h2 fun t ht htt => ?_
    obtain ⟨t', ht1, ht2, ht3, ht4⟩ := exists_tight_envelope_inside hlam hf₀ r₀ ht htt
    exact (h3.trans (hsmall t' ht1 ht2 ht4)).trans ht3

/-- **Theorem R+** for a class `𝒞` of sets containing the envelopes of the positive-capacity
terminals: the feasible labels are exactly the positive-capacity terminals whose envelope
contains the code and lies inside the smallest tight member of `𝒞` containing the code. -/
theorem feasibleLabel_iff_of_isSmallestTight (hlam : Laminar E)
    (hcert : Certificate code E cap) (𝒞 : Set (Set α)) (h𝒞 : ∀ t, 1 ≤ cap t → E t ∈ 𝒞)
    (r₀ : R) (Istar : Set α) (hstar : IsSmallestTight code E cap 𝒞 (code r₀) Istar) (j : T) :
    FeasibleLabel code E cap r₀ j ↔ 1 ≤ cap j ∧ code r₀ ∈ E j ∧ E j ⊆ Istar :=
  feasibleLabel_iff_of_tight_lower_bound hlam hcert r₀ Istar hstar.2.1 hstar.2.2.1
    (fun t ht hy htt => hstar.2.2.2 (E t) (h𝒞 t ht) hy htt) j

omit [Fintype T] in
theorem envelope_mem_nodes (E : T → Set α) (D : Set α) (t : T) : E t ∈ nodes E D :=
  Set.mem_insert_of_mem _ (Set.mem_range_self t)

/-- **The referee-corrected sentence.**  Laminar envelopes; `c(I) ≥ d(I)` at every envelope
node; equality at the root `D` (which contains every code and every envelope).  If `Istar` is
the smallest tight node (envelope or root) containing the code of `r₀`, then the feasible
labels of `r₀` are exactly the terminals of positive capacity whose envelope contains the code
and is contained in `Istar`. -/
theorem feasible_label_rule_root (hlam : Laminar E) (D : Set α) (hcode : ∀ r, code r ∈ D)
    (henv : ∀ t, E t ⊆ D) (hnode : ∀ t, demand E cap (E t) ≤ supply code (E t))
    (hroot : supply code D = demand E cap D) (r₀ : R) (Istar : Set α)
    (hstar : IsSmallestTight code E cap (nodes E D) (code r₀) Istar) (j : T) :
    FeasibleLabel code E cap r₀ j ↔ 1 ≤ cap j ∧ code r₀ ∈ E j ∧ E j ⊆ Istar :=
  feasibleLabel_iff_of_isSmallestTight hlam
    ((certificate_iff_domain D hcode henv).2 ⟨hnode, hroot⟩) (nodes E D)
    (fun t _ => envelope_mem_nodes E D t) r₀ Istar hstar j

/-- The smallest tight node of `feasible_label_rule_root` exists, and it is the envelope of a
positive-capacity terminal. -/
theorem exists_smallest_tight_node_root (hlam : Laminar E) (D : Set α)
    (hcode : ∀ r, code r ∈ D) (henv : ∀ t, E t ⊆ D)
    (hnode : ∀ t, demand E cap (E t) ≤ supply code (E t))
    (hroot : supply code D = demand E cap D) (r₀ : R) :
    ∃ tstar, 1 ≤ cap tstar ∧ IsSmallestTight code E cap (nodes E D) (code r₀) (E tstar) :=
  exists_isSmallestTight hlam ((certificate_iff_domain D hcode henv).2 ⟨hnode, hroot⟩)
    (nodes E D) (fun t _ => envelope_mem_nodes E D t) r₀

/-- **Theorem R+ with the smallest tight node produced.**  On a laminar instance with the count
certificate, for every record `r₀` there is a terminal `tstar` of positive capacity whose
envelope contains the code, is tight, and lies inside every tight set containing the code; and
the feasible labels of `r₀` are exactly the terminals of positive capacity whose envelope
contains the code and is contained in `E tstar`. -/
theorem feasible_label_rule (hlam : Laminar E) (hcert : Certificate code E cap) (r₀ : R) :
    ∃ tstar, 1 ≤ cap tstar ∧ code r₀ ∈ E tstar ∧ Tight code E cap (E tstar) ∧
      (∀ J : Set α, code r₀ ∈ J → Tight code E cap J → E tstar ⊆ J) ∧
      ∀ j, FeasibleLabel code E cap r₀ j ↔ 1 ≤ cap j ∧ code r₀ ∈ E j ∧ E j ⊆ E tstar := by
  obtain ⟨tstar, h1, h2, h3, h4⟩ := exists_smallest_tight hlam hcert r₀
  exact ⟨tstar, h1, h2, h3, h4, fun j =>
    feasibleLabel_iff_of_tight_lower_bound hlam hcert r₀ (E tstar) h2 h3
      (fun t _ hy htt => h4 (E t) hy htt) j⟩

/-! ### The sentence as written (without "of positive capacity") -/

/-- The candidate set of the sentence as written always contains the feasible labels.  This
needs only that `Istar` is tight and contains the code. -/
theorem rule_as_written_superset {r₀ : R} {j : T} {Istar : Set α} (hmem : code r₀ ∈ Istar)
    (htight : Tight code E cap Istar) (h : FeasibleLabel code E cap r₀ j) :
    code r₀ ∈ E j ∧ E j ⊆ Istar :=
  ⟨(rule_of_feasibleLabel h).2.1, (rule_of_feasibleLabel h).2.2 Istar hmem htight⟩

/-- When every capacity is at least 1 (v89 as used: capacities `M = B^s`), the sentence as
written is exact. -/
theorem rule_as_written_iff_of_pos (hlam : Laminar E) (hcert : Certificate code E cap)
    (hpos : ∀ t, 1 ≤ cap t) (𝒞 : Set (Set α)) (h𝒞 : ∀ t, E t ∈ 𝒞) (r₀ : R) (Istar : Set α)
    (hstar : IsSmallestTight code E cap 𝒞 (code r₀) Istar) (j : T) :
    FeasibleLabel code E cap r₀ j ↔ code r₀ ∈ E j ∧ E j ⊆ Istar := by
  rw [feasibleLabel_iff_of_isSmallestTight hlam hcert 𝒞 (fun t _ => h𝒞 t) r₀ Istar hstar j]
  exact ⟨fun h => h.2, fun h => ⟨hpos j, h⟩⟩

/-- The wrong members of the candidate set of the sentence as written are exactly its
zero-capacity terminals. -/
theorem rule_as_written_error_iff_zero_cap (hlam : Laminar E) (hcert : Certificate code E cap)
    (𝒞 : Set (Set α)) (h𝒞 : ∀ t, 1 ≤ cap t → E t ∈ 𝒞) (r₀ : R) (Istar : Set α)
    (hstar : IsSmallestTight code E cap 𝒞 (code r₀) Istar) (j : T) :
    ((code r₀ ∈ E j ∧ E j ⊆ Istar) ∧ ¬ FeasibleLabel code E cap r₀ j) ↔
      ((code r₀ ∈ E j ∧ E j ⊆ Istar) ∧ cap j = 0) := by
  rw [feasibleLabel_iff_of_isSmallestTight hlam hcert 𝒞 h𝒞 r₀ Istar hstar j]
  constructor
  · rintro ⟨h, hn⟩
    refine ⟨h, ?_⟩
    by_contra h0
    exact hn ⟨Nat.one_le_iff_ne_zero.2 h0, h⟩
  · rintro ⟨h, h0⟩
    exact ⟨h, fun hf => by omega⟩

/-! ### Removing zero-capacity terminals -/

/-- Removing the zero-capacity terminals changes no demand (and no supply, since the records
are untouched), so it changes no node inequality and no tightness. -/
theorem demand_prune (E : T → Set α) (cap : T → ℕ) (I : Set α) :
    demand (fun t : {t : T // 1 ≤ cap t} => E t.1) (fun t => cap t.1) I = demand E cap I := by
  have hmap : (univ.filter fun t : {t : T // 1 ≤ cap t} => E t.1 ⊆ I).map
      (Function.Embedding.subtype _) =
      (univ.filter fun t => E t ⊆ I).filter fun t => 1 ≤ cap t := by
    ext t
    simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨⟨t', ht'⟩, hsub, rfl⟩
      exact ⟨hsub, ht'⟩
    · rintro ⟨hsub, ht⟩
      exact ⟨⟨t, ht⟩, hsub, rfl⟩
  have h1 : ∑ t ∈ (univ.filter fun t => E t ⊆ I).filter (fun t => 1 ≤ cap t), cap t =
      ∑ t ∈ univ.filter (fun t => E t ⊆ I), cap t :=
    Finset.sum_filter_of_ne (fun t _ h => Nat.one_le_iff_ne_zero.2 h)
  unfold demand below
  rw [← h1, ← hmap, Finset.sum_map]
  rfl

/-- Tightness is the same before and after the zero-capacity terminals are removed. -/
theorem tight_prune (code : R → α) (E : T → Set α) (cap : T → ℕ) (I : Set α) :
    Tight code (fun t : {t : T // 1 ≤ cap t} => E t.1) (fun t => cap t.1) I ↔
      Tight code E cap I := by
  unfold Tight
  rw [demand_prune]

/-- **The rule after pruning.**  Let `Istar` be the smallest tight node among the root `D` and
the envelopes of the positive-capacity terminals only (the node family after zero-capacity
terminals are removed).  Then the feasible labels of `r₀` are exactly the surviving terminals
whose envelope contains the code and is contained in `Istar`: on the pruned instance the
sentence as written is exact. -/
theorem pruned_rule (hlam : Laminar E) (hcert : Certificate code E cap) (D : Set α) (r₀ : R)
    (Istar : Set α)
    (hstar : IsSmallestTight code E cap (insert D {I | ∃ t, 1 ≤ cap t ∧ I = E t})
      (code r₀) Istar) (j : T) :
    FeasibleLabel code E cap r₀ j ↔ 1 ≤ cap j ∧ code r₀ ∈ E j ∧ E j ⊆ Istar :=
  feasibleLabel_iff_of_isSmallestTight hlam hcert
    (insert D {I | ∃ t, 1 ≤ cap t ∧ I = E t})
    (fun t ht => Set.mem_insert_of_mem D
      (show E t ∈ {I : Set α | ∃ t, 1 ≤ cap t ∧ I = E t} from ⟨t, ht, rfl⟩)) r₀ Istar hstar j

end

/-! ### The hypothesis "of positive capacity" cannot be dropped -/

/-- Counterexample of the audit note.  Code domain with one point, one record, two terminals
`false`, `true` with the same envelope (the whole domain) and capacities `0`, `1`.  The
instance is laminar and satisfies the certificate, the smallest tight node containing the code
is the whole domain, the envelope of `false` contains the code and lies inside that node, and
`false` is not a feasible label (while `true` is). -/
theorem rule_as_written_counterexample :
    ∃ (code : Unit → Unit) (E : Bool → Set Unit) (cap : Bool → ℕ),
      Laminar E ∧ Certificate code E cap ∧
      IsSmallestTight code E cap (nodes E Set.univ) (code ()) Set.univ ∧
      (code () ∈ E false ∧ E false ⊆ Set.univ) ∧
      ¬ FeasibleLabel code E cap () false ∧ FeasibleLabel code E cap () true := by
  have hvalid : Valid (fun _ : Unit => ()) (fun _ : Bool => (Set.univ : Set Unit))
      (fun b => if b then 1 else 0) (fun _ => true) := by
    refine ⟨fun _ => Set.mem_univ _, fun t => ?_⟩
    cases t <;> simp
  have hcert := certificate_of_valid hvalid
  refine ⟨fun _ => (), fun _ => Set.univ, fun b => if b then 1 else 0, ?_, hcert, ?_, ?_, ?_, ?_⟩
  · intro s t
    exact Or.inl subset_rfl
  · refine ⟨Set.mem_insert _ _, Set.mem_univ _, ?_, fun J _ hy _ x _ => ?_⟩
    · unfold Tight
      rw [supply_univ, demand_univ]
      exact hcert.2
    · cases x
      exact hy
  · exact ⟨Set.mem_univ _, subset_rfl⟩
  · intro h
    have h1 := (rule_of_feasibleLabel h).1
    simp at h1
  · exact ⟨fun _ => true, hvalid, rfl⟩

/-! ### Aligned dyadic envelopes (the count certificate) -/

/-- The aligned dyadic envelope `[G t · 2^(a t), (G t + 1) · 2^(a t))` of terminal `t`. -/
def dyadicEnv {T : Type*} (G a : T → ℕ) (t : T) : Set ℕ :=
  Set.Ico (G t * 2 ^ a t) ((G t + 1) * 2 ^ a t)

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

/-- A family of aligned dyadic intervals is laminar. -/
theorem dyadic_laminar {T : Type*} (G a : T → ℕ) : Laminar (dyadicEnv G a) := by
  intro s t
  rcases le_total (a s) (a t) with h | h
  · rcases dyadic_nested_or_disjoint (G s) (a s) (G t) (a t) h with h' | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inr h')
  · rcases dyadic_nested_or_disjoint (G t) (a t) (G s) (a s) h with h' | h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr h'.symm)

/-- **The feasible-label rule for the count certificate.**  Terminals with aligned dyadic
envelopes in the code domain `[0, 2^m)`, node inequalities and root equality.  For every record
there is a positive-capacity terminal `tstar` whose envelope is the smallest tight node
containing the record's code (smallest among the root and all envelopes, and in fact among all
tight sets), and the feasible labels of the record are exactly the terminals of positive
capacity whose envelope contains the code and is contained in that node. -/
theorem dyadic_feasible_label_rule {R T : Type*} [Fintype R] [Fintype T] (m : ℕ)
    (code : R → ℕ) (G a cap : T → ℕ) (hcode : ∀ r, code r < 2 ^ m)
    (henv : ∀ t, dyadicEnv G a t ⊆ Set.Ico 0 (2 ^ m))
    (hnode : ∀ t, demand (dyadicEnv G a) cap (dyadicEnv G a t) ≤ supply code (dyadicEnv G a t))
    (hroot : supply code (Set.Ico 0 (2 ^ m)) = demand (dyadicEnv G a) cap (Set.Ico 0 (2 ^ m)))
    (r₀ : R) :
    ∃ tstar, 1 ≤ cap tstar ∧
      IsSmallestTight code (dyadicEnv G a) cap (nodes (dyadicEnv G a) (Set.Ico 0 (2 ^ m)))
        (code r₀) (dyadicEnv G a tstar) ∧
      (∀ J : Set ℕ, code r₀ ∈ J → Tight code (dyadicEnv G a) cap J → dyadicEnv G a tstar ⊆ J) ∧
      ∀ j, FeasibleLabel code (dyadicEnv G a) cap r₀ j ↔
        1 ≤ cap j ∧ code r₀ ∈ dyadicEnv G a j ∧ dyadicEnv G a j ⊆ dyadicEnv G a tstar := by
  have hcert : Certificate code (dyadicEnv G a) cap :=
    (certificate_iff_domain (Set.Ico 0 (2 ^ m))
      (fun r => Set.mem_Ico.2 ⟨Nat.zero_le _, hcode r⟩) henv).2 ⟨hnode, hroot⟩
  obtain ⟨tstar, h1, h2, h3, h4, h5⟩ := feasible_label_rule (dyadic_laminar G a) hcert r₀
  exact ⟨tstar, h1,
    ⟨envelope_mem_nodes _ _ tstar, h2, h3, fun J _ hJ htJ => h4 J hJ htJ⟩, h4, h5⟩

end V90.T1FeasibleRule

#print axioms V90.T1FeasibleRule.slack_update
#print axioms V90.T1FeasibleRule.certificate_iff_exists_valid
#print axioms V90.T1FeasibleRule.assigned_inside_of_tight
#print axioms V90.T1FeasibleRule.rule_of_feasibleLabel
#print axioms V90.T1FeasibleRule.feasibleLabel_of_rule
#print axioms V90.T1FeasibleRule.feasibleLabel_iff_forall_tight
#print axioms V90.T1FeasibleRule.exists_tight_envelope_inside
#print axioms V90.T1FeasibleRule.exists_smallest_tight
#print axioms V90.T1FeasibleRule.isSmallestTight_unique
#print axioms V90.T1FeasibleRule.isSmallestTight_eq_envelope
#print axioms V90.T1FeasibleRule.exists_isSmallestTight
#print axioms V90.T1FeasibleRule.feasibleLabel_iff_of_tight_lower_bound
#print axioms V90.T1FeasibleRule.feasibleLabel_iff_of_isSmallestTight
#print axioms V90.T1FeasibleRule.feasible_label_rule_root
#print axioms V90.T1FeasibleRule.exists_smallest_tight_node_root
#print axioms V90.T1FeasibleRule.feasible_label_rule
#print axioms V90.T1FeasibleRule.rule_as_written_superset
#print axioms V90.T1FeasibleRule.rule_as_written_iff_of_pos
#print axioms V90.T1FeasibleRule.rule_as_written_error_iff_zero_cap
#print axioms V90.T1FeasibleRule.demand_prune
#print axioms V90.T1FeasibleRule.tight_prune
#print axioms V90.T1FeasibleRule.pruned_rule
#print axioms V90.T1FeasibleRule.rule_as_written_counterexample
#print axioms V90.T1FeasibleRule.dyadic_laminar
#print axioms V90.T1FeasibleRule.dyadic_feasible_label_rule
