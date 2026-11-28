import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic

/-!
# V90, auditor `a_t1_proof`, claim T1-version-rule (Section 4.2 of the audit note)

The persistent version rule of the count certificate:

  version(v) = (version(parent(v)) if `v` is slack, the empty tree if `v` is tight)
               plus the terminals owned at `v`.

Claim: a key with code `y` uses the version at the deepest node containing `y`, and that version
holds exactly the feasible terminal labels of the key (for capacities at least 1).

The file is self-contained.  Part 1 reproduces, unchanged, the definitions and the proof of the
feasible-label rule (Theorem R+ and Lemma D) from the sibling file
`L3_at1proof_T1feasiblerule.lean`; the sibling is not imported, so the kernel checks that proof
again here.  Parts 2 to 6 are new.

Setting.  Records `R` with codes `code : R → α`; terminals `T` with envelopes `E : T → Set α` and
capacities `cap : T → ℕ` (zero and unequal capacities and equal envelopes allowed); nodes `N`
with node sets `I : N → Set α`, every envelope being a node set.  The tree is a parent-pointer
structure `PTree N`; `IsNodeTree tr I` says that it is the inclusion tree of the node sets
(distinct nodes are distinct sets, the parent is the smallest node strictly containing the node,
a node without a parent is maximal).  `owned E I v` are the terminals whose envelope is the node
set of `v`.  `nodeTight code E cap I v` is `c(I v) = d(I v)`.

Main statements (deterministic; no probability and no running time):

* `version` (the rule), `version_of_tight`, `version_of_slack`, `version_of_slack_root`
  (its three cases).
* `mem_version_iff`, `mem_version_iff_path` (version chain): `version v` is the set of terminals
  owned on the path from `v` up to and including the first tight node `t(v)`;
  `exists_first_tight`, `exists_first_tight_of_anc`, `Reach.eq_of_tight` (`t(v)` exists and is
  unique); `nodeTight_of_top` (the root is tight on a feasible instance).
* `anc_iff_subset`, `mem_iff_anc_of_deepest` (the nodes containing `y` are the deepest one and
  its ancestors), `first_tight_is_smallest` (the smallest tight node containing `y` is `t(v)`).
* `mem_version_iff_rule`: the version at the deepest node containing `y` is exactly the set of
  terminals whose envelope contains `y` and lies inside the smallest tight node containing `y`.
* `feasibleLabel_iff_mem_version`: on a laminar instance with the count certificate, the
  feasible labels of a record are exactly the positive-capacity terminals in the version at the
  deepest node containing its code.  `feasibleLabel_iff_mem_version_of_pos`: with all capacities
  at least 1 the version is exactly the feasible set.  `mem_version_of_feasibleLabel`,
  `version_error_iff_zero_cap`: without that hypothesis the version is a superset and its wrong
  members are exactly its zero-capacity terminals.  `version_rule`: all of this in one statement.
* `exists_nodeTree`, `exists_deepest`: the inclusion tree and the deepest node exist.
  `count_certificate_version_rule`: for laminar nonempty envelopes inside a root domain `D`, with
  the node inequalities and root equality, a tree on (distinct envelopes plus `D`) exists, `D` is
  a tight root, and the rule holds at every record.  `dyadic_version_rule`: the same for aligned
  dyadic envelopes in `[0, 2^m)` with capacities at least 1.
* Controls: `mem_version_false_iff_mem`, `version_subset_version_false`,
  `mem_version_false_of_feasibleLabel` ("always start from the parent" gives all terminals whose
  envelope contains the code, a superset, so no true label is lost); `version_true` and
  `always_empty_control` ("always start from empty" gives only the terminals owned at the node,
  and an instance with capacities at least 1 where this loses a feasible label).

Not in this file: the projection lemma, the sweep, path copying and balance of the persistent
trees, the raw-endpoint search and every cost statement.  Nothing here is a sorting or
running-time claim.
-/

namespace V90.T1VersionRule

/-! ## Part 1.  Reproduced from `L3_at1proof_T1feasiblerule.lean` (definitions, Theorem F by
Hall's theorem, Theorem R+, Lemma D) -/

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

end

noncomputable section

open Classical

/-! ## Part 2.  Parent-pointer trees and the persistent version rule -/

/-- A rooted forest given by parent pointers.  `depth` is any function that strictly decreases
from a node to its parent (it makes the recursion of `version` terminate); a node with
`parent v = none` is a root. -/
structure PTree (N : Type*) where
  parent : N → Option N
  depth : N → ℕ
  depth_lt : ∀ v p, parent v = some p → depth p < depth v

variable {N : Type*} {T : Type*} {α : Type*}

/-- **The version rule.**  `version v` is: the terminals owned at `v`, inserted into the empty
set when `v` is tight (or has no parent), and into the version of the parent when `v` is
slack. -/
def version (tr : PTree N) (tight : N → Prop) (ow : N → Finset T) (v : N) : Finset T :=
  ow v ∪ (if tight v then ∅ else
    match _hp : tr.parent v with
    | none => ∅
    | some p => version tr tight ow p)
termination_by tr.depth v
decreasing_by exact tr.depth_lt v p _hp

variable (tr : PTree N) (tight : N → Prop) (ow : N → Finset T)

/-- A tight node starts from the empty tree: its version is its own terminals. -/
theorem version_of_tight {v : N} (hv : tight v) : version tr tight ow v = ow v := by
  rw [version]
  simp [hv]

/-- A slack node without a parent also starts from the empty tree. -/
theorem version_of_slack_root {v : N} (hv : ¬ tight v) (hp : tr.parent v = none) :
    version tr tight ow v = ow v := by
  rw [version]
  simp only [hv, ite_false]
  split
  · simp
  · next q hq => rw [hp] at hq; cases hq

/-- A slack node starts from its parent's version. -/
theorem version_of_slack {v p : N} (hv : ¬ tight v) (hp : tr.parent v = some p) :
    version tr tight ow v = ow v ∪ version tr tight ow p := by
  rw [version]
  simp only [hv, ite_false]
  split
  · next hq => rw [hp] at hq; cases hq
  · next q hq =>
    rw [hp] at hq
    cases hq
    rfl

/-- `Anc tr v u`: `u` is `v` or an ancestor of `v`. -/
inductive Anc (tr : PTree N) : N → N → Prop
  | refl (v : N) : Anc tr v v
  | step {v p u : N} : tr.parent v = some p → Anc tr p u → Anc tr v u

/-- `Reach tr tight v u`: `u` is `v` or an ancestor of `v`, and every node on the path from `v`
up to `u`, `u` excluded, is slack.  So the nodes reached from `v` are those on the path from `v`
up to and including the first tight node. -/
inductive Reach (tr : PTree N) (tight : N → Prop) : N → N → Prop
  | refl (v : N) : Reach tr tight v v
  | step {v p u : N} : ¬ tight v → tr.parent v = some p → Reach tr tight p u → Reach tr tight v u

variable {tr tight ow}

theorem Reach.anc {v u : N} (h : Reach tr tight v u) : Anc tr v u := by
  induction h with
  | refl v => exact Anc.refl v
  | step _ hp _ ih => exact Anc.step hp ih

theorem Anc.depth_le {v u : N} (h : Anc tr v u) : tr.depth u ≤ tr.depth v := by
  induction h with
  | refl v => exact le_rfl
  | step hp _ ih => exact ih.trans (tr.depth_lt _ _ hp).le

theorem Anc.trans {v u w : N} (h1 : Anc tr v u) (h2 : Anc tr u w) : Anc tr v w := by
  induction h1 with
  | refl v => exact h2
  | step hp _ ih => exact Anc.step hp (ih h2)

theorem Anc.antisymm {v u : N} (h1 : Anc tr v u) (h2 : Anc tr u v) : v = u := by
  cases h1 with
  | refl => rfl
  | step hp h =>
    have := h.depth_le
    have := tr.depth_lt _ _ hp
    have := h2.depth_le
    omega

/-- With no tight node at all, `Reach` is the ancestor relation. -/
theorem reach_false_iff_anc {v u : N} : Reach tr (fun _ => False) v u ↔ Anc tr v u := by
  constructor
  · exact Reach.anc
  · intro h
    induction h with
    | refl v => exact Reach.refl v
    | step hp _ ih => exact Reach.step (fun h => h) hp ih

/-- A tight ancestor of `v` is never strictly below a node reached from `v`. -/
theorem Reach.anc_of_tight {v u w : N} (h : Reach tr tight v u) (hw : Anc tr v w)
    (hwt : tight w) : Anc tr u w := by
  induction h with
  | refl v => exact hw
  | step hv hp _ ih =>
    cases hw with
    | refl => exact absurd hwt hv
    | step hp' hw' =>
      rw [hp] at hp'
      cases hp'
      exact ih hw'

/-- The first tight node on the path from `v` to the root is unique. -/
theorem Reach.eq_of_tight {v u u' : N} (h : Reach tr tight v u) (hu : tight u)
    (h' : Reach tr tight v u') (hu' : tight u') : u = u' :=
  (h.anc_of_tight h'.anc hu').antisymm (h'.anc_of_tight h.anc hu)

/-- If some ancestor-or-self of `v` is tight, the first tight node `t(v)` exists. -/
theorem exists_first_tight_of_anc {v w : N} (h : Anc tr v w) (hw : tight w) :
    ∃ u, Reach tr tight v u ∧ tight u := by
  induction h with
  | refl v => exact ⟨v, Reach.refl v, hw⟩
  | @step v p u hp _ ih =>
    by_cases hv : tight v
    · exact ⟨v, Reach.refl v, hv⟩
    · obtain ⟨x, hx, hxt⟩ := ih hw
      exact ⟨x, Reach.step hv hp hx, hxt⟩

/-- If every root is tight, the first tight node `t(v)` exists for every `v`. -/
theorem exists_first_tight (hroot : ∀ v, tr.parent v = none → tight v) (v : N) :
    ∃ u, Reach tr tight v u ∧ tight u := by
  suffices H : ∀ d v, tr.depth v = d → ∃ u, Reach tr tight v u ∧ tight u from H _ v rfl
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro v hd
    by_cases hv : tight v
    · exact ⟨v, Reach.refl v, hv⟩
    · cases hp : tr.parent v with
      | none => exact absurd (hroot v hp) hv
      | some p =>
        obtain ⟨x, hx, hxt⟩ := ih (tr.depth p) (hd ▸ tr.depth_lt v p hp) p rfl
        exact ⟨x, Reach.step hv hp hx, hxt⟩

/-- An ancestor `u` of `v` is reached from `v` as soon as no node strictly below `u` on the path
is tight. -/
theorem reach_of_anc {v u : N} (h : Anc tr v u)
    (hslack : ∀ x, Anc tr v x → Anc tr x u → x ≠ u → ¬ tight x) : Reach tr tight v u := by
  induction h with
  | refl v => exact Reach.refl v
  | @step v p u hp h ih =>
    refine Reach.step (hslack v (Anc.refl v) (Anc.step hp h) ?_) hp
      (ih fun x hx hxu hne => hslack x (Anc.step hp hx) hxu hne)
    intro hvu
    have := h.depth_le
    have := tr.depth_lt _ _ hp
    rw [hvu] at this
    omega

/-- The nodes reached from `v` are exactly the nodes between `v` and the first tight node. -/
theorem reach_iff_between {v tv u : N} (h : Reach tr tight v tv) (htv : tight tv) :
    Reach tr tight v u ↔ Anc tr v u ∧ Anc tr u tv := by
  constructor
  · intro hu
    exact ⟨hu.anc, hu.anc_of_tight h.anc htv⟩
  · rintro ⟨h1, h2⟩
    refine reach_of_anc h1 fun x hvx hxu hne hx => hne ?_
    exact hxu.antisymm (h2.trans (h.anc_of_tight hvx hx))

/-- **Version chain, inductive form** (Lean candidate 4 of the note).  The version at `v` is the
union of the terminals owned at the nodes reached from `v`. -/
theorem mem_version_iff (tr : PTree N) (tight : N → Prop) (ow : N → Finset T) (t : T) (v : N) :
    t ∈ version tr tight ow v ↔ ∃ u, Reach tr tight v u ∧ t ∈ ow u := by
  suffices H : ∀ d v, tr.depth v = d →
      (t ∈ version tr tight ow v ↔ ∃ u, Reach tr tight v u ∧ t ∈ ow u) from H _ v rfl
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro v hd
    by_cases hv : tight v
    · rw [version_of_tight tr tight ow hv]
      constructor
      · exact fun h => ⟨v, Reach.refl v, h⟩
      · rintro ⟨u, hr, hu⟩
        cases hr with
        | refl => exact hu
        | step h1 _ _ => exact absurd hv h1
    · cases hp : tr.parent v with
      | none =>
        rw [version_of_slack_root tr tight ow hv hp]
        constructor
        · exact fun h => ⟨v, Reach.refl v, h⟩
        · rintro ⟨u, hr, hu⟩
          cases hr with
          | refl => exact hu
          | step _ h2 _ => rw [hp] at h2; cases h2
      | some p =>
        rw [version_of_slack tr tight ow hv hp, Finset.mem_union,
          ih (tr.depth p) (hd ▸ tr.depth_lt v p hp) p rfl]
        constructor
        · rintro (h | ⟨u, hr, hu⟩)
          · exact ⟨v, Reach.refl v, h⟩
          · exact ⟨u, Reach.step hv hp hr, hu⟩
        · rintro ⟨u, hr, hu⟩
          cases hr with
          | refl => exact Or.inl hu
          | step _ h2 h3 =>
            rw [hp] at h2
            cases h2
            exact Or.inr ⟨u, h3, hu⟩

/-- **Version chain, path form.**  If `tv` is the first tight node on the path from `v` to the
root, the version at `v` is the set of terminals owned on the path from `v` up to and including
`tv`. -/
theorem mem_version_iff_path {v tv : N} (h : Reach tr tight v tv) (htv : tight tv) (t : T) :
    t ∈ version tr tight ow v ↔ ∃ u, Anc tr v u ∧ Anc tr u tv ∧ t ∈ ow u := by
  rw [mem_version_iff]
  constructor
  · rintro ⟨u, hu, ht⟩
    exact ⟨u, ((reach_iff_between h htv).1 hu).1, ((reach_iff_between h htv).1 hu).2, ht⟩
  · rintro ⟨u, h1, h2, ht⟩
    exact ⟨u, (reach_iff_between h htv).2 ⟨h1, h2⟩, ht⟩

/-- Control "always start from the parent": the version is everything owned on the whole path
from `v` to the root. -/
theorem mem_version_false_iff (tr : PTree N) (ow : N → Finset T) (t : T) (v : N) :
    t ∈ version tr (fun _ => False) ow v ↔ ∃ u, Anc tr v u ∧ t ∈ ow u := by
  rw [mem_version_iff]
  simp only [reach_false_iff_anc]

/-- The tightness test only removes candidates: every version is contained in the
"always start from the parent" version. -/
theorem version_subset_version_false (tr : PTree N) (tight : N → Prop) (ow : N → Finset T)
    (v : N) : version tr tight ow v ⊆ version tr (fun _ => False) ow v := by
  intro t ht
  rw [mem_version_iff] at ht
  rw [mem_version_false_iff]
  obtain ⟨u, hu, htu⟩ := ht
  exact ⟨u, hu.anc, htu⟩

/-- Control "always start from empty": the version is only the terminals owned at `v`. -/
theorem version_true (tr : PTree N) (ow : N → Finset T) (v : N) :
    version tr (fun _ => True) ow v = ow v :=
  version_of_tight tr _ ow trivial

/-! ## Part 3.  The tree of a laminar family of node sets -/

/-- `tr` is the inclusion tree of the node sets `I`: distinct nodes are distinct sets, the parent
of `v` is the smallest node strictly containing `v`, and a node without a parent is maximal. -/
structure IsNodeTree (tr : PTree N) (I : N → Set α) : Prop where
  inj : Function.Injective I
  parent_ssubset : ∀ v p, tr.parent v = some p → I v ⊂ I p
  parent_least : ∀ v p, tr.parent v = some p → ∀ u, I v ⊂ I u → I p ⊆ I u
  root_maximal : ∀ v, tr.parent v = none → ∀ u, ¬ I v ⊂ I u

/-- In the inclusion tree, the ancestors-or-self of `v` are exactly the nodes containing `v`. -/
theorem anc_iff_subset {I : N → Set α} (h : IsNodeTree tr I) {v u : N} :
    Anc tr v u ↔ I v ⊆ I u := by
  constructor
  · intro ha
    induction ha with
    | refl v => exact subset_rfl
    | step hp _ ih => exact (h.parent_ssubset _ _ hp).subset.trans ih
  · suffices H : ∀ d v, tr.depth v = d → I v ⊆ I u → Anc tr v u from H _ v rfl
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro v hd hsub
      by_cases heq : I v = I u
      · rw [h.inj heq]
        exact Anc.refl u
      · have hss : I v ⊂ I u := lt_of_le_of_ne hsub heq
        cases hp : tr.parent v with
        | none => exact absurd hss (h.root_maximal v hp u)
        | some p =>
          exact Anc.step hp (ih (tr.depth p) (hd ▸ tr.depth_lt v p hp) p rfl
            (h.parent_least v p hp u hss))

/-- The terminals owned at node `v`: those whose envelope is the node set of `v`. -/
def owned [Fintype T] (E : T → Set α) (I : N → Set α) (v : N) : Finset T :=
  univ.filter fun t => E t = I v

theorem mem_owned [Fintype T] {E : T → Set α} {I : N → Set α} {v : N} {t : T} :
    t ∈ owned E I v ↔ E t = I v := by
  simp [owned]

/-- If `v` is the deepest node containing `y`, the nodes containing `y` are exactly `v` and its
ancestors. -/
theorem mem_iff_anc_of_deepest {I : N → Set α} (h : IsNodeTree tr I) {y : α} {v : N}
    (hv : y ∈ I v) (hdeep : ∀ u, y ∈ I u → I v ⊆ I u) (u : N) : y ∈ I u ↔ Anc tr v u :=
  ⟨fun hu => (anc_iff_subset h).2 (hdeep u hu), fun ha => (anc_iff_subset h).1 ha hv⟩

/-- If `v` is the deepest node containing `y`, the first tight node `tv` on the path from `v`
is the smallest tight node containing `y`. -/
theorem first_tight_is_smallest {I : N → Set α} (h : IsNodeTree tr I) {y : α} {v tv : N}
    (hv : y ∈ I v) (hdeep : ∀ u, y ∈ I u → I v ⊆ I u) (hr : Reach tr tight v tv) :
    y ∈ I tv ∧ ∀ u, y ∈ I u → tight u → I tv ⊆ I u :=
  ⟨(anc_iff_subset h).1 hr.anc hv, fun u hu hut =>
    (anc_iff_subset h).1 (hr.anc_of_tight ((anc_iff_subset h).2 (hdeep u hu)) hut)⟩

/-- **Version = rule set (order-theoretic core).**  Let `v` be the deepest node containing `y`
and `w` the smallest tight node containing `y`.  Then the version at `v` is exactly the set of
terminals whose envelope contains `y` and is contained in the node set of `w`. -/
theorem mem_version_iff_rule [Fintype T] {I : N → Set α} (h : IsNodeTree tr I)
    (tight : N → Prop) (E : T → Set α) (hE : ∀ t, ∃ u, I u = E t) {y : α} {v w : N}
    (hv : y ∈ I v) (hdeep : ∀ u, y ∈ I u → I v ⊆ I u)
    (hw : y ∈ I w) (hwt : tight w) (hwmin : ∀ u, y ∈ I u → tight u → I w ⊆ I u) (t : T) :
    t ∈ version tr tight (owned E I) v ↔ y ∈ E t ∧ E t ⊆ I w := by
  rw [mem_version_iff]
  constructor
  · rintro ⟨u, hr, hu⟩
    rw [mem_owned] at hu
    rw [hu]
    exact ⟨(anc_iff_subset h).1 hr.anc hv,
      (anc_iff_subset h).1 (hr.anc_of_tight ((anc_iff_subset h).2 (hdeep w hw)) hwt)⟩
  · rintro ⟨hy, hsub⟩
    obtain ⟨u, hu⟩ := hE t
    rw [← hu] at hy hsub
    refine ⟨u, reach_of_anc ((anc_iff_subset h).2 (hdeep u hy)) ?_, mem_owned.2 hu.symm⟩
    intro x hvx hxu hne hx
    have h1 : I x ⊆ I u := (anc_iff_subset h).1 hxu
    have h2 : I w ⊆ I x := hwmin x ((anc_iff_subset h).1 hvx hv) hx
    exact hne (h.inj (Set.Subset.antisymm h1 (hsub.trans h2)))

/-- Control "always start from the parent", in the inclusion tree: the version at the deepest
node containing `y` is the set of all terminals whose envelope contains `y`. -/
theorem mem_version_false_iff_mem [Fintype T] {I : N → Set α} (h : IsNodeTree tr I)
    (E : T → Set α) (hE : ∀ t, ∃ u, I u = E t) {y : α} {v : N}
    (hv : y ∈ I v) (hdeep : ∀ u, y ∈ I u → I v ⊆ I u) (t : T) :
    t ∈ version tr (fun _ => False) (owned E I) v ↔ y ∈ E t := by
  rw [mem_version_false_iff]
  constructor
  · rintro ⟨u, ha, hu⟩
    rw [mem_owned] at hu
    rw [hu]
    exact (anc_iff_subset h).1 ha hv
  · intro hy
    obtain ⟨u, hu⟩ := hE t
    rw [← hu] at hy
    exact ⟨u, (anc_iff_subset h).2 (hdeep u hy), mem_owned.2 hu.symm⟩

/-- **The inclusion tree exists.**  For finitely many distinct node sets such that the nodes
strictly containing any given node form a chain (true in a laminar family of nonempty sets),
parent pointers with the properties of `IsNodeTree` exist. -/
theorem exists_nodeTree [Fintype N] (I : N → Set α) (hinj : Function.Injective I)
    (hchain : ∀ v u u', I v ⊂ I u → I v ⊂ I u' → I u ⊆ I u' ∨ I u' ⊆ I u) :
    ∃ tr : PTree N, IsNodeTree tr I := by
  let P : N → N → Prop := fun v p => I v ⊂ I p ∧ ∀ u, I v ⊂ I u → I p ⊆ I u
  let par : N → Option N := fun v => if h : ∃ p, P v p then some (Classical.choose h) else none
  have hsome : ∀ v p, par v = some p → P v p := by
    intro v p hp
    by_cases h : ∃ p, P v p
    · simp only [par, h, ↓reduceDIte, Option.some.injEq] at hp
      rw [← hp]
      exact Classical.choose_spec h
    · simp [par, h] at hp
  have hnone : ∀ v, par v = none → ¬ ∃ p, P v p := by
    intro v hp h
    simp [par, h] at hp
  refine ⟨⟨par, fun v => (univ.filter fun u => I v ⊂ I u).card, ?_⟩, hinj, ?_, ?_, ?_⟩
  · intro v p hp
    obtain ⟨h1, -⟩ := hsome v p hp
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.2 ⟨fun u hu => ?_, fun heq => ?_⟩
    · simp only [mem_filter, mem_univ, true_and] at hu ⊢
      exact h1.trans hu
    · have hp' : p ∈ univ.filter fun u => I v ⊂ I u := by simp [h1]
      rw [← heq] at hp'
      simp only [mem_filter, mem_univ, true_and] at hp'
      exact (ssubset_irrefl _) hp'
  · exact fun v p hp => (hsome v p hp).1
  · exact fun v p hp => (hsome v p hp).2
  · intro v hp u hu
    apply hnone v hp
    obtain ⟨m, hm, hmin⟩ := exists_min_of_chain I (univ.filter fun u => I v ⊂ I u)
      ⟨u, by simp [hu]⟩
      (fun s hs t ht => hchain v s t (mem_filter.1 hs).2 (mem_filter.1 ht).2)
    exact ⟨m, (mem_filter.1 hm).2, fun u' hu' => hmin u' (by simp [hu'])⟩

/-- **The deepest node exists.**  If the nodes containing `y` form a chain and there is at least
one, there is a deepest one. -/
theorem exists_deepest [Fintype N] (I : N → Set α) (y : α)
    (hchain : ∀ u u', y ∈ I u → y ∈ I u' → I u ⊆ I u' ∨ I u' ⊆ I u) (hex : ∃ u, y ∈ I u) :
    ∃ v, y ∈ I v ∧ ∀ u, y ∈ I u → I v ⊆ I u := by
  obtain ⟨u₀, hu₀⟩ := hex
  obtain ⟨m, hm, hmin⟩ := exists_min_of_chain I (univ.filter fun u => y ∈ I u)
    ⟨u₀, by simp [hu₀]⟩
    (fun s hs t ht => hchain s t (mem_filter.1 hs).2 (mem_filter.1 ht).2)
  exact ⟨m, (mem_filter.1 hm).2, fun u hu => hmin u (by simp [hu])⟩

/-! ## Part 4.  The version at the deepest node is the feasible set -/

variable {R : Type*} [Fintype R] [Fintype T] {code : R → α} {E : T → Set α} {cap : T → ℕ}

/-- Node `v` is tight: `c(I v) = d(I v)`. -/
def nodeTight (code : R → α) (E : T → Set α) (cap : T → ℕ) (I : N → Set α) (v : N) : Prop :=
  Tight code E cap (I v)

/-- **The root is tight on a feasible instance.**  A node whose set contains every code and every
envelope is tight as soon as the number of records equals the total capacity. -/
theorem nodeTight_of_top (hcert : Certificate code E cap) {I : N → Set α} {ρ : N}
    (hcode : ∀ r, code r ∈ I ρ) (henv : ∀ t, E t ⊆ I ρ) : nodeTight code E cap I ρ := by
  unfold nodeTight Tight
  rw [supply_of_forall_mem code _ hcode, demand_of_forall_subset E cap _ henv]
  exact hcert.2

/-- On a laminar instance with the count certificate, the smallest tight node containing the code
of a record exists in every node family that contains all envelopes.  It is the envelope of a
positive-capacity terminal and it lies inside every tight set containing the code. -/
theorem exists_smallest_tight_node (hlam : Laminar E) (hcert : Certificate code E cap)
    {I : N → Set α} (hE : ∀ t, ∃ u, I u = E t) (r₀ : R) :
    ∃ w, code r₀ ∈ I w ∧ nodeTight code E cap I w ∧
      (∀ J : Set α, code r₀ ∈ J → Tight code E cap J → I w ⊆ J) ∧
      ∃ t, 1 ≤ cap t ∧ E t = I w := by
  obtain ⟨tstar, h1, h2, h3, h4⟩ := exists_smallest_tight hlam hcert r₀
  obtain ⟨w, hw⟩ := hE tstar
  refine ⟨w, ?_, ?_, ?_, tstar, h1, hw.symm⟩
  · rw [hw]
    exact h2
  · unfold nodeTight
    rw [hw]
    exact h3
  · intro J hJ hJt
    rw [hw]
    exact h4 J hJ hJt

/-- **T1-version-rule, corrected statement.**  Laminar envelopes with the count certificate (node
inequalities and root equality); `tr` the inclusion tree of a node family containing every
envelope; `v` the deepest node containing the code of the record `r₀`.  Then the feasible labels
of `r₀` are exactly the terminals of positive capacity in the version at `v`. -/
theorem feasibleLabel_iff_mem_version (hlam : Laminar E) (hcert : Certificate code E cap)
    {I : N → Set α} {tr : PTree N} (h : IsNodeTree tr I) (hE : ∀ t, ∃ u, I u = E t) (r₀ : R)
    {v : N} (hv : code r₀ ∈ I v) (hdeep : ∀ u, code r₀ ∈ I u → I v ⊆ I u) (j : T) :
    FeasibleLabel code E cap r₀ j ↔
      1 ≤ cap j ∧ j ∈ version tr (nodeTight code E cap I) (owned E I) v := by
  obtain ⟨w, hw1, hw2, hw3, -⟩ := exists_smallest_tight_node hlam hcert hE r₀
  rw [feasibleLabel_iff_of_tight_lower_bound hlam hcert r₀ (I w) hw1 hw2
      (fun t _ hy ht => hw3 (E t) hy ht) j,
    mem_version_iff_rule h (nodeTight code E cap I) E hE hv hdeep hw1 hw2
      (fun u hu hut => hw3 (I u) hu hut) j]

/-- **T1-version-rule as used in v89** (every capacity at least 1): the version at the deepest
node containing the code is exactly the set of feasible labels. -/
theorem feasibleLabel_iff_mem_version_of_pos (hlam : Laminar E) (hcert : Certificate code E cap)
    (hpos : ∀ t, 1 ≤ cap t) {I : N → Set α} {tr : PTree N} (h : IsNodeTree tr I)
    (hE : ∀ t, ∃ u, I u = E t) (r₀ : R) {v : N} (hv : code r₀ ∈ I v)
    (hdeep : ∀ u, code r₀ ∈ I u → I v ⊆ I u) (j : T) :
    FeasibleLabel code E cap r₀ j ↔ j ∈ version tr (nodeTight code E cap I) (owned E I) v := by
  rw [feasibleLabel_iff_mem_version hlam hcert h hE r₀ hv hdeep j]
  exact ⟨fun h => h.2, fun h => ⟨hpos j, h⟩⟩

/-- Without the hypothesis on capacities the version still contains every feasible label. -/
theorem mem_version_of_feasibleLabel (hlam : Laminar E) (hcert : Certificate code E cap)
    {I : N → Set α} {tr : PTree N} (h : IsNodeTree tr I) (hE : ∀ t, ∃ u, I u = E t) (r₀ : R)
    {v : N} (hv : code r₀ ∈ I v) (hdeep : ∀ u, code r₀ ∈ I u → I v ⊆ I u) {j : T}
    (hj : FeasibleLabel code E cap r₀ j) :
    j ∈ version tr (nodeTight code E cap I) (owned E I) v :=
  ((feasibleLabel_iff_mem_version hlam hcert h hE r₀ hv hdeep j).1 hj).2

/-- The wrong members of the version are exactly its zero-capacity terminals. -/
theorem version_error_iff_zero_cap (hlam : Laminar E) (hcert : Certificate code E cap)
    {I : N → Set α} {tr : PTree N} (h : IsNodeTree tr I) (hE : ∀ t, ∃ u, I u = E t) (r₀ : R)
    {v : N} (hv : code r₀ ∈ I v) (hdeep : ∀ u, code r₀ ∈ I u → I v ⊆ I u) (j : T) :
    (j ∈ version tr (nodeTight code E cap I) (owned E I) v ∧ ¬ FeasibleLabel code E cap r₀ j) ↔
      (j ∈ version tr (nodeTight code E cap I) (owned E I) v ∧ cap j = 0) := by
  rw [feasibleLabel_iff_mem_version hlam hcert h hE r₀ hv hdeep j]
  constructor
  · rintro ⟨hm, hn⟩
    refine ⟨hm, ?_⟩
    by_contra h0
    exact hn ⟨Nat.one_le_iff_ne_zero.2 h0, hm⟩
  · rintro ⟨hm, h0⟩
    exact ⟨hm, fun hf => by omega⟩

/-- Control "always start from the parent" keeps every feasible label. -/
theorem mem_version_false_of_feasibleLabel (hlam : Laminar E) (hcert : Certificate code E cap)
    {I : N → Set α} {tr : PTree N} (h : IsNodeTree tr I) (hE : ∀ t, ∃ u, I u = E t) (r₀ : R)
    {v : N} (hv : code r₀ ∈ I v) (hdeep : ∀ u, code r₀ ∈ I u → I v ⊆ I u) {j : T}
    (hj : FeasibleLabel code E cap r₀ j) :
    j ∈ version tr (fun _ => False) (owned E I) v :=
  version_subset_version_false tr _ _ v
    (mem_version_of_feasibleLabel hlam hcert h hE r₀ hv hdeep hj)

/-- **The whole derivation of Section 4.2 in one statement.**  On a laminar instance with the
count certificate, let `v` be the deepest node containing the code of `r₀`.  Then the first tight
node `tv` on the path from `v` to the root exists; it is the smallest tight node containing the
code; the version at `v` is the set of terminals owned on the path from `v` to `tv`; it is the
set of terminals whose envelope contains the code and lies inside `tv`; and the feasible labels
are its positive-capacity members. -/
theorem version_rule (hlam : Laminar E) (hcert : Certificate code E cap)
    {I : N → Set α} {tr : PTree N} (h : IsNodeTree tr I) (hE : ∀ t, ∃ u, I u = E t) (r₀ : R)
    {v : N} (hv : code r₀ ∈ I v) (hdeep : ∀ u, code r₀ ∈ I u → I v ⊆ I u) :
    ∃ tv, Reach tr (nodeTight code E cap I) v tv ∧ nodeTight code E cap I tv ∧
      code r₀ ∈ I tv ∧
      (∀ u, code r₀ ∈ I u → nodeTight code E cap I u → I tv ⊆ I u) ∧
      (∀ j, j ∈ version tr (nodeTight code E cap I) (owned E I) v ↔
        ∃ u, Anc tr v u ∧ Anc tr u tv ∧ E j = I u) ∧
      (∀ j, j ∈ version tr (nodeTight code E cap I) (owned E I) v ↔
        code r₀ ∈ E j ∧ E j ⊆ I tv) ∧
      ∀ j, FeasibleLabel code E cap r₀ j ↔
        1 ≤ cap j ∧ j ∈ version tr (nodeTight code E cap I) (owned E I) v := by
  obtain ⟨w, hw1, hw2, -, -⟩ := exists_smallest_tight_node hlam hcert hE r₀
  obtain ⟨tv, hr, htv⟩ := exists_first_tight_of_anc (tight := nodeTight code E cap I)
    ((anc_iff_subset h).2 (hdeep w hw1)) hw2
  obtain ⟨hy, hmin⟩ := first_tight_is_smallest h hv hdeep hr
  refine ⟨tv, hr, htv, hy, hmin, fun j => ?_, fun j => ?_, fun j => ?_⟩
  · rw [mem_version_iff_path hr htv]
    simp only [mem_owned]
  · exact mem_version_iff_rule h _ E hE hv hdeep hy htv hmin j
  · exact feasibleLabel_iff_mem_version hlam hcert h hE r₀ hv hdeep j

/-! ## Part 5.  The node family "distinct envelopes plus the root domain" -/

omit [Fintype T] in
theorem envelope_mem_nodes (E : T → Set α) (D : Set α) (t : T) : E t ∈ nodes E D :=
  Set.mem_insert_of_mem _ (Set.mem_range_self t)

omit [Fintype T] in
/-- Every node (envelope or root `D`) lies inside the root domain. -/
theorem subset_of_mem_nodes {D : Set α} (henv : ∀ t, E t ⊆ D) {S : Set α}
    (hS : S ∈ nodes E D) : S ⊆ D := by
  rcases hS with rfl | ⟨t, rfl⟩
  · exact subset_rfl
  · exact henv t

omit [Fintype T] in
/-- Two nodes with a common point are nested. -/
theorem nodes_chain (hlam : Laminar E) {D : Set α} (henv : ∀ t, E t ⊆ D) {S S' : Set α}
    (hS : S ∈ nodes E D) (hS' : S' ∈ nodes E D) {x : α} (hx : x ∈ S) (hx' : x ∈ S') :
    S ⊆ S' ∨ S' ⊆ S := by
  rcases hS with rfl | ⟨s, rfl⟩
  · exact Or.inr (subset_of_mem_nodes henv hS')
  · rcases hS' with rfl | ⟨t, rfl⟩
    · exact Or.inl (henv s)
    · exact chain_of_mem hlam hx hx'

/-- The node set of a node of the family `nodes E D`. -/
abbrev nodeSet (E : T → Set α) (D : Set α) (u : ↥(nodes E D)) : Set α := u.1

/-- **T1-version-rule for the count certificate, tree included.**  Laminar nonempty envelopes
inside a root domain `D` that contains every code; `c ≥ d` at every envelope and `c = d` at the
root.  Take as nodes the distinct envelopes together with `D`.  Then the inclusion tree exists,
`D` is its root and is tight, and for every record the deepest node containing its code exists
and the version there holds, among its positive-capacity terminals, exactly the feasible labels
of the record. -/
theorem count_certificate_version_rule (hlam : Laminar E) (hne : ∀ t, (E t).Nonempty)
    (D : Set α) (hcode : ∀ r, code r ∈ D) (henv : ∀ t, E t ⊆ D)
    (hnode : ∀ t, demand E cap (E t) ≤ supply code (E t))
    (hroot : supply code D = demand E cap D) :
    ∃ tr : PTree ↥(nodes E D), IsNodeTree tr (nodeSet E D) ∧
      tr.parent ⟨D, Set.mem_insert _ _⟩ = none ∧
      nodeTight code E cap (nodeSet E D) ⟨D, Set.mem_insert _ _⟩ ∧
      ∀ r₀ : R, ∃ v : ↥(nodes E D), code r₀ ∈ nodeSet E D v ∧
        (∀ u, code r₀ ∈ nodeSet E D u → nodeSet E D v ⊆ nodeSet E D u) ∧
        ∀ j, FeasibleLabel code E cap r₀ j ↔
          1 ≤ cap j ∧
            j ∈ version tr (nodeTight code E cap (nodeSet E D)) (owned E (nodeSet E D)) v := by
  have hcert : Certificate code E cap := (certificate_iff_domain D hcode henv).2 ⟨hnode, hroot⟩
  have : Finite ↥(nodes E D) := ((Set.finite_range E).insert D).to_subtype
  have : Fintype ↥(nodes E D) := Fintype.ofFinite _
  have hE : ∀ t, ∃ u, nodeSet E D u = E t := fun t => ⟨⟨E t, envelope_mem_nodes E D t⟩, rfl⟩
  have hchain : ∀ v u u' : ↥(nodes E D), nodeSet E D v ⊂ nodeSet E D u →
      nodeSet E D v ⊂ nodeSet E D u' →
      nodeSet E D u ⊆ nodeSet E D u' ∨ nodeSet E D u' ⊆ nodeSet E D u := by
    rintro ⟨S, hS⟩ ⟨S₁, hS₁⟩ ⟨S₂, hS₂⟩ h1 h2
    change S ⊂ S₁ at h1
    change S ⊂ S₂ at h2
    change S₁ ⊆ S₂ ∨ S₂ ⊆ S₁
    rcases hS with rfl | ⟨s, rfl⟩
    · exact absurd (subset_of_mem_nodes henv hS₁) h1.not_subset
    · obtain ⟨x, hx⟩ := hne s
      exact nodes_chain hlam henv hS₁ hS₂ (h1.subset hx) (h2.subset hx)
  obtain ⟨tr, htr⟩ := exists_nodeTree (nodeSet E D) Subtype.val_injective hchain
  refine ⟨tr, htr, ?_, nodeTight_of_top hcert hcode henv, fun r₀ => ?_⟩
  · cases hp : tr.parent ⟨D, Set.mem_insert _ _⟩ with
    | none => rfl
    | some p =>
      exact absurd (subset_of_mem_nodes henv p.2) (htr.parent_ssubset _ _ hp).not_subset
  · obtain ⟨f, hf⟩ := exists_valid_of_certificate hlam hcert
    obtain ⟨v, hv, hdeep⟩ := exists_deepest (nodeSet E D) (code r₀)
      (fun u u' hu hu' => nodes_chain hlam henv u.2 u'.2 hu hu')
      ⟨⟨E (f r₀), envelope_mem_nodes E D (f r₀)⟩, hf.1 r₀⟩
    exact ⟨v, hv, hdeep, fun j => feasibleLabel_iff_mem_version hlam hcert htr hE r₀ hv hdeep j⟩

end

/-! ## Part 6.  Aligned dyadic envelopes, and the control "always start from empty" -/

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

/-- An aligned dyadic envelope is nonempty. -/
theorem dyadicEnv_nonempty {T : Type*} (G a : T → ℕ) (t : T) : (dyadicEnv G a t).Nonempty := by
  refine ⟨G t * 2 ^ a t, ?_⟩
  unfold dyadicEnv
  rw [mem_dyadic_iff]
  exact Nat.mul_div_cancel _ (by positivity)

/-- **T1-version-rule for the count certificate as used in v89.**  Terminals with aligned dyadic
envelopes in the code domain `[0, 2^m)` and capacities at least 1; node inequalities and root
equality.  On the tree of (distinct envelopes plus the domain), the domain is a tight root, and
for every record the version at the deepest node containing its code is exactly the set of its
feasible labels. -/
theorem dyadic_version_rule {R T : Type*} [Fintype R] [Fintype T] (m : ℕ)
    (code : R → ℕ) (G a cap : T → ℕ) (hcode : ∀ r, code r < 2 ^ m)
    (henv : ∀ t, dyadicEnv G a t ⊆ Set.Ico 0 (2 ^ m))
    (hnode : ∀ t, demand (dyadicEnv G a) cap (dyadicEnv G a t) ≤ supply code (dyadicEnv G a t))
    (hroot : supply code (Set.Ico 0 (2 ^ m)) = demand (dyadicEnv G a) cap (Set.Ico 0 (2 ^ m)))
    (hpos : ∀ t, 1 ≤ cap t) :
    ∃ tr : PTree ↥(nodes (dyadicEnv G a) (Set.Ico 0 (2 ^ m))),
      IsNodeTree tr (nodeSet (dyadicEnv G a) (Set.Ico 0 (2 ^ m))) ∧
      tr.parent ⟨Set.Ico 0 (2 ^ m), Set.mem_insert _ _⟩ = none ∧
      nodeTight code (dyadicEnv G a) cap (nodeSet (dyadicEnv G a) (Set.Ico 0 (2 ^ m)))
        ⟨Set.Ico 0 (2 ^ m), Set.mem_insert _ _⟩ ∧
      ∀ r₀ : R, ∃ v : ↥(nodes (dyadicEnv G a) (Set.Ico 0 (2 ^ m))),
        code r₀ ∈ nodeSet (dyadicEnv G a) (Set.Ico 0 (2 ^ m)) v ∧
        (∀ u, code r₀ ∈ nodeSet (dyadicEnv G a) (Set.Ico 0 (2 ^ m)) u →
          nodeSet (dyadicEnv G a) (Set.Ico 0 (2 ^ m)) v ⊆
            nodeSet (dyadicEnv G a) (Set.Ico 0 (2 ^ m)) u) ∧
        ∀ j, FeasibleLabel code (dyadicEnv G a) cap r₀ j ↔
          j ∈ version tr
            (nodeTight code (dyadicEnv G a) cap (nodeSet (dyadicEnv G a) (Set.Ico 0 (2 ^ m))))
            (owned (dyadicEnv G a) (nodeSet (dyadicEnv G a) (Set.Ico 0 (2 ^ m)))) v := by
  obtain ⟨tr, h1, h2, h3, h4⟩ := count_certificate_version_rule (code := code) (cap := cap)
    (dyadic_laminar G a) (dyadicEnv_nonempty G a) (Set.Ico 0 (2 ^ m))
    (fun r => Set.mem_Ico.2 ⟨Nat.zero_le _, hcode r⟩) henv hnode hroot
  refine ⟨tr, h1, h2, h3, fun r₀ => ?_⟩
  obtain ⟨v, hv, hdeep, hj⟩ := h4 r₀
  exact ⟨v, hv, hdeep, fun j => (hj j).trans ⟨fun h => h.2, fun h => ⟨hpos j, h⟩⟩⟩

/-- **Control "always start from empty" loses a feasible label.**  Codes `false, false, true`;
terminal `false` with envelope `{false}` and capacity 1, terminal `true` with the whole domain as
envelope and capacity 2.  The instance is laminar, satisfies the count certificate and has
capacities at least 1.  The terminal `true` is a feasible label of record `0` (code `false`),
but for every tree it is missing from the "always start from empty" version at the deepest node
containing that code (the node `{false}`, which is slack: supply 2, demand 1). -/
theorem always_empty_control :
    ∃ (code : Fin 3 → Bool) (E : Bool → Set Bool) (cap : Bool → ℕ),
      Laminar E ∧ Certificate code E cap ∧ (∀ t, 1 ≤ cap t) ∧
      FeasibleLabel code E cap 0 true ∧
      ¬ Tight code E cap (E false) ∧
      ∀ (tr : PTree ↥(nodes E Set.univ)) (v : ↥(nodes E Set.univ)),
        code 0 ∈ nodeSet E Set.univ v →
        (∀ u, code 0 ∈ nodeSet E Set.univ u → nodeSet E Set.univ v ⊆ nodeSet E Set.univ u) →
        true ∉ version tr (fun _ => True) (owned E (nodeSet E Set.univ)) v := by
  have hvalid : Valid (![false, false, true] : Fin 3 → Bool)
      (fun b : Bool => if b then (Set.univ : Set Bool) else {false})
      (fun b => if b then 2 else 1) ![true, false, true] := by
    refine ⟨fun r => ?_, fun t => ?_⟩
    · fin_cases r <;> simp
    · cases t <;> simp [Finset.card_filter, Fin.sum_univ_three]
  refine ⟨![false, false, true], fun b => if b then Set.univ else {false},
    fun b => if b then 2 else 1, ?_, certificate_of_valid hvalid, ?_, ⟨_, hvalid, rfl⟩, ?_, ?_⟩
  · intro s t
    cases t
    · cases s
      · exact Or.inl subset_rfl
      · exact Or.inr (Or.inl (by simp))
    · exact Or.inl (by cases s <;> simp)
  · intro t
    cases t <;> simp
  · intro ht
    have h := assigned_inside_of_tight hvalid ht (r := (0 : Fin 3)) (by simp)
    have h2 : true ∈ ({false} : Set Bool) := h (by simp)
    simp at h2
  · intro tr v hv hdeep
    rw [version_true, mem_owned]
    intro heq
    have h1 : nodeSet (fun b : Bool => if b then (Set.univ : Set Bool) else {false}) Set.univ v ⊆
        ({false} : Set Bool) :=
      hdeep ⟨{false}, Set.mem_insert_of_mem _ ⟨false, by simp⟩⟩ (by simp [nodeSet])
    have h2 : true ∈ ({false} : Set Bool) := by
      apply h1
      rw [← heq]
      simp
    simp at h2

end V90.T1VersionRule

#print axioms V90.T1VersionRule.version_of_tight
#print axioms V90.T1VersionRule.version_of_slack
#print axioms V90.T1VersionRule.version_of_slack_root
#print axioms V90.T1VersionRule.mem_version_iff
#print axioms V90.T1VersionRule.mem_version_iff_path
#print axioms V90.T1VersionRule.exists_first_tight
#print axioms V90.T1VersionRule.exists_first_tight_of_anc
#print axioms V90.T1VersionRule.Reach.eq_of_tight
#print axioms V90.T1VersionRule.anc_iff_subset
#print axioms V90.T1VersionRule.mem_iff_anc_of_deepest
#print axioms V90.T1VersionRule.first_tight_is_smallest
#print axioms V90.T1VersionRule.mem_version_iff_rule
#print axioms V90.T1VersionRule.mem_version_false_iff_mem
#print axioms V90.T1VersionRule.version_subset_version_false
#print axioms V90.T1VersionRule.version_true
#print axioms V90.T1VersionRule.exists_nodeTree
#print axioms V90.T1VersionRule.exists_deepest
#print axioms V90.T1VersionRule.nodeTight_of_top
#print axioms V90.T1VersionRule.exists_smallest_tight_node
#print axioms V90.T1VersionRule.feasibleLabel_iff_mem_version
#print axioms V90.T1VersionRule.feasibleLabel_iff_mem_version_of_pos
#print axioms V90.T1VersionRule.mem_version_of_feasibleLabel
#print axioms V90.T1VersionRule.version_error_iff_zero_cap
#print axioms V90.T1VersionRule.mem_version_false_of_feasibleLabel
#print axioms V90.T1VersionRule.version_rule
#print axioms V90.T1VersionRule.count_certificate_version_rule
#print axioms V90.T1VersionRule.dyadic_version_rule
#print axioms V90.T1VersionRule.always_empty_control
