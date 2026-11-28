import Mathlib

/-!
# V106, researcher `c_coded`, item F1: static coded memory bound (counting core)

STATIC-ISO cell-probe model (NOT a word-RAM model).

* `α` addresses (`M = card α`), `V` entry values (`2^h = card V`), a table is `D : α → V`.
* `ι` memory cells (`S = card ι`), `Γ` cell contents (`2^w = card Γ`); the memory is
  `Enc D : ι → Γ`, an arbitrary function of the table.
* A query is a `q`-subset `Q` of `α`.  The answering procedure for `Q` is an arbitrary adaptive
  decision tree `tree Q : PTree ι Γ (α → V)`: it probes a cell, branches on the content read,
  and finally outputs a function `α → V` (only its values on `Q` matter).  All computation on
  `Q` and on the contents read is free: the tree is an arbitrary function of `Q`.
* Zero error: for every table and every `q`-subset the output agrees with `D` on `Q`.
* `((tree Q).trans (Enc D)).length` is the number of probes on the pair `(D, Q)`.

Main statements (deterministic counting; probabilities are ratios of cardinalities):

* `static_coded_core`: if at least half of the pairs `(D, Q)` stop within `P` probes, `S ≥ 2`
  and `8 * S^P * |Γ|^P ≤ |V|^m`, then `C(M, q) ≤ 8 * S^P * C(m, q)`.
* `F1_core`: the same for `Fin M`, `Fin (2^h)`, `Fin S`, `Fin (2^w)`.
* `F1_expected`: the hypothesis "half stop within `P`" follows from
  `2 * (total number of probes over all pairs) ≤ P * (number of pairs)` (Markov).
* `F1_randomized`: Las Vegas version with a finite set `R` of random strings.
* `F1_ceil`: `m = ⌈(P (w + log2 S) + 3) / h⌉` satisfies the hypothesis on `m`.
* `F1_explicit`: the explicit lower bound on `P` in real logarithms.
-/

namespace V106

open Finset

/-- An adaptive probing procedure (decision tree) for one query: either stop with an output
`o : O`, or probe a cell `c : ι` and continue according to the content read (`Γ`). -/
inductive PTree (ι Γ O : Type) : Type
  | ans : O → PTree ι Γ O
  | probe : ι → (Γ → PTree ι Γ O) → PTree ι Γ O

namespace PTree

variable {ι Γ O : Type}

/-- The transcript (cell probed, content read) of running the tree on a memory. Its length is
the number of probes. -/
def trans : PTree ι Γ O → (ι → Γ) → List (ι × Γ)
  | ans _, _ => []
  | probe c k, mem => (c, mem c) :: trans (k (mem c)) mem

/-- The output of running the tree on a memory. -/
def out : PTree ι Γ O → (ι → Γ) → O
  | ans o, _ => o
  | probe c k, mem => out (k (mem c)) mem

/-- The memory really has the contents recorded in the transcript. -/
theorem trans_consistent (t : PTree ι Γ O) (mem : ι → Γ) :
    ∀ p ∈ t.trans mem, mem p.1 = p.2 := by
  induction t with
  | ans o => intro p hp; simp [trans] at hp
  | probe c k ih =>
    intro p hp
    simp only [trans, List.mem_cons] at hp
    rcases hp with rfl | hp
    · rfl
    · exact ih _ p hp

/-- A run depends only on the cells it reads: a memory that agrees with the transcript of a
run produces the same transcript and the same output. -/
theorem trans_out_of_agree (t : PTree ι Γ O) (mem mem' : ι → Γ)
    (h : ∀ p ∈ t.trans mem, mem' p.1 = p.2) :
    t.trans mem' = t.trans mem ∧ t.out mem' = t.out mem := by
  induction t with
  | ans o => exact ⟨rfl, rfl⟩
  | probe c k ih =>
    have hc : mem' c = mem c := h (c, mem c) (by simp [trans])
    have h2 := ih (mem c) (fun p hp => h p (by simp [trans, hp]))
    simp only [trans, out, hc]
    exact ⟨by rw [h2.1], h2.2⟩

end PTree

/-- A transcript consistent with a memory is determined by its sequence of cells. -/
theorem list_eq_of_consistent {ι Γ : Type} (mem : ι → Γ) (l : List (ι × Γ))
    (h : ∀ p ∈ l, mem p.1 = p.2) :
    (l.map Prod.fst).map (fun c => (c, mem c)) = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ha : mem a.1 = a.2 := h a (by simp)
    have ih' := ih (fun p hp => h p (by simp [hp]))
    simp only [List.map_cons, ih']
    congr 1
    exact Prod.ext rfl ha

section lists

variable (β : Type) [Fintype β] [DecidableEq β]

/-- All lists of length exactly `n`. -/
def listsEq : ℕ → Finset (List β)
  | 0 => {[]}
  | n + 1 => ((univ : Finset β) ×ˢ listsEq n).image (fun p => p.1 :: p.2)

/-- All lists of length at most `P`. -/
def listsLE (P : ℕ) : Finset (List β) := (range (P + 1)).biUnion (listsEq β)

variable {β}

theorem mem_listsEq (l : List β) : l ∈ listsEq β l.length := by
  induction l with
  | nil => simp [listsEq]
  | cons a l ih =>
    simp only [List.length_cons, listsEq, mem_image, mem_product, mem_univ, true_and]
    exact ⟨(a, l), ih, rfl⟩

theorem card_listsEq_le (n : ℕ) : (listsEq β n).card ≤ Fintype.card β ^ n := by
  induction n with
  | zero => simp [listsEq]
  | succ n ih =>
    calc (listsEq β (n + 1)).card ≤ ((univ : Finset β) ×ˢ listsEq β n).card := card_image_le
      _ = Fintype.card β * (listsEq β n).card := by rw [card_product, card_univ]
      _ ≤ Fintype.card β * Fintype.card β ^ n := Nat.mul_le_mul_left _ ih
      _ = Fintype.card β ^ (n + 1) := by ring

theorem mem_listsLE {l : List β} {P : ℕ} (h : l.length ≤ P) : l ∈ listsLE β P := by
  simp only [listsLE, mem_biUnion, mem_range]
  exact ⟨l.length, by omega, mem_listsEq l⟩

theorem geom_le (A : ℕ) (hA : 2 ≤ A) (P : ℕ) : ∑ j ∈ range (P + 1), A ^ j ≤ 2 * A ^ P := by
  induction P with
  | zero => simp
  | succ P ih =>
    rw [sum_range_succ]
    have h1 : 2 * A ^ P ≤ A ^ (P + 1) := by
      rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_left _ hA
    linarith

variable (β)

/-- There are at most `2 * |β|^P` lists of length at most `P` when `|β| ≥ 2`. -/
theorem card_listsLE_le (P : ℕ) (hβ : 2 ≤ Fintype.card β) :
    (listsLE β P).card ≤ 2 * Fintype.card β ^ P := by
  calc (listsLE β P).card ≤ ∑ j ∈ range (P + 1), (listsEq β j).card := card_biUnion_le
    _ ≤ ∑ j ∈ range (P + 1), Fintype.card β ^ j :=
        Finset.sum_le_sum (fun j _ => card_listsEq_le j)
    _ ≤ 2 * Fintype.card β ^ P := geom_le _ hβ P

end lists

/-- Markov: if twice the total is at most `P` times the number of points, at least half of the
points have value at most `P`. -/
theorem markov_half {β : Type} (s : Finset β) (g : β → ℕ) (P : ℕ)
    (h : 2 * ∑ x ∈ s, g x ≤ P * s.card) :
    s.card ≤ 2 * (s.filter (fun x => g x ≤ P)).card := by
  classical
  have hsplit := Finset.card_filter_add_card_filter_not (s := s) (fun x => g x ≤ P)
  have hbig : (s.filter (fun x => ¬ g x ≤ P)).card * (P + 1) ≤ ∑ x ∈ s, g x := by
    calc (s.filter (fun x => ¬ g x ≤ P)).card * (P + 1)
        = (s.filter (fun x => ¬ g x ≤ P)).card • (P + 1) := by rw [smul_eq_mul]
      _ ≤ ∑ x ∈ s.filter (fun x => ¬ g x ≤ P), g x :=
          Finset.card_nsmul_le_sum _ _ _ (fun x hx => by
            have := (mem_filter.mp hx).2; omega)
      _ ≤ ∑ x ∈ s, g x := Finset.sum_le_sum_of_subset (filter_subset _ _)
  generalize (s.filter (fun x => g x ≤ P)).card = a at hsplit ⊢
  generalize (s.filter (fun x => ¬ g x ≤ P)).card = b at hsplit hbig
  by_contra hcon
  have hab : a < b := by omega
  have h3 : 2 * (b * (P + 1)) ≤ P * (a + b) := by
    rw [hsplit]; exact (Nat.mul_le_mul_left 2 hbig).trans h
  have h4 : P * (a + b) ≤ P * (2 * b) := Nat.mul_le_mul_left P (by omega)
  nlinarith

section main

variable {α V ι Γ : Type} [Fintype α] [Fintype V] [Fintype ι] [Fintype Γ]

open Classical in
/-- The `q`-queries that have transcript `τ` on some table. -/
noncomputable def TQ (Enc : (α → V) → ι → Γ) (tree : Finset α → PTree ι Γ (α → V)) (q : ℕ)
    (τ : List (ι × Γ)) : Finset (Finset α) :=
  (powersetCard q (univ : Finset α)).filter (fun Q => ∃ D0, (tree Q).trans (Enc D0) = τ)

open Classical in
/-- The union `T(τ)` of the queries with transcript `τ`. -/
noncomputable def TT (Enc : (α → V) → ι → Γ) (tree : Finset α → PTree ι Γ (α → V)) (q : ℕ)
    (τ : List (ι × Γ)) : Finset α :=
  (TQ Enc tree q τ).biUnion id

/-- A table is bad if it realizes a transcript of length `≤ P` whose `T` has `≥ m` addresses. -/
def IsBad (Enc : (α → V) → ι → Γ) (tree : Finset α → PTree ι Γ (α → V)) (q P m : ℕ)
    (D : α → V) : Prop :=
  ∃ τ : List (ι × Γ), τ.length ≤ P ∧ (∀ p ∈ τ, Enc D p.1 = p.2) ∧ m ≤ (TT Enc tree q τ).card

theorem mem_TQ (Enc : (α → V) → ι → Γ) (tree : Finset α → PTree ι Γ (α → V)) (q : ℕ)
    (τ : List (ι × Γ)) (Q : Finset α) :
    Q ∈ TQ Enc tree q τ ↔ Q.card = q ∧ ∃ D0, (tree Q).trans (Enc D0) = τ := by
  classical
  unfold TQ
  rw [mem_filter, mem_powersetCard]
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨subset_univ _, h.1⟩, h.2⟩⟩

theorem subset_TT (Enc : (α → V) → ι → Γ) (tree : Finset α → PTree ι Γ (α → V)) (q : ℕ)
    (τ : List (ι × Γ)) (Q : Finset α) (hQ : Q ∈ TQ Enc tree q τ) : Q ⊆ TT Enc tree q τ := by
  classical
  unfold TT
  exact Finset.subset_biUnion_of_mem id hQ

/-- Two tables that realize `τ` agree on `T(τ)` (zero error). -/
theorem agree_on_TT (Enc : (α → V) → ι → Γ) (tree : Finset α → PTree ι Γ (α → V)) (q : ℕ)
    (hcorrect : ∀ D : α → V, ∀ Q : Finset α, Q.card = q → ∀ x ∈ Q,
      (tree Q).out (Enc D) x = D x)
    (τ : List (ι × Γ)) (D D' : α → V)
    (hD : ∀ p ∈ τ, Enc D p.1 = p.2) (hD' : ∀ p ∈ τ, Enc D' p.1 = p.2)
    (x : α) (hx : x ∈ TT Enc tree q τ) : D x = D' x := by
  classical
  unfold TT at hx
  rw [mem_biUnion] at hx
  obtain ⟨Q, hQ, hxQ⟩ := hx
  rw [mem_TQ] at hQ
  obtain ⟨hcard, D0, hD0⟩ := hQ
  have h1 := (tree Q).trans_out_of_agree (Enc D0) (Enc D) (by rw [hD0]; exact hD)
  have h2 := (tree Q).trans_out_of_agree (Enc D0) (Enc D') (by rw [hD0]; exact hD')
  have e1 := hcorrect D Q hcard x hxQ
  have e2 := hcorrect D' Q hcard x hxQ
  rw [← e1, ← e2, h1.2, h2.2]

/-- A set of tables that pairwise agree on `T` has at most `|V|^(M - |T|)` elements. -/
theorem card_agree_le (A : Finset (α → V)) (T : Finset α)
    (hA : ∀ D ∈ A, ∀ D' ∈ A, ∀ x ∈ T, D x = D' x) :
    A.card * Fintype.card V ^ T.card ≤ Fintype.card V ^ Fintype.card α := by
  classical
  have h1 : (A ×ˢ (univ : Finset (T → V))).card = A.card * Fintype.card V ^ T.card := by
    rw [card_product, card_univ, Fintype.card_fun, Fintype.card_coe]
  have h2 : (univ : Finset (α → V)).card = Fintype.card V ^ Fintype.card α := by
    rw [card_univ, Fintype.card_fun]
  rw [← h1, ← h2]
  apply Finset.card_le_card_of_injOn
    (fun p : (α → V) × (T → V) => fun x => if hx : x ∈ T then p.2 ⟨x, hx⟩ else p.1 x)
  · intro _ _; exact mem_univ _
  · rintro ⟨D, g⟩ hp ⟨D', g'⟩ hp' heq
    have hDA : D ∈ A := (Finset.mem_product.mp (Finset.mem_coe.mp hp)).1
    have hDA' : D' ∈ A := (Finset.mem_product.mp (Finset.mem_coe.mp hp')).1
    have hg : g = g' := by
      funext ⟨x, hx⟩
      have := congrFun heq x
      simpa [hx] using this
    have hD : D = D' := by
      funext x
      by_cases hx : x ∈ T
      · exact hA D hDA D' hDA' x hx
      · have := congrFun heq x
        simpa [hx] using this
    rw [hg, hD]

/-- **F1, counting core (general finite types).**  If the procedure is always correct, at
least half of the pairs (table, `q`-query) stop within `P` probes, there are at least two
cells, and `8 * S^P * |Γ|^P ≤ |V|^m`, then `C(M, q) ≤ 8 * S^P * C(m, q)`. -/
theorem static_coded_core [DecidableEq α] [Nonempty V]
    (Enc : (α → V) → ι → Γ) (tree : Finset α → PTree ι Γ (α → V)) (q P m : ℕ)
    (hcorrect : ∀ D : α → V, ∀ Q : Finset α, Q.card = q → ∀ x ∈ Q,
      (tree Q).out (Enc D) x = D x)
    (hhalf : Fintype.card V ^ Fintype.card α * (Fintype.card α).choose q ≤
      2 * (((univ : Finset (α → V)) ×ˢ powersetCard q (univ : Finset α)).filter
        (fun p => ((tree p.2).trans (Enc p.1)).length ≤ P)).card)
    (hS : 2 ≤ Fintype.card ι)
    (hm : 8 * Fintype.card ι ^ P * Fintype.card Γ ^ P ≤ Fintype.card V ^ m) :
    (Fintype.card α).choose q ≤ 8 * Fintype.card ι ^ P * m.choose q := by
  classical
  obtain ⟨K, hK⟩ : ∃ K, K = (Fintype.card α).choose q := ⟨_, rfl⟩
  obtain ⟨NV, hNV⟩ : ∃ NV, NV = Fintype.card V ^ Fintype.card α := ⟨_, rfl⟩
  rw [← hK, ← hNV] at hhalf
  rw [← hK]
  rcases Nat.eq_zero_or_pos K with hK0 | hKpos
  · rw [hK0]; exact Nat.zero_le _
  have hVpos : 0 < Fintype.card V := Fintype.card_pos
  have hNpos : 0 < NV := by rw [hNV]; exact pow_pos hVpos _
  have hιpos : 0 < Fintype.card ι := by omega
  obtain ⟨c0⟩ : Nonempty ι := Fintype.card_pos_iff.mp hιpos
  obtain ⟨v0⟩ := ‹Nonempty V›
  have hΓpos : 0 < Fintype.card Γ := Fintype.card_pos_iff.mpr ⟨Enc (fun _ => v0) c0⟩
  obtain ⟨Qs, hQsdef⟩ : ∃ Qs, Qs = powersetCard q (univ : Finset α) := ⟨_, rfl⟩
  rw [← hQsdef] at hhalf
  have hQs : Qs.card = K := by rw [hQsdef, card_powersetCard, card_univ, hK]
  obtain ⟨short, hshort⟩ : ∃ short : (α → V) → Finset (Finset α), short = fun D =>
      Qs.filter (fun Q => ((tree Q).trans (Enc D)).length ≤ P) := ⟨_, rfl⟩
  have hsum : (((univ : Finset (α → V)) ×ˢ Qs).filter
      (fun p => ((tree p.2).trans (Enc p.1)).length ≤ P)).card
      = ∑ D : α → V, (short D).card := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl (fun D _ => ?_)
    rw [hshort, Finset.card_filter]
  rw [hsum] at hhalf
  have hshortK : ∀ D, (short D).card ≤ K := by
    intro D; rw [hshort, ← hQs]; exact Finset.card_filter_le _ _
  have hshortmem : ∀ D Q, Q ∈ short D → Q.card = q ∧ ((tree Q).trans (Enc D)).length ≤ P := by
    intro D Q hQ
    rw [hshort, mem_filter, hQsdef, mem_powersetCard] at hQ
    exact ⟨hQ.1.2, hQ.2⟩
  -- the bad tables
  obtain ⟨Bad, hBad⟩ : ∃ Bad : Finset (α → V),
      Bad = univ.filter (fun D => IsBad Enc tree q P m D) := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : Finset (List (ι × Γ)),
      F = (listsLE (ι × Γ) P).filter (fun τ => m ≤ (TT Enc tree q τ).card) := ⟨_, rfl⟩
  obtain ⟨Tabs, hTabs⟩ : ∃ Tabs : List (ι × Γ) → Finset (α → V),
      Tabs = fun τ => univ.filter (fun D => ∀ p ∈ τ, Enc D p.1 = p.2) := ⟨_, rfl⟩
  have hsub : Bad ⊆ F.biUnion Tabs := by
    intro D hD
    rw [hBad, mem_filter] at hD
    obtain ⟨τ, hlen, hreal, hbig⟩ := hD.2
    rw [mem_biUnion]
    refine ⟨τ, ?_, ?_⟩
    · rw [hF, mem_filter]; exact ⟨mem_listsLE hlen, hbig⟩
    · rw [hTabs, mem_filter]; exact ⟨mem_univ _, hreal⟩
  have hTabsle : ∀ τ ∈ F, (Tabs τ).card * Fintype.card V ^ m ≤ NV := by
    intro τ hτ
    rw [hF, mem_filter] at hτ
    have hagree := card_agree_le (Tabs τ) (TT Enc tree q τ) (by
      intro D hD D' hD' x hx
      rw [hTabs, mem_filter] at hD hD'
      exact agree_on_TT Enc tree q hcorrect τ D D' hD.2 hD'.2 x hx)
    rw [hNV]
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hVpos hτ.2)).trans hagree
  have hFcard : F.card ≤ 2 * (Fintype.card ι ^ P * Fintype.card Γ ^ P) := by
    have h2 : 2 ≤ Fintype.card (ι × Γ) := by
      rw [Fintype.card_prod]; nlinarith
    have := card_listsLE_le (ι × Γ) P h2
    rw [Fintype.card_prod, mul_pow] at this
    rw [hF]
    exact (Finset.card_filter_le _ _).trans this
  have hBadmul : Bad.card * Fintype.card V ^ m
      ≤ 2 * (Fintype.card ι ^ P * Fintype.card Γ ^ P) * NV := by
    calc Bad.card * Fintype.card V ^ m
        ≤ (∑ τ ∈ F, (Tabs τ).card) * Fintype.card V ^ m :=
          Nat.mul_le_mul_right _ ((card_le_card hsub).trans card_biUnion_le)
      _ = ∑ τ ∈ F, (Tabs τ).card * Fintype.card V ^ m := Finset.sum_mul _ _ _
      _ ≤ ∑ _τ ∈ F, NV := Finset.sum_le_sum hTabsle
      _ = F.card * NV := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 2 * (Fintype.card ι ^ P * Fintype.card Γ ^ P) * NV := Nat.mul_le_mul_right _ hFcard
  have hBad4 : 4 * Bad.card ≤ NV := by
    obtain ⟨X, hX⟩ : ∃ X, X = Fintype.card ι ^ P * Fintype.card Γ ^ P := ⟨_, rfl⟩
    have hXpos : 0 < X := by rw [hX]; exact Nat.mul_pos (pow_pos hιpos _) (pow_pos hΓpos _)
    have hm' : 8 * X ≤ Fintype.card V ^ m := by rw [hX, ← mul_assoc]; exact hm
    rw [← hX] at hBadmul
    have h8 : Bad.card * (8 * X) ≤ 2 * X * NV := (Nat.mul_le_mul_left _ hm').trans hBadmul
    have h9 : X * (4 * Bad.card) ≤ X * NV := by nlinarith
    exact Nat.le_of_mul_le_mul_left h9 hXpos
  -- averaging: a table that is not bad and has a quarter of its queries short
  have hex : ∃ D, ¬ IsBad Enc tree q P m D ∧ K ≤ 4 * (short D).card := by
    by_contra hno
    have hno' : ∀ D, ¬ IsBad Enc tree q P m D → 4 * (short D).card < K := by
      intro D hb
      by_contra hc
      exact hno ⟨D, hb, not_lt.mp hc⟩
    have hper : ∀ D, 4 * (short D).card
        ≤ K + 3 * K * (if IsBad Enc tree q P m D then 1 else 0) := by
      intro D
      by_cases hb : IsBad Enc tree q P m D
      · simp only [hb, if_true]; have := hshortK D; omega
      · simp only [hb, if_false]; have := hno' D hb; omega
    have hind : ∑ D : α → V, (if IsBad Enc tree q P m D then 1 else 0) = Bad.card := by
      rw [hBad]; exact (Finset.card_filter _ _).symm
    have hs4 : 4 * ∑ D : α → V, (short D).card ≤ NV * K + 3 * K * Bad.card := by
      calc 4 * ∑ D : α → V, (short D).card = ∑ D : α → V, 4 * (short D).card :=
            Finset.mul_sum _ _ _
        _ ≤ ∑ D : α → V, (K + 3 * K * (if IsBad Enc tree q P m D then 1 else 0)) :=
            Finset.sum_le_sum (fun D _ => hper D)
        _ = NV * K + 3 * K * Bad.card := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, hind, Finset.sum_const,
              Finset.card_univ, Fintype.card_fun, smul_eq_mul, hNV]
    have hNK : 0 < NV * K := Nat.mul_pos hNpos hKpos
    have hKb : 4 * (K * Bad.card) ≤ NV * K := by nlinarith
    nlinarith
  obtain ⟨D, hDgood, hDK⟩ := hex
  obtain ⟨f, hf⟩ : ∃ f : Finset α → List ι,
      f = fun Q => ((tree Q).trans (Enc D)).map Prod.fst := ⟨_, rfl⟩
  have hfib : ∀ C ∈ (short D).image f,
      ((short D).filter (fun Q => f Q = C)).card ≤ m.choose q := by
    intro C hC
    obtain ⟨Q0, hQ0, rfl⟩ := mem_image.mp hC
    obtain ⟨τ, hτ⟩ : ∃ τ, τ = (tree Q0).trans (Enc D) := ⟨_, rfl⟩
    have hτlen : τ.length ≤ P := by rw [hτ]; exact (hshortmem D Q0 hQ0).2
    have hτD : ∀ p ∈ τ, Enc D p.1 = p.2 := by
      rw [hτ]; exact (tree Q0).trans_consistent (Enc D)
    have hTlt : (TT Enc tree q τ).card < m := by
      by_contra hc
      exact hDgood ⟨τ, hτlen, hτD, not_lt.mp hc⟩
    have hsubset : (short D).filter (fun Q => f Q = f Q0)
        ⊆ powersetCard q (TT Enc tree q τ) := by
      intro Q hQ
      rw [mem_filter] at hQ
      obtain ⟨hQs', hfQ⟩ := hQ
      have hQcard : Q.card = q := (hshortmem D Q hQs').1
      have e1 := list_eq_of_consistent (Enc D) _ ((tree Q).trans_consistent (Enc D))
      have e0 := list_eq_of_consistent (Enc D) _ ((tree Q0).trans_consistent (Enc D))
      have hfQ' : ((tree Q).trans (Enc D)).map Prod.fst
          = ((tree Q0).trans (Enc D)).map Prod.fst := by
        rw [hf] at hfQ; exact hfQ
      have hQτ : (tree Q).trans (Enc D) = τ := by
        rw [hτ, ← e1, hfQ', e0]
      have hQTQ : Q ∈ TQ Enc tree q τ := (mem_TQ Enc tree q τ Q).mpr ⟨hQcard, D, hQτ⟩
      exact mem_powersetCard.mpr ⟨subset_TT Enc tree q τ Q hQTQ, hQcard⟩
    calc ((short D).filter (fun Q => f Q = f Q0)).card
        ≤ (powersetCard q (TT Enc tree q τ)).card := card_le_card hsubset
      _ = (TT Enc tree q τ).card.choose q := card_powersetCard _ _
      _ ≤ m.choose q := Nat.choose_le_choose q hTlt.le
  have himg : ((short D).image f).card ≤ 2 * Fintype.card ι ^ P := by
    refine (card_le_card ?_).trans (card_listsLE_le ι P hS)
    intro C hC
    obtain ⟨Q, hQ, rfl⟩ := mem_image.mp hC
    apply mem_listsLE
    rw [hf]
    show (List.map Prod.fst ((tree Q).trans (Enc D))).length ≤ P
    rw [List.length_map]
    exact (hshortmem D Q hQ).2
  have hfinal := Finset.card_le_mul_card_image (short D) (m.choose q) hfib
  calc K ≤ 4 * (short D).card := hDK
    _ ≤ 4 * (m.choose q * (2 * Fintype.card ι ^ P)) :=
        Nat.mul_le_mul_left 4 (hfinal.trans (Nat.mul_le_mul_left _ himg))
    _ = 8 * Fintype.card ι ^ P * m.choose q := by ring

end main

/-- **F1 (counting core), concrete form.**  Table of `M` entries of `h` bits, memory of `S ≥ 2`
cells of `w` bits with contents `Enc D`, adaptive zero-error procedure `tree Q` for every
`q`-subset `Q`.  If at least half of the `2^(hM) * C(M,q)` pairs stop within `P` probes and
`8 * S^P * 2^(wP) ≤ 2^(hm)` (true for `m = ⌈(P (w + log2 S) + 3) / h⌉`, see `F1_ceil`), then
`C(M, q) ≤ 8 * S^P * C(m, q)`, i.e. `2 S^P C(m,q) ≥ C(M,q)/4`. -/
theorem F1_core (M h S w q P m : ℕ)
    (Enc : (Fin M → Fin (2 ^ h)) → Fin S → Fin (2 ^ w))
    (tree : Finset (Fin M) → PTree (Fin S) (Fin (2 ^ w)) (Fin M → Fin (2 ^ h)))
    (hcorrect : ∀ D : Fin M → Fin (2 ^ h), ∀ Q : Finset (Fin M), Q.card = q → ∀ x ∈ Q,
      (tree Q).out (Enc D) x = D x)
    (hhalf : 2 ^ (h * M) * M.choose q ≤
      2 * (((univ : Finset (Fin M → Fin (2 ^ h))) ×ˢ powersetCard q (univ : Finset (Fin M))).filter
        (fun p => ((tree p.2).trans (Enc p.1)).length ≤ P)).card)
    (hS : 2 ≤ S)
    (hm : 8 * S ^ P * 2 ^ (w * P) ≤ 2 ^ (h * m)) :
    M.choose q ≤ 8 * S ^ P * m.choose q := by
  have : Nonempty (Fin (2 ^ h)) := ⟨⟨0, Nat.two_pow_pos h⟩⟩
  have key := static_coded_core Enc tree q P m hcorrect
    (by simpa only [Fintype.card_fin, ← pow_mul] using hhalf)
    (by simpa only [Fintype.card_fin] using hS)
    (by simpa only [Fintype.card_fin, ← pow_mul] using hm)
  simpa only [Fintype.card_fin] using key

/-- **F1 with expected probes.**  If `P` is at least twice the average number of probes over all
pairs (table, `q`-query), the conclusion of `F1_core` holds. -/
theorem F1_expected (M h S w q P m : ℕ)
    (Enc : (Fin M → Fin (2 ^ h)) → Fin S → Fin (2 ^ w))
    (tree : Finset (Fin M) → PTree (Fin S) (Fin (2 ^ w)) (Fin M → Fin (2 ^ h)))
    (hcorrect : ∀ D : Fin M → Fin (2 ^ h), ∀ Q : Finset (Fin M), Q.card = q → ∀ x ∈ Q,
      (tree Q).out (Enc D) x = D x)
    (hexp : 2 * ∑ p ∈ (univ : Finset (Fin M → Fin (2 ^ h))) ×ˢ powersetCard q (univ : Finset (Fin M)),
        ((tree p.2).trans (Enc p.1)).length ≤ P * (2 ^ (h * M) * M.choose q))
    (hS : 2 ≤ S)
    (hm : 8 * S ^ P * 2 ^ (w * P) ≤ 2 ^ (h * m)) :
    M.choose q ≤ 8 * S ^ P * m.choose q := by
  have hcard : ((univ : Finset (Fin M → Fin (2 ^ h))) ×ˢ
      powersetCard q (univ : Finset (Fin M))).card = 2 ^ (h * M) * M.choose q := by
    rw [card_product, card_univ, Fintype.card_fun, card_powersetCard, card_univ,
      Fintype.card_fin, Fintype.card_fin, ← pow_mul]
  have hmk := markov_half ((univ : Finset (Fin M → Fin (2 ^ h))) ×ˢ
      powersetCard q (univ : Finset (Fin M)))
    (fun p => ((tree p.2).trans (Enc p.1)).length) P (by rw [hcard]; exact hexp)
  rw [hcard] at hmk
  exact F1_core M h S w q P m Enc tree hcorrect hmk hS hm

/-- **F1, Las Vegas form.**  `R` is a finite nonempty set of random strings; for every string
the procedure is zero-error.  If at least half of the triples (string, table, query) stop
within `P` probes, the conclusion of `F1_core` holds. -/
theorem F1_randomized (M h S w q P m : ℕ) {R : Type} [Fintype R] [Nonempty R]
    (Enc : (Fin M → Fin (2 ^ h)) → Fin S → Fin (2 ^ w))
    (tree : R → Finset (Fin M) → PTree (Fin S) (Fin (2 ^ w)) (Fin M → Fin (2 ^ h)))
    (hcorrect : ∀ r : R, ∀ D : Fin M → Fin (2 ^ h), ∀ Q : Finset (Fin M), Q.card = q → ∀ x ∈ Q,
      (tree r Q).out (Enc D) x = D x)
    (hhalf : Fintype.card R * (2 ^ (h * M) * M.choose q) ≤
      2 * ∑ r : R, (((univ : Finset (Fin M → Fin (2 ^ h))) ×ˢ
        powersetCard q (univ : Finset (Fin M))).filter
        (fun p => ((tree r p.2).trans (Enc p.1)).length ≤ P)).card)
    (hS : 2 ≤ S)
    (hm : 8 * S ^ P * 2 ^ (w * P) ≤ 2 ^ (h * m)) :
    M.choose q ≤ 8 * S ^ P * m.choose q := by
  have hex : ∃ r : R, 2 ^ (h * M) * M.choose q ≤
      2 * (((univ : Finset (Fin M → Fin (2 ^ h))) ×ˢ
        powersetCard q (univ : Finset (Fin M))).filter
        (fun p => ((tree r p.2).trans (Enc p.1)).length ≤ P)).card := by
    by_contra hno
    have hlt : ∀ r : R, 2 * (((univ : Finset (Fin M → Fin (2 ^ h))) ×ˢ
        powersetCard q (univ : Finset (Fin M))).filter
        (fun p => ((tree r p.2).trans (Enc p.1)).length ≤ P)).card
        < 2 ^ (h * M) * M.choose q := by
      intro r
      by_contra hc
      exact hno ⟨r, not_lt.mp hc⟩
    have hsumlt := Finset.sum_lt_sum_of_nonempty (s := (univ : Finset R))
      Finset.univ_nonempty (fun r _ => hlt r)
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsumlt
    omega
  obtain ⟨r, hr⟩ := hex
  exact F1_core M h S w q P m Enc (tree r) (hcorrect r) hr hS hm

/-- `M^q ≤ q^q * C(M, q)` for `q ≤ M`, i.e. `C(M, q) ≥ (M/q)^q`. -/
theorem pow_le_pow_mul_choose : ∀ (q M : ℕ), q ≤ M → M ^ q ≤ q ^ q * M.choose q
  | 0, M, _ => by simp
  | q + 1, 0, h => by omega
  | q + 1, M + 1, h => by
    have hq : q ≤ M := by omega
    have ih := pow_le_pow_mul_choose q M hq
    have h1 : (M + 1) * q ≤ (q + 1) * M := by nlinarith
    have h2 : ((M + 1) * q) ^ q ≤ ((q + 1) * M) ^ q := Nat.pow_le_pow_left h1 q
    rw [mul_pow, mul_pow] at h2
    have h3 : (M + 1) ^ q * q ^ q ≤ (q + 1) ^ q * (q ^ q * M.choose q) :=
      h2.trans (Nat.mul_le_mul_left _ ih)
    have hqq : 0 < q ^ q := by
      rcases Nat.eq_zero_or_pos q with h0 | h0
      · rw [h0]; norm_num
      · exact pow_pos h0 q
    have h4 : (M + 1) ^ q ≤ (q + 1) ^ q * M.choose q := by
      have h4' : q ^ q * (M + 1) ^ q ≤ q ^ q * ((q + 1) ^ q * M.choose q) := by
        calc q ^ q * (M + 1) ^ q = (M + 1) ^ q * q ^ q := mul_comm _ _
          _ ≤ (q + 1) ^ q * (q ^ q * M.choose q) := h3
          _ = q ^ q * ((q + 1) ^ q * M.choose q) := by ring
      exact Nat.le_of_mul_le_mul_left h4' hqq
    have h5 : (M + 1) * M.choose q = (M + 1).choose (q + 1) * (q + 1) :=
      Nat.add_one_mul_choose_eq M q
    calc (M + 1) ^ (q + 1) = (M + 1) ^ q * (M + 1) := pow_succ _ _
      _ ≤ (q + 1) ^ q * M.choose q * (M + 1) := Nat.mul_le_mul_right _ h4
      _ = (q + 1) ^ q * ((M + 1) * M.choose q) := by ring
      _ = (q + 1) ^ q * ((M + 1).choose (q + 1) * (q + 1)) := by rw [h5]
      _ = (q + 1) ^ (q + 1) * (M + 1).choose (q + 1) := by ring

/-- The value `m = ⌈(P (w + log2 S) + 3) / h⌉` of the note satisfies the hypothesis on `m`
of `F1_core`. -/
theorem F1_ceil (h S w P : ℕ) (hh : 1 ≤ h) (hS : 1 ≤ S) :
    8 * S ^ P * 2 ^ (w * P)
      ≤ 2 ^ (h * ⌈((P : ℝ) * ((w : ℝ) + Real.logb 2 S) + 3) / (h : ℝ)⌉₊) := by
  obtain ⟨m, hmdef⟩ : ∃ m : ℕ,
      m = ⌈((P : ℝ) * ((w : ℝ) + Real.logb 2 S) + 3) / (h : ℝ)⌉₊ := ⟨_, rfl⟩
  rw [← hmdef]
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh
  have hSR : (0 : ℝ) < S := by exact_mod_cast hS
  have hle : (P : ℝ) * ((w : ℝ) + Real.logb 2 S) + 3 ≤ ((h * m : ℕ) : ℝ) := by
    have h1 := Nat.le_ceil (((P : ℝ) * ((w : ℝ) + Real.logb 2 S) + 3) / (h : ℝ))
    rw [← hmdef, div_le_iff₀ hhR] at h1
    push_cast
    linarith
  have a1 : (2 : ℝ) ^ ((P : ℝ) * (w : ℝ)) = 2 ^ (w * P) := by
    rw [mul_comm (P : ℝ) (w : ℝ), ← Nat.cast_mul, Real.rpow_natCast]
  have a2 : (2 : ℝ) ^ ((P : ℝ) * Real.logb 2 S) = (S : ℝ) ^ P := by
    rw [mul_comm (P : ℝ) (Real.logb 2 S), Real.rpow_mul (x := 2) (by norm_num),
      Real.rpow_logb (b := 2) (by norm_num) (by norm_num) hSR, Real.rpow_natCast]
  have a3 : (2 : ℝ) ^ (3 : ℝ) = 8 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  have e : (2 : ℝ) ^ ((P : ℝ) * ((w : ℝ) + Real.logb 2 S) + 3)
      = 8 * (S : ℝ) ^ P * 2 ^ (w * P) := by
    rw [Real.rpow_add (x := 2) (by norm_num), mul_add, Real.rpow_add (x := 2) (by norm_num),
      a1, a2, a3]
    ring
  have hR : 8 * (S : ℝ) ^ P * 2 ^ (w * P) ≤ (2 : ℝ) ^ (h * m) := by
    rw [← e, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hle
  exact_mod_cast hR

/-- **F1, explicit form.**  From the counting inequality with
`m = ⌈(P (w + log2 S) + 3) / h⌉`, if `1 ≤ q ≤ M`, `P ≤ q`, `2 ≤ S ≤ 2^w`, `1 ≤ h ≤ w` and
`w ≥ 3`, then `P ≥ q [log2 M - log2 (2 e q w / h) - 1] / log2 S - 3 / log2 S`. -/
theorem F1_explicit (M h S w q P : ℕ)
    (hq : 1 ≤ q) (hqM : q ≤ M) (hh : 1 ≤ h) (hhw : h ≤ w) (hw : 3 ≤ w)
    (hS : 2 ≤ S) (hSw : S ≤ 2 ^ w) (hPq : P ≤ q)
    (hcore : M.choose q ≤ 8 * S ^ P *
      (⌈((P : ℝ) * ((w : ℝ) + Real.logb 2 S) + 3) / (h : ℝ)⌉₊).choose q) :
    (q : ℝ) * (Real.logb 2 M - Real.logb 2 (2 * Real.exp 1 * q * w / h) - 1) / Real.logb 2 S
      - 3 / Real.logb 2 S ≤ P := by
  obtain ⟨m, hmdef⟩ : ∃ m : ℕ,
      m = ⌈((P : ℝ) * ((w : ℝ) + Real.logb 2 S) + 3) / (h : ℝ)⌉₊ := ⟨_, rfl⟩
  rw [← hmdef] at hcore
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hhR : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hh0 : (0 : ℝ) < h := by linarith
  have hhwR : (h : ℝ) ≤ w := by exact_mod_cast hhw
  have hwR : (3 : ℝ) ≤ w := by exact_mod_cast hw
  have hSR : (2 : ℝ) ≤ S := by exact_mod_cast hS
  have hS0 : (0 : ℝ) < S := by linarith
  have hPqR : (P : ℝ) ≤ q := by exact_mod_cast hPq
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast (hq.trans hqM)
  have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg P
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have h21 : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
  -- log2 S
  obtain ⟨lS, hlS⟩ : ∃ lS : ℝ, lS = Real.logb 2 S := ⟨_, rfl⟩
  have hlS1 : 1 ≤ lS := by
    have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num : (0 : ℝ) < 2) hSR
    rw [h21] at h1
    rw [hlS]; exact h1
  have hlSw : lS ≤ w := by
    have hSwR : (S : ℝ) ≤ 2 ^ w := by exact_mod_cast hSw
    have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) hS0 hSwR
    rw [Real.logb_pow, h21, mul_one] at h1
    rw [hlS]; exact h1
  -- the size of m
  rw [← hlS] at hmdef
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = ((P : ℝ) * ((w : ℝ) + lS) + 3) / (h : ℝ) := ⟨_, rfl⟩
  rw [← hx] at hmdef
  have hnum0 : 0 ≤ (P : ℝ) * ((w : ℝ) + lS) := mul_nonneg hP0 (by linarith)
  have hx0 : 0 ≤ x := by
    rw [hx]; exact div_nonneg (by linarith) hh0.le
  have hxh : x * h = (P : ℝ) * ((w : ℝ) + lS) + 3 := by
    rw [hx]; exact div_mul_cancel₀ _ hh0.ne'
  have hmx : (m : ℝ) < x + 1 := by rw [hmdef]; exact Nat.ceil_lt_add_one hx0
  have hPw : (P : ℝ) * ((w : ℝ) + lS) ≤ q * (2 * w) :=
    mul_le_mul hPqR (by linarith) (by linarith) (by linarith)
  have hqw : (2 : ℝ) * w ≤ 2 * q * w := by nlinarith
  have hmh : (m : ℝ) * h ≤ 4 * q * w := by
    have h1 : (m : ℝ) * h < (x + 1) * h := mul_lt_mul_of_pos_right hmx hh0
    nlinarith
  -- the counting inequality without binomials
  have hnat : M ^ q * q.factorial ≤ q ^ q * (8 * S ^ P * m ^ q) := by
    have h1 := pow_le_pow_mul_choose q M hqM
    have h2 : q.factorial * m.choose q ≤ m ^ q := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose]; exact Nat.descFactorial_le_pow m q
    calc M ^ q * q.factorial ≤ q ^ q * M.choose q * q.factorial := Nat.mul_le_mul_right _ h1
      _ ≤ q ^ q * (8 * S ^ P * m.choose q) * q.factorial :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hcore)
      _ = q ^ q * (8 * S ^ P * (q.factorial * m.choose q)) := by ring
      _ ≤ q ^ q * (8 * S ^ P * m ^ q) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2)
  have hnatR : (M : ℝ) ^ q * (q.factorial : ℝ) ≤ (q : ℝ) ^ q * (8 * (S : ℝ) ^ P * (m : ℝ) ^ q) := by
    exact_mod_cast hnat
  have hf : (0 : ℝ) < (q.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos q
  have hexp : (q : ℝ) ^ q ≤ Real.exp 1 ^ q * (q.factorial : ℝ) := by
    have h1 := Real.pow_div_factorial_le_exp (x := (q : ℝ)) (by linarith) q
    rw [div_le_iff₀ hf] at h1
    have e2 : Real.exp (q : ℝ) = Real.exp 1 ^ q := by
      rw [← Real.exp_nat_mul, mul_one]
    rw [e2] at h1; exact h1
  have hSP : 0 < (S : ℝ) ^ P := pow_pos hS0 P
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hmain : (M : ℝ) ^ q ≤ 8 * (S : ℝ) ^ P * (Real.exp 1 * m) ^ q := by
    have h3 : (M : ℝ) ^ q * (q.factorial : ℝ)
        ≤ (8 * (S : ℝ) ^ P * (Real.exp 1 * m) ^ q) * (q.factorial : ℝ) := by
      calc (M : ℝ) ^ q * (q.factorial : ℝ) ≤ (q : ℝ) ^ q * (8 * (S : ℝ) ^ P * (m : ℝ) ^ q) := hnatR
        _ ≤ (Real.exp 1 ^ q * (q.factorial : ℝ)) * (8 * (S : ℝ) ^ P * (m : ℝ) ^ q) :=
            mul_le_mul_of_nonneg_right hexp
              (mul_nonneg (mul_nonneg (by norm_num) hSP.le) (pow_nonneg hm0 q))
        _ = (8 * (S : ℝ) ^ P * (Real.exp 1 * m) ^ q) * (q.factorial : ℝ) := by
            rw [mul_pow]; ring
    exact le_of_mul_le_mul_right h3 hf
  -- e m ≤ 2 Z with Z = 2 e q w / h
  obtain ⟨Z, hZdef⟩ : ∃ Z : ℝ, Z = 2 * Real.exp 1 * q * w / h := ⟨_, rfl⟩
  rw [← hZdef, ← hlS]
  have hZh : Z * h = 2 * Real.exp 1 * q * w := by
    rw [hZdef]; exact div_mul_cancel₀ _ hh0.ne'
  have hZpos : 0 < Z := by
    rw [hZdef]
    exact div_pos (mul_pos (mul_pos (mul_pos two_pos he) (by linarith)) (by linarith)) hh0
  have hZ : Real.exp 1 * m ≤ 2 * Z := by
    have h1 : Real.exp 1 * ((m : ℝ) * h) ≤ Real.exp 1 * (4 * q * w) :=
      mul_le_mul_of_nonneg_left hmh he.le
    have h2 : Real.exp 1 * m * h ≤ 2 * Z * h := by nlinarith
    exact le_of_mul_le_mul_right h2 hh0
  have h2Zq : 0 < (2 * Z) ^ q := pow_pos (by linarith) q
  have hmain2 : (M : ℝ) ^ q ≤ 8 * (S : ℝ) ^ P * (2 * Z) ^ q :=
    hmain.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg he.le hm0) hZ q) (mul_nonneg (by norm_num) hSP.le))
  -- logarithms
  have h8 : Real.logb 2 8 = 3 := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.logb_pow, h21]; norm_num
  have h8S : (0 : ℝ) < 8 * (S : ℝ) ^ P := mul_pos (by norm_num) hSP
  have L1 : Real.logb 2 ((M : ℝ) ^ q) = q * Real.logb 2 M := Real.logb_pow 2 _ q
  have L2a : Real.logb 2 (8 * (S : ℝ) ^ P * (2 * Z) ^ q)
      = Real.logb 2 (8 * (S : ℝ) ^ P) + Real.logb 2 ((2 * Z) ^ q) :=
    Real.logb_mul h8S.ne' h2Zq.ne'
  have L2b : Real.logb 2 (8 * (S : ℝ) ^ P) = 3 + P * lS := by
    rw [Real.logb_mul (by norm_num) hSP.ne', h8, Real.logb_pow, ← hlS]
  have L2c : Real.logb 2 ((2 * Z) ^ q) = q * (1 + Real.logb 2 Z) := by
    rw [Real.logb_pow, Real.logb_mul two_ne_zero hZpos.ne', h21]
  have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (pow_pos (by linarith) q) hmain2
  rw [L1, L2a, L2b, L2c] at hlog
  rw [← sub_div, div_le_iff₀ (by linarith)]
  nlinarith

#print axioms static_coded_core
#print axioms F1_core
#print axioms F1_expected
#print axioms F1_randomized
#print axioms F1_ceil
#print axioms F1_explicit

end V106
