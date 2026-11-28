import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Lemma PIG (v65, explorer "wild"), corrected form

Positions `P` (`m = |P|`), labels `L` (`N = |L|`), `q = m / N`.
A labelling `l : P → L` is *balanced* if every label is used exactly `q` times.
`bal P L q` is the finite set of balanced labellings; "probability" of an event `E`
under the uniform balanced labelling is `|{l ∈ bal | E l}| / |bal|`.

Everything is a counting statement.  The "reveal one position at a time" argument
of the note is replaced by a double count using the swap symmetry of positions:
if `S` is a set of labellings closed under swapping two positions outside `U`
and `p ∉ U`, then
`|{l ∈ S | l p = a}| * (m - |U|) = ∑_{l ∈ S} |{p' ∉ U | l p' = a}|`,
and the inner count is at most `q` (and at least `q - |U|` for balanced `l`).
-/

set_option linter.unusedSectionVars false

namespace V65.PIG

open Finset

variable {P L : Type*} [Fintype P] [DecidableEq P] [Fintype L] [DecidableEq L]

/-- Balanced labellings: every label has exactly `q` positions. -/
def bal (P L : Type*) [Fintype P] [DecidableEq P] [Fintype L] [DecidableEq L] (q : ℕ) :
    Finset (P → L) :=
  univ.filter fun l => ∀ a, (univ.filter fun p => l p = a).card = q

/-- `S` is closed under swapping two positions outside `U`. -/
def SwapClosed (S : Finset (P → L)) (U : Finset P) : Prop :=
  ∀ l ∈ S, ∀ p ∉ U, ∀ p' ∉ U, (fun x => l (Equiv.swap p p' x)) ∈ S

/-! ## The single reveal step -/

lemma card_filter_swap (S : Finset (P → L)) (U : Finset P) (h : SwapClosed S U)
    {p p' : P} (hp : p ∉ U) (hp' : p' ∉ U) (a : L) :
    (S.filter fun l => l p' = a).card = (S.filter fun l => l p = a).card := by
  refine Finset.card_nbij' (fun l x => l (Equiv.swap p p' x))
    (fun l x => l (Equiv.swap p p' x)) ?_ ?_ ?_ ?_
  · intro l hl
    simp only [mem_coe, mem_filter] at hl ⊢
    exact ⟨h l hl.1 p hp p' hp', by simpa using hl.2⟩
  · intro l hl
    simp only [mem_coe, mem_filter] at hl ⊢
    exact ⟨h l hl.1 p hp p' hp', by simpa using hl.2⟩
  · intro l _
    funext x
    simp
  · intro l _
    funext x
    simp

lemma step_sum (S : Finset (P → L)) (U : Finset P) (h : SwapClosed S U)
    {p : P} (hp : p ∉ U) (a : L) :
    (S.filter fun l => l p = a).card * (Fintype.card P - U.card)
      = ∑ l ∈ S, (Uᶜ.filter fun p' => l p' = a).card := by
  have h1 : ∑ p' ∈ Uᶜ, (S.filter fun l => l p' = a).card
      = ∑ l ∈ S, (Uᶜ.filter fun p' => l p' = a).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  rw [← h1, Finset.sum_congr rfl
    (fun p' hp' => card_filter_swap S U h hp (by simpa using hp') a),
    Finset.sum_const, Finset.card_compl, smul_eq_mul, mul_comm]

lemma step_upper {q : ℕ} (S : Finset (P → L)) (U : Finset P) (h : SwapClosed S U)
    (hfib : ∀ l ∈ S, ∀ a, (univ.filter fun p => l p = a).card ≤ q)
    {p : P} (hp : p ∉ U) (a : L) :
    (S.filter fun l => l p = a).card * (Fintype.card P - U.card) ≤ q * S.card := by
  rw [step_sum S U h hp a]
  calc ∑ l ∈ S, (Uᶜ.filter fun p' => l p' = a).card
      ≤ ∑ _l ∈ S, q := Finset.sum_le_sum (fun l hl =>
        (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans
          (hfib l hl a))
    _ = q * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

lemma step_lower {q : ℕ} (S : Finset (P → L)) (U : Finset P) (h : SwapClosed S U)
    (hfib : ∀ l ∈ S, ∀ a, q ≤ (univ.filter fun p => l p = a).card)
    {p : P} (hp : p ∉ U) (a : L) :
    (q - U.card) * S.card ≤ (S.filter fun l => l p = a).card * (Fintype.card P - U.card) := by
  rw [step_sum S U h hp a]
  calc (q - U.card) * S.card = ∑ _l ∈ S, (q - U.card) := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ l ∈ S, (Uᶜ.filter fun p' => l p' = a).card := Finset.sum_le_sum (fun l hl => by
        have hsub : (univ.filter fun p => l p = a) ⊆ (Uᶜ.filter fun p' => l p' = a) ∪ U := by
          intro x hx
          by_cases hxU : x ∈ U
          · exact mem_union_right _ hxU
          · exact mem_union_left _ (by simpa [hxU] using hx)
        have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have h2 := hfib l hl a
        omega)

/-! ## Closure of constrained sets under swaps -/

lemma SwapClosed.filter_forall {S : Finset (P → L)} {U : Finset P} (h : SwapClosed S U)
    (T : Finset P) (v : P → L) :
    SwapClosed (S.filter fun l => ∀ p ∈ T, l p = v p) (U ∪ T) := by
  intro l hl p hp p' hp'
  rw [mem_union, not_or] at hp hp'
  rw [mem_filter] at hl ⊢
  refine ⟨h l hl.1 p hp.1 p' hp'.1, fun x hx => ?_⟩
  have hxp : x ≠ p := fun e => hp.2 (e ▸ hx)
  have hxp' : x ≠ p' := fun e => hp'.2 (e ▸ hx)
  show l (Equiv.swap p p' x) = v x
  rw [Equiv.swap_apply_of_ne_of_ne hxp hxp']
  exact hl.2 x hx

lemma SwapClosed.filter_tuple {S : Finset (P → L)} {U : Finset P} (h : SwapClosed S U)
    {k : ℕ} (T : Fin k → P) (v : Fin k → L) :
    SwapClosed (S.filter fun l => ∀ i, l (T i) = v i) (U ∪ univ.image T) := by
  intro l hl p hp p' hp'
  rw [mem_union, not_or] at hp hp'
  rw [mem_filter] at hl ⊢
  refine ⟨h l hl.1 p hp.1 p' hp'.1, fun i => ?_⟩
  have hxp : T i ≠ p := fun e => hp.2 (e ▸ mem_image_of_mem T (mem_univ i))
  have hxp' : T i ≠ p' := fun e => hp'.2 (e ▸ mem_image_of_mem T (mem_univ i))
  show l (Equiv.swap p p' (T i)) = v i
  rw [Equiv.swap_apply_of_ne_of_ne hxp hxp']
  exact hl.2 i

lemma swapClosed_bal (q : ℕ) : SwapClosed (bal P L q) (∅ : Finset P) := by
  intro l hl p _ p' _
  simp only [bal, mem_filter, mem_univ, true_and] at hl ⊢
  intro a
  rw [← hl a]
  exact Finset.card_equiv (Equiv.swap p p') (by simp)

/-! ## Chains of reveal steps (finset form) -/

theorem chain_upper {q : ℕ} (S : Finset (P → L)) (U : Finset P) (h : SwapClosed S U)
    (hfib : ∀ l ∈ S, ∀ a, (univ.filter fun p => l p = a).card ≤ q)
    (T : Finset P) (hTU : Disjoint T U) (v : P → L) :
    (S.filter fun l => ∀ p ∈ T, l p = v p).card
        * (Fintype.card P - U.card).descFactorial T.card ≤ q ^ T.card * S.card := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert p T hpT ih =>
    rw [disjoint_insert_left] at hTU
    have ih := ih hTU.2
    have hp : p ∉ U ∪ T := by
      rw [mem_union, not_or]; exact ⟨hTU.1, hpT⟩
    have hstep := step_upper (q := q) (S.filter fun l => ∀ x ∈ T, l x = v x) (U ∪ T)
      (h.filter_forall T v) (fun l hl a => hfib l (mem_filter.1 hl).1 a) hp (v p)
    have heq : (S.filter fun l => ∀ x ∈ insert p T, l x = v x)
        = (S.filter fun l => ∀ x ∈ T, l x = v x).filter fun l => l p = v p := by
      ext l
      simp only [mem_filter, forall_mem_insert]
      tauto
    have hc : Fintype.card P - (U ∪ T).card = Fintype.card P - U.card - T.card := by
      rw [card_union_of_disjoint hTU.2.symm]; omega
    rw [hc] at hstep
    rw [heq, card_insert_of_notMem hpT, Nat.descFactorial_succ, pow_succ]
    set c := ((S.filter fun l => ∀ x ∈ T, l x = v x).filter fun l => l p = v p).card
    set n := Fintype.card P - U.card
    calc c * ((n - T.card) * n.descFactorial T.card)
        = (c * (n - T.card)) * n.descFactorial T.card := by ring
      _ ≤ (q * (S.filter fun l => ∀ x ∈ T, l x = v x).card) * n.descFactorial T.card :=
          Nat.mul_le_mul_right _ hstep
      _ = q * ((S.filter fun l => ∀ x ∈ T, l x = v x).card * n.descFactorial T.card) := by ring
      _ ≤ q * (q ^ T.card * S.card) := Nat.mul_le_mul_left _ ih
      _ = q ^ T.card * q * S.card := by ring

theorem chain_lower {q : ℕ} (S : Finset (P → L)) (U : Finset P) (h : SwapClosed S U)
    (hfib : ∀ l ∈ S, ∀ a, q ≤ (univ.filter fun p => l p = a).card)
    (T : Finset P) (hTU : Disjoint T U) (v : P → L) :
    (q - U.card).descFactorial T.card * S.card
      ≤ (S.filter fun l => ∀ p ∈ T, l p = v p).card
        * (Fintype.card P - U.card).descFactorial T.card := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert p T hpT ih =>
    rw [disjoint_insert_left] at hTU
    have ih := ih hTU.2
    have hp : p ∉ U ∪ T := by
      rw [mem_union, not_or]; exact ⟨hTU.1, hpT⟩
    have hstep := step_lower (q := q) (S.filter fun l => ∀ x ∈ T, l x = v x) (U ∪ T)
      (h.filter_forall T v) (fun l hl a => hfib l (mem_filter.1 hl).1 a) hp (v p)
    have heq : (S.filter fun l => ∀ x ∈ insert p T, l x = v x)
        = (S.filter fun l => ∀ x ∈ T, l x = v x).filter fun l => l p = v p := by
      ext l
      simp only [mem_filter, forall_mem_insert]
      tauto
    have hc : Fintype.card P - (U ∪ T).card = Fintype.card P - U.card - T.card := by
      rw [card_union_of_disjoint hTU.2.symm]; omega
    have hc' : q - (U ∪ T).card = q - U.card - T.card := by
      rw [card_union_of_disjoint hTU.2.symm]; omega
    rw [hc, hc'] at hstep
    rw [heq, card_insert_of_notMem hpT, Nat.descFactorial_succ, Nat.descFactorial_succ]
    set c := ((S.filter fun l => ∀ x ∈ T, l x = v x).filter fun l => l p = v p).card
    set n := Fintype.card P - U.card
    set r := q - U.card
    calc (r - T.card) * r.descFactorial T.card * S.card
        = (r - T.card) * (r.descFactorial T.card * S.card) := by ring
      _ ≤ (r - T.card) * ((S.filter fun l => ∀ x ∈ T, l x = v x).card
            * n.descFactorial T.card) := Nat.mul_le_mul_left _ ih
      _ = ((r - T.card) * (S.filter fun l => ∀ x ∈ T, l x = v x).card)
            * n.descFactorial T.card := by ring
      _ ≤ (c * (n - T.card)) * n.descFactorial T.card := Nat.mul_le_mul_right _ hstep
      _ = c * ((n - T.card) * n.descFactorial T.card) := by ring

/-! ## Chains of reveal steps (tuple form) -/

lemma tuple_filter_eq (S : Finset (P → L)) {k : ℕ} (T : Fin k → P) (v : Fin k → L)
    (l₀ : P → L) (hv : ∀ i, l₀ (T i) = v i) :
    (S.filter fun l => ∀ i, l (T i) = v i)
      = S.filter fun l => ∀ p ∈ univ.image T, l p = l₀ p := by
  ext l
  simp [hv]

theorem tuple_upper {q k : ℕ} (S : Finset (P → L)) (U : Finset P) (h : SwapClosed S U)
    (hfib : ∀ l ∈ S, ∀ a, (univ.filter fun p => l p = a).card ≤ q)
    (T : Fin k → P) (hT : Function.Injective T) (hTU : ∀ i, T i ∉ U) (v : Fin k → L) :
    (S.filter fun l => ∀ i, l (T i) = v i).card
        * (Fintype.card P - U.card).descFactorial k ≤ q ^ k * S.card := by
  rcases (S.filter fun l => ∀ i, l (T i) = v i).eq_empty_or_nonempty with he | ⟨l₀, hl₀⟩
  · rw [he]; simp
  · have hv : ∀ i, l₀ (T i) = v i := (mem_filter.1 hl₀).2
    have hcard : (univ.image T).card = k := by
      rw [card_image_of_injective _ hT]; simp
    have hdis : Disjoint (univ.image T) U := by
      rw [disjoint_left]
      intro x hx
      obtain ⟨i, -, rfl⟩ := mem_image.1 hx
      exact hTU i
    have := chain_upper S U h hfib (univ.image T) hdis l₀
    rw [hcard] at this
    rw [tuple_filter_eq S T v l₀ hv]
    exact this

theorem tuple_lower {q k : ℕ} (S : Finset (P → L)) (U : Finset P) (h : SwapClosed S U)
    (hfib : ∀ l ∈ S, ∀ a, q ≤ (univ.filter fun p => l p = a).card)
    (T : Fin k → P) (hT : Function.Injective T) (hTU : ∀ i, T i ∉ U) (v : Fin k → L) :
    (q - U.card).descFactorial k * S.card
      ≤ (S.filter fun l => ∀ i, l (T i) = v i).card
        * (Fintype.card P - U.card).descFactorial k := by
  rcases S.eq_empty_or_nonempty with he | ⟨l₁, -⟩
  · rw [he]; simp
  · have hv : ∀ i, Function.extend T v l₁ (T i) = v i := fun i => hT.extend_apply v l₁ i
    have hcard : (univ.image T).card = k := by
      rw [card_image_of_injective _ hT]; simp
    have hdis : Disjoint (univ.image T) U := by
      rw [disjoint_left]
      intro x hx
      obtain ⟨i, -, rfl⟩ := mem_image.1 hx
      exact hTU i
    have := chain_lower S U h hfib (univ.image T) hdis (Function.extend T v l₁)
    rw [hcard] at this
    rw [tuple_filter_eq S T v (Function.extend T v l₁) hv]
    exact this

/-! ## The events of Lemma PIG -/

/-- Balanced labellings with `l(T) = v`. -/
def hitSet (q : ℕ) {k : ℕ} (T : Fin k → P) (v : Fin k → L) : Finset (P → L) :=
  (bal P L q).filter fun l => ∀ i, l (T i) = v i

/-- Balanced labellings with `l(T) = l(T')`. -/
def collSet (q : ℕ) {k : ℕ} (T T' : Fin k → P) : Finset (P → L) :=
  (bal P L q).filter fun l => ∀ i, l (T i) = l (T' i)

/-- The tuples (indices `i`) that have a partner `j ≠ i` with the same label vector. -/
def partnered {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ} (Ts : ι → Fin k → P)
    (l : P → L) : Finset ι :=
  univ.filter fun i => ∃ j, j ≠ i ∧ ∀ a, l (Ts i a) = l (Ts j a)

lemma bal_fib_le (q : ℕ) :
    ∀ l ∈ bal P L q, ∀ a, (univ.filter fun p => l p = a).card ≤ q :=
  fun _ hl a => ((mem_filter.1 hl).2 a).le

lemma bal_fib_ge (q : ℕ) :
    ∀ l ∈ bal P L q, ∀ a, q ≤ (univ.filter fun p => l p = a).card :=
  fun _ hl a => ((mem_filter.1 hl).2 a).ge

/-- Balanced labellings exist when `m = N q` (the statements are not vacuous). -/
theorem bal_nonempty {q : ℕ} (hm : Fintype.card P = Fintype.card L * q) :
    (bal P L q).Nonempty := by
  obtain ⟨e⟩ : Nonempty (P ≃ L × Fin q) := Fintype.card_eq.1 (by simp [hm])
  refine ⟨fun p => (e p).1, ?_⟩
  simp only [bal, mem_filter, mem_univ, true_and]
  intro a
  have h1 : (univ.filter fun p => (e p).1 = a).card
      = (univ.filter fun x : L × Fin q => x.1 = a).card :=
    Finset.card_equiv e (by simp)
  have h2 : (univ.filter fun x : L × Fin q => x.1 = a)
      = ({a} : Finset L) ×ˢ (univ : Finset (Fin q)) := by
    ext ⟨x, y⟩
    simp [eq_comm]
  rw [h1, h2, card_product]
  simp

/-- **Counting form of `P[l(T) = v] ≤ ∏_{j<k} q/(m-j)`.** -/
theorem hit_count_le (q : ℕ) {k : ℕ} (T : Fin k → P) (hT : Function.Injective T)
    (v : Fin k → L) :
    (hitSet q T v).card * (Fintype.card P).descFactorial k ≤ q ^ k * (bal P L q).card := by
  have := tuple_upper (bal P L q) ∅ (swapClosed_bal q) (bal_fib_le q) T hT
    (fun i => notMem_empty _) v
  simpa [hitSet] using this

lemma card_bal_eq_sum (q : ℕ) {k : ℕ} (T : Fin k → P) :
    (bal P L q).card = ∑ w : Fin k → L, (hitSet q T w).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun l => fun i => l (T i)) (t := univ)
    (by intro x _; simp)]
  refine Finset.sum_congr rfl fun w _ => ?_
  congr 1
  ext l
  simp [hitSet, funext_iff]

lemma card_collSet_eq_sum (q : ℕ) {k : ℕ} (T T' : Fin k → P) :
    (collSet (L := L) q T T').card
      = ∑ w : Fin k → L, ((hitSet q T w).filter fun l => ∀ i, l (T' i) = w i).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun l => fun i => l (T i)) (t := univ)
    (by intro x _; simp)]
  refine Finset.sum_congr rfl fun w _ => ?_
  congr 1
  ext l
  simp only [collSet, hitSet, mem_filter, funext_iff]
  constructor
  · rintro ⟨⟨hb, hc⟩, hw⟩
    exact ⟨⟨hb, hw⟩, fun i => (hc i).symm.trans (hw i)⟩
  · rintro ⟨⟨hb, hw⟩, hw'⟩
    exact ⟨⟨hb, fun i => (hw i).trans (hw' i).symm⟩, hw⟩

lemma hitSet_aux {q k : ℕ} (T T' : Fin k → P) (hT : Function.Injective T)
    (hd : ∀ i j, T i ≠ T' j) (w : Fin k → L) :
    SwapClosed (hitSet (L := L) q T w) (∅ ∪ univ.image T)
      ∧ (∅ ∪ univ.image T : Finset P).card = k ∧ ∀ j, T' j ∉ (∅ ∪ univ.image T : Finset P) := by
  refine ⟨(swapClosed_bal q).filter_tuple T w, ?_, ?_⟩
  · rw [empty_union, card_image_of_injective _ hT]; simp
  · intro j hj
    rw [empty_union] at hj
    obtain ⟨i, -, hi⟩ := mem_image.1 hj
    exact hd i j hi

/-- **Counting form of `P[l(T) = l(T')] ≤ ∏_{j<k} q/(m-k-j)`.** -/
theorem coll_count_le (q : ℕ) {k : ℕ} (T T' : Fin k → P) (hT : Function.Injective T)
    (hT' : Function.Injective T') (hd : ∀ i j, T i ≠ T' j) :
    (collSet (L := L) q T T').card * (Fintype.card P - k).descFactorial k
      ≤ q ^ k * (bal P L q).card := by
  rw [card_collSet_eq_sum q T T', card_bal_eq_sum (L := L) q T, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  obtain ⟨hsc, hcard, hTU⟩ := hitSet_aux (L := L) (q := q) T T' hT hd w
  have := tuple_upper (q := q) (hitSet q T w) (∅ ∪ univ.image T) hsc
    (fun l hl a => bal_fib_le q l (mem_filter.1 hl).1 a) T' hT' hTU w
  rw [hcard] at this
  exact this

/-- **Counting form of the matching lower bound
`P[l(T) = l(T')] ≥ ∏_{j<k} (q-k-j)/(m-k-j)`.** -/
theorem coll_count_ge (q : ℕ) {k : ℕ} (T T' : Fin k → P) (hT : Function.Injective T)
    (hT' : Function.Injective T') (hd : ∀ i j, T i ≠ T' j) :
    (q - k).descFactorial k * (bal P L q).card
      ≤ (collSet (L := L) q T T').card * (Fintype.card P - k).descFactorial k := by
  rw [card_collSet_eq_sum q T T', card_bal_eq_sum (L := L) q T, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  obtain ⟨hsc, hcard, hTU⟩ := hitSet_aux (L := L) (q := q) T T' hT hd w
  have := tuple_lower (q := q) (hitSet q T w) (∅ ∪ univ.image T) hsc
    (fun l hl a => bal_fib_ge q l (mem_filter.1 hl).1 a) T' hT' hTU w
  rw [hcard] at this
  exact this

/-- First moment: the number of (labelling, partnered tuple) pairs is at most the
number of (ordered pair of tuples, labelling on which they collide) triples. -/
lemma partnered_sum_le (q : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (Ts : ι → Fin k → P) :
    ∑ l ∈ bal P L q, (partnered Ts l).card
      ≤ ∑ i, ∑ j ∈ univ.erase i, (collSet (L := L) q (Ts i) (Ts j)).card := by
  have h1 : ∀ l : P → L, (partnered Ts l).card
      ≤ ∑ i, ∑ j ∈ univ.erase i, if (∀ a, l (Ts i a) = l (Ts j a)) then 1 else 0 := by
    intro l
    unfold partnered
    rw [Finset.card_filter]
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with hex
    · obtain ⟨j, hj, hc⟩ := hex
      calc 1 = if (∀ a, l (Ts i a) = l (Ts j a)) then 1 else 0 := by simp [hc]
        _ ≤ _ := Finset.single_le_sum
            (f := fun j => if (∀ a, l (Ts i a) = l (Ts j a)) then 1 else 0)
            (fun _ _ => Nat.zero_le _) (mem_erase.2 ⟨hj, mem_univ _⟩)
    · exact Nat.zero_le _
  calc ∑ l ∈ bal P L q, (partnered Ts l).card
      ≤ ∑ l ∈ bal P L q, ∑ i, ∑ j ∈ univ.erase i,
          if (∀ a, l (Ts i a) = l (Ts j a)) then 1 else 0 :=
        Finset.sum_le_sum fun l _ => h1 l
    _ = ∑ i, ∑ j ∈ univ.erase i, ∑ l ∈ bal P L q,
          if (∀ a, l (Ts i a) = l (Ts j a)) then 1 else 0 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = _ := by simp only [collSet, Finset.card_filter]

/-- `t` pairwise disjoint tuples of `k` distinct positions need `t k ≤ m`. -/
theorem card_mul_le {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ} (Ts : ι → Fin k → P)
    (hinj : ∀ i, Function.Injective (Ts i))
    (hdisj : ∀ i j, i ≠ j → ∀ a b, Ts i a ≠ Ts j b) :
    Fintype.card ι * k ≤ Fintype.card P := by
  have hf : Function.Injective (fun x : ι × Fin k => Ts x.1 x.2) := by
    rintro ⟨i, a⟩ ⟨j, b⟩ hab
    simp only at hab
    by_cases hij : i = j
    · subst hij; rw [hinj i hab]
    · exact absurd hab (hdisj i j hij a b)
  simpa using Fintype.card_le_of_injective _ hf

/-! ## Real-number bounds -/

lemma pow_le_exp_mul_pow {m D j k : ℕ} {r : ℝ} (hD : 0 < D) (hm : m ≤ D + j)
    (hr : (j : ℝ) * k ≤ r * D) : (m : ℝ) ^ k ≤ Real.exp r * (D : ℝ) ^ k := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have h1 : (m : ℝ) ≤ D * Real.exp ((j : ℝ) / D) := by
    have h2 : (j : ℝ) / D + 1 ≤ Real.exp ((j : ℝ) / D) := Real.add_one_le_exp _
    have hm' : (m : ℝ) ≤ D + j := by exact_mod_cast hm
    calc (m : ℝ) ≤ D + j := hm'
      _ = D * ((j : ℝ) / D + 1) := by field_simp; ring
      _ ≤ D * Real.exp ((j : ℝ) / D) := by gcongr
  calc (m : ℝ) ^ k ≤ (D * Real.exp ((j : ℝ) / D)) ^ k := by gcongr
    _ = Real.exp ((k : ℝ) * ((j : ℝ) / D)) * (D : ℝ) ^ k := by
        rw [mul_pow, ← Real.exp_nat_mul]; ring
    _ ≤ Real.exp r * (D : ℝ) ^ k := by
        gcongr
        rw [← mul_div_assoc, div_le_iff₀ hD']
        linarith

lemma real_bound {A A0 q N m k D j : ℕ} {r : ℝ} (hnat : A * D ^ k ≤ q ^ k * A0)
    (hm : m = N * q) (hD : 0 < D) (hmD : m ≤ D + j) (hr : (j : ℝ) * k ≤ r * D) :
    (A : ℝ) * (N : ℝ) ^ k ≤ Real.exp r * A0 := by
  have hD' : (0 : ℝ) < (D : ℝ) ^ k := by positivity
  have h1 : (A : ℝ) * (D : ℝ) ^ k ≤ (q : ℝ) ^ k * A0 := by exact_mod_cast hnat
  have h2 := pow_le_exp_mul_pow (k := k) hD hmD hr
  have hm' : (m : ℝ) = N * q := by exact_mod_cast hm
  have h3 : (A : ℝ) * (N : ℝ) ^ k * (D : ℝ) ^ k ≤ Real.exp r * A0 * (D : ℝ) ^ k := by
    calc (A : ℝ) * (N : ℝ) ^ k * (D : ℝ) ^ k = (N : ℝ) ^ k * (A * (D : ℝ) ^ k) := by ring
      _ ≤ (N : ℝ) ^ k * ((q : ℝ) ^ k * A0) := by gcongr
      _ = (m : ℝ) ^ k * A0 := by rw [hm']; ring
      _ ≤ (Real.exp r * (D : ℝ) ^ k) * A0 := by gcongr
      _ = Real.exp r * A0 * (D : ℝ) ^ k := by ring
  exact le_of_mul_le_mul_right h3 hD'

/-- From `A ∏_{j<k}(m-j) ≤ q^k A0` and `4k² ≤ m = N q`: `A N^k ≤ e^{1/2} A0`. -/
lemma single_real {A A0 m N q k : ℕ} (hnat : A * m.descFactorial k ≤ q ^ k * A0)
    (hm : m = N * q) (hk : 4 * k ^ 2 ≤ m) :
    (A : ℝ) * (N : ℝ) ^ k ≤ Real.exp (1 / 2) * A0 := by
  have hkk := Nat.le_mul_self k
  have hkm : k ≤ m := by nlinarith
  obtain ⟨D, hD⟩ : ∃ D, D = m + 1 - k := ⟨_, rfl⟩
  have hDk : D + k = m + 1 := by omega
  have hnat' : A * D ^ k ≤ q ^ k * A0 :=
    (Nat.mul_le_mul_left _ (by rw [hD]; exact Nat.pow_sub_le_descFactorial m k)).trans hnat
  have hDr : (D : ℝ) + k = m + 1 := by exact_mod_cast hDk
  have hk' : (4 : ℝ) * (k : ℝ) ^ 2 ≤ m := by exact_mod_cast hk
  have hkk' : (k : ℝ) ≤ k * k := by exact_mod_cast hkk
  exact real_bound hnat' hm (by omega) (by omega : m ≤ D + k) (by nlinarith)

/-- From `A ∏_{j<k}(m-k-j) ≤ q^k A0` and `4k² ≤ m = N q`: `A N^k ≤ e A0`. -/
lemma pair_real {A A0 m N q k : ℕ} (hnat : A * (m - k).descFactorial k ≤ q ^ k * A0)
    (hm : m = N * q) (hk : 4 * k ^ 2 ≤ m) :
    (A : ℝ) * (N : ℝ) ^ k ≤ Real.exp 1 * A0 := by
  have hkk := Nat.le_mul_self k
  have hkm : 2 * k ≤ m := by nlinarith
  obtain ⟨D, hD⟩ : ∃ D, D = m - k + 1 - k := ⟨_, rfl⟩
  have hDk : D + 2 * k = m + 1 := by omega
  have hnat' : A * D ^ k ≤ q ^ k * A0 :=
    (Nat.mul_le_mul_left _
      (by rw [hD]; exact Nat.pow_sub_le_descFactorial (m - k) k)).trans hnat
  have hDr : (D : ℝ) + 2 * k = m + 1 := by exact_mod_cast hDk
  have hk' : (4 : ℝ) * (k : ℝ) ^ 2 ≤ m := by exact_mod_cast hk
  have hkk' : (k : ℝ) ≤ k * k := by exact_mod_cast hkk
  exact real_bound (j := 2 * k) hnat' hm (by omega) (by omega)
    (by push_cast; nlinarith)

lemma N_pow_pos {m N q k : ℕ} (hm : m = N * q) (hk : 4 * k ^ 2 ≤ m) :
    (0 : ℝ) < (N : ℝ) ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp
  · have hN : 0 < N := by
      rcases Nat.eq_zero_or_pos N with rfl | h
      · rw [hm, Nat.zero_mul] at hk
        have : 0 < k ^ 2 := by positivity
        omega
      · exact h
    positivity

lemma div_form {A A0 : ℕ} {c n : ℝ} (hn : 0 < n) (hc : 0 ≤ c)
    (h : (A : ℝ) * n ≤ c * A0) : (A : ℝ) / A0 ≤ c / n := by
  rcases Nat.eq_zero_or_pos A0 with h0 | h0
  · subst h0
    simp only [Nat.cast_zero, div_zero]
    positivity
  · have h0' : (0 : ℝ) < A0 := by exact_mod_cast h0
    rw [div_le_div_iff₀ h0' hn]
    exact h

/-! ## Lemma PIG -/

section main

variable {q k : ℕ}

/-- **Lemma PIG, first bound.** `P[l(T) = v] ≤ e^{1/2} N^{-k}` for a tuple `T` of `k`
distinct positions, `4 k² ≤ m = N q` (i.e. `k ≤ √m / 2`). -/
theorem prob_hit_le (hm : Fintype.card P = Fintype.card L * q)
    (hk : 4 * k ^ 2 ≤ Fintype.card P) (T : Fin k → P) (hT : Function.Injective T)
    (v : Fin k → L) :
    ((hitSet q T v).card : ℝ) / (bal P L q).card
      ≤ Real.exp (1 / 2) / (Fintype.card L : ℝ) ^ k :=
  div_form (N_pow_pos hm hk) (Real.exp_pos _).le
    (single_real (hit_count_le q T hT v) hm hk)

/-- Product form of the second bound, comparing prefixes of length `k0 ≤ k`:
`|{l(T) = l(T')}| N^{k0} ≤ e |bal|` when `4 k0² ≤ m`. -/
theorem coll_real_le {k0 : ℕ} (h0 : k0 ≤ k) (hm : Fintype.card P = Fintype.card L * q)
    (hk : 4 * k0 ^ 2 ≤ Fintype.card P) (T T' : Fin k → P) (hT : Function.Injective T)
    (hT' : Function.Injective T') (hd : ∀ i j, T i ≠ T' j) :
    ((collSet (L := L) q T T').card : ℝ) * (Fintype.card L : ℝ) ^ k0
      ≤ Real.exp 1 * (bal P L q).card := by
  have hsub : collSet (L := L) q T T'
      ⊆ collSet q (fun i => T (Fin.castLE h0 i)) (fun i => T' (Fin.castLE h0 i)) := by
    intro l hl
    simp only [collSet, mem_filter] at hl ⊢
    exact ⟨hl.1, fun i => hl.2 _⟩
  have hc : ((collSet (L := L) q T T').card : ℝ)
      ≤ (collSet (L := L) q (fun i => T (Fin.castLE h0 i))
          (fun i => T' (Fin.castLE h0 i))).card := by
    exact_mod_cast Finset.card_le_card hsub
  have hp := pair_real (coll_count_le (L := L) q (fun i => T (Fin.castLE h0 i))
    (fun i => T' (Fin.castLE h0 i)) (hT.comp (Fin.castLE_injective h0))
    (hT'.comp (Fin.castLE_injective h0)) (fun i j => hd _ _)) hm hk
  have hN := N_pow_pos hm hk
  calc ((collSet (L := L) q T T').card : ℝ) * (Fintype.card L : ℝ) ^ k0
      ≤ (collSet (L := L) q (fun i => T (Fin.castLE h0 i))
          (fun i => T' (Fin.castLE h0 i))).card * (Fintype.card L : ℝ) ^ k0 := by gcongr
    _ ≤ _ := hp

/-- **Lemma PIG, second bound (prefix form).** `P[l(T) = l(T')] ≤ e N^{-k0}` for disjoint
tuples of `k ≥ k0` distinct positions, `4 k0² ≤ m = N q`. -/
theorem prob_coll_le_prefix {k0 : ℕ} (h0 : k0 ≤ k)
    (hm : Fintype.card P = Fintype.card L * q)
    (hk : 4 * k0 ^ 2 ≤ Fintype.card P) (T T' : Fin k → P) (hT : Function.Injective T)
    (hT' : Function.Injective T') (hd : ∀ i j, T i ≠ T' j) :
    ((collSet (L := L) q T T').card : ℝ) / (bal P L q).card
      ≤ Real.exp 1 / (Fintype.card L : ℝ) ^ k0 :=
  div_form (N_pow_pos hm hk) (Real.exp_pos _).le (coll_real_le h0 hm hk T T' hT hT' hd)

/-- **Lemma PIG, second bound.** `P[l(T) = l(T')] ≤ e N^{-k}` for disjoint tuples of `k`
distinct positions, `4 k² ≤ m = N q`. -/
theorem prob_coll_le (hm : Fintype.card P = Fintype.card L * q)
    (hk : 4 * k ^ 2 ≤ Fintype.card P) (T T' : Fin k → P) (hT : Function.Injective T)
    (hT' : Function.Injective T') (hd : ∀ i j, T i ≠ T' j) :
    ((collSet (L := L) q T T').card : ℝ) / (bal P L q).card
      ≤ Real.exp 1 / (Fintype.card L : ℝ) ^ k :=
  prob_coll_le_prefix le_rfl hm hk T T' hT hT' hd

/-- **Matching lower bound** (not in the note): with `2k ≤ q`,
`P[l(T) = l(T')] ≥ N^{-k} (1 - 2k/q)^k = N^{-k} (1 - 2kN/m)^k`, in product form. -/
theorem coll_real_ge (hq : 0 < q) (h2 : 2 * k ≤ q)
    (hm : Fintype.card P = Fintype.card L * q) (T T' : Fin k → P)
    (hT : Function.Injective T) (hT' : Function.Injective T') (hd : ∀ i j, T i ≠ T' j) :
    (1 - 2 * (k : ℝ) / q) ^ k * (bal P L q).card
      ≤ ((collSet (L := L) q T T').card : ℝ) * (Fintype.card L : ℝ) ^ k := by
  have hnat : (q - 2 * k) ^ k * (bal P L q).card
      ≤ (collSet (L := L) q T T').card * (Fintype.card P) ^ k := by
    calc (q - 2 * k) ^ k * (bal P L q).card
        ≤ (q - k).descFactorial k * (bal P L q).card :=
          Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left (by omega) k).trans
            (Nat.pow_sub_le_descFactorial (q - k) k))
      _ ≤ (collSet (L := L) q T T').card * (Fintype.card P - k).descFactorial k :=
          coll_count_ge q T T' hT hT' hd
      _ ≤ (collSet (L := L) q T T').card * (Fintype.card P) ^ k :=
          Nat.mul_le_mul_left _ ((Nat.descFactorial_le_pow _ _).trans
            (Nat.pow_le_pow_left (Nat.sub_le _ _) k))
  have hr : ((q : ℝ) - 2 * k) ^ k * (bal P L q).card
      ≤ ((collSet (L := L) q T T').card : ℝ) * (Fintype.card P : ℝ) ^ k := by
    have := (Nat.cast_le (α := ℝ)).2 hnat
    push_cast [Nat.cast_sub h2] at this
    exact this
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hm' : (Fintype.card P : ℝ) = Fintype.card L * q := by exact_mod_cast hm
  have he : (1 - 2 * (k : ℝ) / q) ^ k = ((q : ℝ) - 2 * k) ^ k / (q : ℝ) ^ k := by
    rw [← div_pow]
    congr 1
    field_simp
  rw [he, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  calc ((q : ℝ) - 2 * k) ^ k * (bal P L q).card
      ≤ ((collSet (L := L) q T T').card : ℝ) * (Fintype.card P : ℝ) ^ k := hr
    _ = ((collSet (L := L) q T T').card : ℝ) * (Fintype.card L : ℝ) ^ k * (q : ℝ) ^ k := by
        rw [hm']; ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Lemma PIG, first moment (prefix form).** For `t = |ι|` pairwise disjoint tuples of
`k ≥ k0` distinct positions each, fixed independently of the labelling, the expected
fraction of tuples having a partner with the same label vector is at most
`e (t-1) N^{-k0}`, provided `4 k0² ≤ m = N q`. -/
theorem partner_fraction_le_prefix {k0 : ℕ} (h0 : k0 ≤ k)
    (hm : Fintype.card P = Fintype.card L * q) (hk : 4 * k0 ^ 2 ≤ Fintype.card P)
    (Ts : ι → Fin k → P) (hinj : ∀ i, Function.Injective (Ts i))
    (hdisj : ∀ i j, i ≠ j → ∀ a b, Ts i a ≠ Ts j b) :
    (∑ l ∈ bal P L q, ((partnered Ts l).card : ℝ) / Fintype.card ι) / (bal P L q).card
      ≤ Real.exp 1 * ((Fintype.card ι - 1 : ℕ) : ℝ) / (Fintype.card L : ℝ) ^ k0 := by
  have hN := N_pow_pos hm hk
  have hsum : ((∑ l ∈ bal P L q, (partnered Ts l).card : ℕ) : ℝ) * (Fintype.card L : ℝ) ^ k0
      ≤ (Fintype.card ι : ℝ) * ((Fintype.card ι - 1 : ℕ) : ℝ)
        * (Real.exp 1 * (bal P L q).card) := by
    have h1 : ((∑ l ∈ bal P L q, (partnered Ts l).card : ℕ) : ℝ)
        ≤ ((∑ i, ∑ j ∈ univ.erase i, (collSet (L := L) q (Ts i) (Ts j)).card : ℕ) : ℝ) := by
      exact_mod_cast partnered_sum_le q Ts
    calc ((∑ l ∈ bal P L q, (partnered Ts l).card : ℕ) : ℝ) * (Fintype.card L : ℝ) ^ k0
        ≤ ((∑ i, ∑ j ∈ univ.erase i, (collSet (L := L) q (Ts i) (Ts j)).card : ℕ) : ℝ)
            * (Fintype.card L : ℝ) ^ k0 := by gcongr
      _ = ∑ i, ∑ j ∈ univ.erase i,
            ((collSet (L := L) q (Ts i) (Ts j)).card : ℝ) * (Fintype.card L : ℝ) ^ k0 := by
          push_cast
          simp only [Finset.sum_mul]
      _ ≤ ∑ i : ι, ∑ _j ∈ univ.erase i, (Real.exp 1 * (bal P L q).card) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj =>
            coll_real_le h0 hm hk (Ts i) (Ts j) (hinj i) (hinj j)
              (hdisj i j (ne_of_mem_erase hj).symm)
      _ = (Fintype.card ι : ℝ) * ((Fintype.card ι - 1 : ℕ) : ℝ)
            * (Real.exp 1 * (bal P L q).card) := by
          simp only [Finset.sum_const, Finset.card_erase_of_mem (mem_univ _), Finset.card_univ,
            nsmul_eq_mul]
          ring
  have hs : ∑ l ∈ bal P L q, ((partnered Ts l).card : ℝ) / Fintype.card ι
      = ((∑ l ∈ bal P L q, (partnered Ts l).card : ℕ) : ℝ) / Fintype.card ι := by
    push_cast
    simp only [div_eq_mul_inv, Finset.sum_mul]
  rw [hs]
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with ht | ht
  · rw [ht]; simp
  rcases Nat.eq_zero_or_pos (bal P L q).card with hA | hA
  · rw [hA]
    simp only [Nat.cast_zero, div_zero]
    positivity
  · have ht' : (0 : ℝ) < Fintype.card ι := by exact_mod_cast ht
    have hA' : (0 : ℝ) < (bal P L q).card := by exact_mod_cast hA
    rw [div_div, div_le_div_iff₀ (by positivity) hN]
    exact hsum.trans_eq (by ring)

/-- **Lemma PIG, first moment.** Expected partner fraction `≤ e (t-1) N^{-k}`. -/
theorem partner_fraction_le
    (hm : Fintype.card P = Fintype.card L * q) (hk : 4 * k ^ 2 ≤ Fintype.card P)
    (Ts : ι → Fin k → P) (hinj : ∀ i, Function.Injective (Ts i))
    (hdisj : ∀ i j, i ≠ j → ∀ a b, Ts i a ≠ Ts j b) :
    (∑ l ∈ bal P L q, ((partnered Ts l).card : ℝ) / Fintype.card ι) / (bal P L q).card
      ≤ Real.exp 1 * ((Fintype.card ι - 1 : ℕ) : ℝ) / (Fintype.card L : ℝ) ^ k :=
  partner_fraction_le_prefix le_rfl hm hk Ts hinj hdisj

/-- **Lemma PIG, first moment, crude form.** Expected partner fraction
`≤ e (m/k) N^{-k}` (since `t k ≤ m`). -/
theorem partner_fraction_le_div (hk0 : 0 < k)
    (hm : Fintype.card P = Fintype.card L * q) (hk : 4 * k ^ 2 ≤ Fintype.card P)
    (Ts : ι → Fin k → P) (hinj : ∀ i, Function.Injective (Ts i))
    (hdisj : ∀ i j, i ≠ j → ∀ a b, Ts i a ≠ Ts j b) :
    (∑ l ∈ bal P L q, ((partnered Ts l).card : ℝ) / Fintype.card ι) / (bal P L q).card
      ≤ Real.exp 1 * ((Fintype.card P : ℝ) / k) / (Fintype.card L : ℝ) ^ k := by
  refine (partner_fraction_le hm hk Ts hinj hdisj).trans ?_
  have hN := N_pow_pos hm hk
  have hk0' : (0 : ℝ) < k := by exact_mod_cast hk0
  have h1 : ((Fintype.card ι - 1 : ℕ) : ℝ) ≤ (Fintype.card P : ℝ) / k := by
    rw [le_div_iff₀ hk0']
    have h2 : ((Fintype.card ι - 1 : ℕ) : ℝ) ≤ Fintype.card ι := by
      exact_mod_cast Nat.sub_le _ _
    have h3 : (Fintype.card ι : ℝ) * k ≤ Fintype.card P := by
      exact_mod_cast card_mul_le Ts hinj hdisj
    nlinarith
  gcongr

/-- **Consequence for `m = N^s`, tuples of `s+1` keys.** The expected partner fraction is
at most `e / ((s+1) N)` (small only when `N` is large). -/
theorem partner_fraction_le_pow {s : ℕ} (hP : Fintype.card P = Fintype.card L ^ s)
    (hm : Fintype.card P = Fintype.card L * q) (hk : 4 * (s + 1) ^ 2 ≤ Fintype.card P)
    (Ts : ι → Fin (s + 1) → P) (hinj : ∀ i, Function.Injective (Ts i))
    (hdisj : ∀ i j, i ≠ j → ∀ a b, Ts i a ≠ Ts j b) :
    (∑ l ∈ bal P L q, ((partnered Ts l).card : ℝ) / Fintype.card ι) / (bal P L q).card
      ≤ Real.exp 1 / (((s : ℝ) + 1) * Fintype.card L) := by
  refine (partner_fraction_le_div (Nat.succ_pos s) hm hk Ts hinj hdisj).trans_eq ?_
  have hN : (Fintype.card L : ℝ) ≠ 0 := by
    have h := N_pow_pos hm hk
    intro h0
    rw [h0] at h
    simp at h
  have hP' : (Fintype.card P : ℝ) = (Fintype.card L : ℝ) ^ s := by exact_mod_cast hP
  have hs : ((s : ℝ) + 1) ≠ 0 := by positivity
  rw [hP', pow_succ, Nat.cast_succ]
  field_simp

end main

end V65.PIG

#print axioms V65.PIG.bal_nonempty
#print axioms V65.PIG.hit_count_le
#print axioms V65.PIG.coll_count_le
#print axioms V65.PIG.coll_count_ge
#print axioms V65.PIG.card_mul_le
#print axioms V65.PIG.prob_hit_le
#print axioms V65.PIG.prob_coll_le
#print axioms V65.PIG.prob_coll_le_prefix
#print axioms V65.PIG.coll_real_ge
#print axioms V65.PIG.partner_fraction_le
#print axioms V65.PIG.partner_fraction_le_prefix
#print axioms V65.PIG.partner_fraction_le_div
#print axioms V65.PIG.partner_fraction_le_pow
