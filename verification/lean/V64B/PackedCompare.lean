import Mathlib.GroupTheory.Perm.DomMulAct
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Complex.Exponential

/-!
# Lemma PCS: packed comparison splitting lower bound (counting core and worst case)
(v64 `explorer_notes/gap_batch_pack.md`, Section 4.3)

Informal statement. In the packed comparison model (each operation performs `≤ K` comparisons
between input items and branches on the `K` outcomes), every algorithm that splits `N` distinct
items into an ordered partition with parts of `≤ q` items uses at least
`(log2 N! - N log2 q) / K` operations; for `q = ⌊√N⌋` this is `≥ N ((1/2) log2 N - log2 e) / K`.

Formal model.
* Items are `Fin N`. An input order is `σ : Equiv.Perm (Fin N)`, `σ i` = rank of item `i`.
* An ordered partition into (at most) `r` parts is `f : Fin N → Fin r`, `f i` = index of the part
  of item `i` (empty parts are allowed, so this is more general than a partition into exactly `r`
  nonempty parts; `r = N` loses nothing). `partSize f k` is the number of items of part `k`.
* `Consistent f σ`: every item of an earlier part has smaller rank than every item of a later part.
  `Splits q f σ`: all parts have `≤ q` items and `f` is consistent with `σ`.

WHAT IS PROVED
* (a) `card_consistent_le_prod_factorial`: at most `∏ k, (partSize f k)!` input orders are
  consistent with `f`; `prod_factorial_le_pow`: this is `≤ q ^ N` when all parts have `≤ q` items;
  `card_consistent_le_pow` (the two combined).
* (b) `factorial_le_card_leaves_mul`: a decision procedure (`leaf : Perm → L`, any finite leaf type
  `L`, leaves labelled by ordered partitions `out`) that is correct on all `N!` orders satisfies
  `N! ≤ |L| * q ^ N`; `leaves_ge_div` is the form `N!/q^N ≤ |L|` over the reals.
* (c) `PTree`: finitely branching trees. `PTree.leaves_le_pow_depth`: every node has `≤ B` children
  ⟹ `leaves ≤ B ^ depth`; `PTree.logb_le_depth`: with `B = 2 ^ K` and `≥ T` leaves,
  `log2 T / K ≤ depth`; `PTree.depth_lower_bound`: (b) and (c) combined.
* Worst-case Lemma PCS in an explicit model: `PCTree N r K` is an adaptive decision tree whose
  internal nodes perform `K` comparisons between items (pairs `(i, j)`, outcome `σ i < σ j`) and
  branch on the outcome vector `Fin K → Bool`, with leaves labelled by ordered partitions.
  `PCTree.factorial_le` : correct on all orders and `≤ d` operations on every order
  ⟹ `N! ≤ 2 ^ (K * d) * q ^ N`; `PCTree.exists_cost_ge` (some order needs that many operations);
  `PCTree.lower_bound` : `(log2 N! - N log2 q) / K ≤ d`; `PCTree.lower_bound_sqrt`:
  `N ((1/2) log2 N - log2 e) / K ≤ d` when `q * q ≤ N` (e.g. `q = Nat.sqrt N`,
  `PCTree.lower_bound_natSqrt`), using `stirling_lower`: `N log2 N - N log2 e ≤ log2 N!`.

NOT FORMALIZED: the average-case (entropy) version of Lemma PCS, and the "consequences" drawn
from it in the note (Albers-Hagerup, signature sorting).
-/

namespace Sortproofs.V64B.PackedCompare

open Finset
open scoped Nat

variable {N r K : ℕ}

/-! ## Ordered partitions and consistency -/

/-- `f` (item ↦ part index) is consistent with the input order `σ` (item ↦ rank): items of earlier
parts have smaller rank than items of later parts. -/
def Consistent (f : Fin N → Fin r) (σ : Equiv.Perm (Fin N)) : Prop :=
  ∀ i j, f i < f j → σ i < σ j

instance (f : Fin N → Fin r) : DecidablePred (Consistent f) := fun σ => by
  unfold Consistent; infer_instance

/-- Number of items in part `k`. -/
def partSize (f : Fin N → Fin r) (k : Fin r) : ℕ := Fintype.card {a // f a = k}

/-- `f` is a correct output for the input order `σ`: parts of at most `q` items, consistent. -/
def Splits (q : ℕ) (f : Fin N → Fin r) (σ : Equiv.Perm (Fin N)) : Prop :=
  (∀ k, partSize f k ≤ q) ∧ Consistent f σ

/-- Non-vacuity: a monotone part assignment is consistent with the identity order. -/
theorem consistent_one_of_monotone (f : Fin N → Fin r) (hf : Monotone f) : Consistent f 1 := by
  intro i j hij
  by_contra hnot
  exact absurd (hf (not_lt.mp hnot)) (not_le.mpr hij)

theorem sum_partSize (f : Fin N → Fin r) : ∑ k, partSize f k = N := by
  have h := Finset.card_eq_sum_card_fiberwise (f := f) (s := univ) (t := univ)
    (fun _ _ => mem_univ _)
  simp only [partSize, Fintype.card_subtype]
  rw [← h]
  simp

/-- A down-closed set of `Fin N` is an initial segment. -/
theorem mem_iff_lt_card_of_lower (S : Finset (Fin N))
    (hS : ∀ a ∈ S, ∀ b, b ≤ a → b ∈ S) (x : Fin N) : x ∈ S ↔ x.val < S.card := by
  constructor
  · intro hx
    have hsub : Finset.Iic x ⊆ S := fun b hb => hS x hx b (Finset.mem_Iic.mp hb)
    have h := Finset.card_le_card hsub
    rw [Fin.card_Iic] at h
    omega
  · intro hx
    by_contra hne
    have hsub : S ⊆ Finset.Iio x := fun b hb => by
      rw [Finset.mem_Iio]
      by_contra hle
      exact hne (hS b hb x (not_lt.mp hle))
    have h := Finset.card_le_card hsub
    rw [Fin.card_Iio] at h
    omega

/-- For a consistent order, the ranks of the parts before `k` form the initial segment of length
`#{i | f i < k}`. -/
theorem lt_iff_of_consistent {f : Fin N → Fin r} {σ : Equiv.Perm (Fin N)}
    (h : Consistent f σ) (k : Fin r) (x : Fin N) :
    f (σ.symm x) < k ↔ x.val < (univ.filter (fun i => f i < k)).card := by
  have hcard : (univ.filter (fun y : Fin N => f (σ.symm y) < k)).card
      = (univ.filter (fun i => f i < k)).card := by
    apply Finset.card_bij (fun y _ => σ.symm y)
    · intro y hy; simpa using hy
    · intro a _ b _ hab; exact σ.symm.injective hab
    · intro i hi; exact ⟨σ i, by simpa using hi, by simp⟩
  rw [← hcard, ← mem_iff_lt_card_of_lower]
  · simp
  · intro a ha b hba
    simp only [mem_filter, mem_univ, true_and] at ha ⊢
    by_contra hnot
    have h1 : f (σ.symm a) < f (σ.symm b) := lt_of_lt_of_le ha (not_lt.mp hnot)
    have h2 := h _ _ h1
    simp only [Equiv.apply_symm_apply] at h2
    exact absurd hba (not_le.mpr h2)

/-- Two orders consistent with the same ordered partition put the same part at every rank. -/
theorem part_of_rank_eq {f : Fin N → Fin r} {σ τ : Equiv.Perm (Fin N)}
    (hσ : Consistent f σ) (hτ : Consistent f τ) (x : Fin N) :
    f (σ.symm x) = f (τ.symm x) := by
  apply le_antisymm
  · by_contra hnot
    have hlt := not_le.mp hnot
    have h1 := (lt_iff_of_consistent hτ (f (σ.symm x)) x).mp hlt
    have h2 := (lt_iff_of_consistent hσ (f (σ.symm x)) x).mpr h1
    exact lt_irrefl _ h2
  · by_contra hnot
    have hlt := not_le.mp hnot
    have h1 := (lt_iff_of_consistent hσ (f (τ.symm x)) x).mp hlt
    have h2 := (lt_iff_of_consistent hτ (f (τ.symm x)) x).mpr h1
    exact lt_irrefl _ h2

/-! ## (a) Counting the orders consistent with an ordered partition -/

/-- (a), first half: an ordered partition with part sizes `p_k` is consistent with at most
`∏ p_k!` input orders. -/
theorem card_consistent_le_prod_factorial (f : Fin N → Fin r) :
    (univ.filter (fun σ : Equiv.Perm (Fin N) => Consistent f σ)).card
      ≤ ∏ k, (partSize f k)! := by
  rcases (univ.filter (fun σ : Equiv.Perm (Fin N) => Consistent f σ)).eq_empty_or_nonempty
    with h | ⟨σ₀, h₀⟩
  · rw [h]; simp
  · have h₀' : Consistent f σ₀ := (mem_filter.mp h₀).2
    have hstab := DomMulAct.stabilizer_card f
    rw [Fintype.card_subtype] at hstab
    unfold partSize
    rw [← hstab]
    apply Finset.card_le_card_of_injOn (fun σ => σ⁻¹ * σ₀)
    · intro σ hσ
      have hσ' : Consistent f σ := (mem_filter.mp (mem_coe.mp hσ)).2
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
      funext i
      have h1 := part_of_rank_eq hσ' h₀' (σ₀ i)
      simpa [Equiv.Perm.inv_def] using h1
    · intro σ _ σ' _ h
      simpa using h

/-- (a), second half: if every part has at most `q` items then `∏ p_k! ≤ q ^ N`. -/
theorem prod_factorial_le_pow (f : Fin N → Fin r) (q : ℕ) (hq : ∀ k, partSize f k ≤ q) :
    ∏ k, (partSize f k)! ≤ q ^ N := by
  calc ∏ k, (partSize f k)! ≤ ∏ k, q ^ partSize f k := by
        exact Finset.prod_le_prod (fun k _ =>
          (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left (hq k) _))
    _ = q ^ N := by rw [Finset.prod_pow_eq_pow_sum, sum_partSize]

/-- (a): an ordered partition with parts of at most `q` items is consistent with at most `q ^ N`
of the `N!` input orders. -/
theorem card_consistent_le_pow (f : Fin N → Fin r) (q : ℕ) (hq : ∀ k, partSize f k ≤ q) :
    (univ.filter (fun σ : Equiv.Perm (Fin N) => Consistent f σ)).card ≤ q ^ N :=
  (card_consistent_le_prod_factorial f).trans (prod_factorial_le_pow f q hq)

/-- Any set of orders for which one fixed `f` is a correct output has at most `q ^ N` elements. -/
theorem card_le_pow_of_splits (f : Fin N → Fin r) (q : ℕ) (S : Finset (Equiv.Perm (Fin N)))
    (hS : ∀ σ ∈ S, Splits q f σ) : S.card ≤ q ^ N := by
  rcases S.eq_empty_or_nonempty with h | ⟨σ₀, h₀⟩
  · rw [h]; simp
  · have hsub : S ⊆ univ.filter (fun σ : Equiv.Perm (Fin N) => Consistent f σ) := fun σ hσ =>
      mem_filter.mpr ⟨mem_univ _, (hS σ hσ).2⟩
    exact (Finset.card_le_card hsub).trans (card_consistent_le_pow f q (hS σ₀ h₀).1)

/-! ## (b) Number of leaves of a correct decision procedure -/

/-- (b): a decision procedure that sends each input order `σ` to a leaf `leaf σ`, whose leaves are
labelled by ordered partitions (`out`), and that is correct on all `N!` orders, has at least
`N! / q ^ N` leaves: `N! ≤ |L| * q ^ N`. -/
theorem factorial_le_card_leaves_mul {L : Type*} [Fintype L] [DecidableEq L]
    (leaf : Equiv.Perm (Fin N) → L) (out : L → Fin N → Fin r) (q : ℕ)
    (hcorrect : ∀ σ, Splits q (out (leaf σ)) σ) :
    N ! ≤ Fintype.card L * q ^ N := by
  have h := Finset.card_le_mul_card_image_of_maps_to (f := leaf)
    (s := (univ : Finset (Equiv.Perm (Fin N)))) (t := (univ : Finset L))
    (fun _ _ => mem_univ _) (q ^ N) (by
      intro ℓ _
      apply card_le_pow_of_splits (out ℓ) q
      intro σ hσ
      have hℓ : leaf σ = ℓ := (mem_filter.mp hσ).2
      rw [← hℓ]
      exact hcorrect σ)
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin, Finset.card_univ] at h
  rw [Nat.mul_comm]
  exact h

/-- (b) over the reals: `N! / q ^ N ≤ |L|`. -/
theorem leaves_ge_div {L : Type*} [Fintype L] [DecidableEq L]
    (leaf : Equiv.Perm (Fin N) → L) (out : L → Fin N → Fin r) (q : ℕ) (hq : 0 < q)
    (hcorrect : ∀ σ, Splits q (out (leaf σ)) σ) :
    ((N ! : ℕ) : ℝ) / (q : ℝ) ^ N ≤ (Fintype.card L : ℝ) := by
  have h := factorial_le_card_leaves_mul leaf out q hcorrect
  have hq' : (0 : ℝ) < (q : ℝ) ^ N := by positivity
  rw [div_le_iff₀ hq']
  exact_mod_cast h

/-! ## (c) Leaves and depth of a tree of bounded branching -/

/-- Finitely branching rooted trees: a leaf, or a node with `k` children. -/
inductive PTree where
  | leaf : PTree
  | node (k : ℕ) (children : Fin k → PTree) : PTree

namespace PTree

/-- Number of leaves. -/
def leaves : PTree → ℕ
  | .leaf => 1
  | .node _ c => ∑ i, (c i).leaves

/-- Depth: the largest number of nodes above a leaf (edges on a root-to-leaf path). -/
def depth : PTree → ℕ
  | .leaf => 0
  | .node _ c => 1 + Finset.univ.sup (fun i => (c i).depth)

/-- Every node has at most `B` children. -/
def Branching (B : ℕ) : PTree → Prop
  | .leaf => True
  | .node k c => k ≤ B ∧ ∀ i, (c i).Branching B

/-- A tree in which every node has at most `B` children has at most `B ^ depth` leaves. -/
theorem leaves_le_pow_depth (B : ℕ) (hB : 1 ≤ B) (t : PTree) (h : t.Branching B) :
    t.leaves ≤ B ^ t.depth := by
  induction t with
  | leaf => simp [leaves, depth]
  | node k c ih =>
    obtain ⟨hk, hc⟩ := h
    simp only [leaves, depth]
    calc ∑ i, (c i).leaves ≤ ∑ _i : Fin k, B ^ Finset.univ.sup (fun i => (c i).depth) := by
          apply Finset.sum_le_sum
          intro i _
          exact (ih i (hc i)).trans (Nat.pow_le_pow_right hB
            (Finset.le_sup (f := fun i => (c i).depth) (mem_univ i)))
      _ = k * B ^ Finset.univ.sup (fun i => (c i).depth) := by simp
      _ ≤ B * B ^ Finset.univ.sup (fun i => (c i).depth) := Nat.mul_le_mul_right _ hk
      _ = B ^ (1 + Finset.univ.sup (fun i => (c i).depth)) := by rw [pow_add, pow_one]

/-- (c), counting form: at most `2 ^ K` children per node and at least `T` leaves give
`T ≤ 2 ^ (K * depth)`. -/
theorem le_two_pow_depth (K T : ℕ) (t : PTree) (h : t.Branching (2 ^ K)) (hT : T ≤ t.leaves) :
    T ≤ 2 ^ (K * t.depth) := by
  rw [pow_mul]
  exact hT.trans (leaves_le_pow_depth (2 ^ K) Nat.one_le_two_pow t h)

/-- (c): a tree in which every node has at most `2 ^ K` children and that has at least `T` leaves
has depth at least `log2 T / K`. -/
theorem logb_le_depth (K T : ℕ) (hK : 0 < K) (hT0 : 0 < T) (t : PTree)
    (h : t.Branching (2 ^ K)) (hT : T ≤ t.leaves) :
    Real.logb 2 T / K ≤ t.depth := by
  have h1 : (T : ℝ) ≤ (2 : ℝ) ^ (K * t.depth) := by
    exact_mod_cast le_two_pow_depth K T t h hT
  have h2 : Real.logb 2 T ≤ Real.logb 2 ((2 : ℝ) ^ (K * t.depth)) :=
    Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hT0) h1
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h2
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  rw [div_le_iff₀ hK']
  push_cast at h2
  linarith

/-- (b) + (c): a tree with at most `2 ^ K` children per node whose leaves are (at least) the leaves
of a correct splitting procedure satisfies `N! ≤ 2 ^ (K * depth) * q ^ N`. -/
theorem depth_lower_bound {L : Type*} [Fintype L] [DecidableEq L]
    (leaf : Equiv.Perm (Fin N) → L) (out : L → Fin N → Fin r) (q : ℕ)
    (hcorrect : ∀ σ, Splits q (out (leaf σ)) σ)
    (t : PTree) (h : t.Branching (2 ^ K)) (hL : Fintype.card L ≤ t.leaves) :
    N ! ≤ 2 ^ (K * t.depth) * q ^ N :=
  (factorial_le_card_leaves_mul leaf out q hcorrect).trans
    (Nat.mul_le_mul_right _ (le_two_pow_depth K _ t h hL))

end PTree

/-! ## Worst-case Lemma PCS in an explicit packed comparison tree model -/

/-- A packed comparison algorithm on `N` items: either output an ordered partition, or perform one
operation, i.e. `K` comparisons between items (chosen depending on all earlier outcomes) and
branch on the vector of the `K` outcomes. -/
inductive PCTree (N r K : ℕ) where
  | out (f : Fin N → Fin r) : PCTree N r K
  | op (cmp : Fin K → Fin N × Fin N) (next : (Fin K → Bool) → PCTree N r K) : PCTree N r K

/-- Outcome vector of the comparisons `cmp` on the input order `σ`. -/
def outcome (cmp : Fin K → Fin N × Fin N) (σ : Equiv.Perm (Fin N)) : Fin K → Bool :=
  fun k => decide (σ (cmp k).1 < σ (cmp k).2)

namespace PCTree

/-- Output of the algorithm on the input order `σ`. -/
def run : PCTree N r K → Equiv.Perm (Fin N) → (Fin N → Fin r)
  | .out f, _ => f
  | .op cmp next, σ => (next (outcome cmp σ)).run σ

/-- Number of operations performed on the input order `σ`. -/
def cost : PCTree N r K → Equiv.Perm (Fin N) → ℕ
  | .out _, _ => 0
  | .op cmp next, σ => (next (outcome cmp σ)).cost σ + 1

/-- Counting core: the orders on which the algorithm is correct within `d` operations number at
most `(2 ^ K) ^ d * q ^ N`. -/
theorem card_le (t : PCTree N r K) (q d : ℕ) (S : Finset (Equiv.Perm (Fin N)))
    (hS : ∀ σ ∈ S, t.cost σ ≤ d ∧ Splits q (t.run σ) σ) :
    S.card ≤ (2 ^ K) ^ d * q ^ N := by
  induction t generalizing d S with
  | out f =>
    have h1 : S.card ≤ q ^ N := card_le_pow_of_splits f q S (fun σ hσ => (hS σ hσ).2)
    exact h1.trans (Nat.le_mul_of_pos_left _ (by positivity))
  | op cmp next ih =>
    cases d with
    | zero =>
      have hempty : S = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro σ hσ
        have := (hS σ hσ).1
        simp [cost] at this
      rw [hempty]; simp
    | succ d =>
      have h := Finset.card_le_mul_card_image_of_maps_to (f := outcome cmp) (s := S)
        (t := (univ : Finset (Fin K → Bool))) (fun _ _ => mem_univ _)
        ((2 ^ K) ^ d * q ^ N) (by
          intro b _
          apply ih b d
          intro σ hσ
          obtain ⟨hσS, hb⟩ := mem_filter.mp hσ
          obtain ⟨hc, hs⟩ := hS σ hσS
          simp only [cost, run, hb] at hc hs
          exact ⟨by omega, hs⟩)
      have hcard : (univ : Finset (Fin K → Bool)).card = 2 ^ K := by
        simp
      rw [hcard] at h
      calc S.card ≤ (2 ^ K) ^ d * q ^ N * 2 ^ K := h
        _ = (2 ^ K) ^ (d + 1) * q ^ N := by ring

/-- Lemma PCS, counting form: an algorithm that is correct on all `N!` orders and uses at most
`d` operations on each satisfies `N! ≤ 2 ^ (K * d) * q ^ N`. -/
theorem factorial_le (t : PCTree N r K) (q d : ℕ)
    (hcorrect : ∀ σ, Splits q (t.run σ) σ) (hd : ∀ σ, t.cost σ ≤ d) :
    N ! ≤ 2 ^ (K * d) * q ^ N := by
  have h := card_le t q d univ (fun σ _ => ⟨hd σ, hcorrect σ⟩)
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at h
  rw [pow_mul]
  exact h

/-- Lemma PCS, worst case: some input order needs `c` operations with `N! ≤ 2 ^ (K * c) * q ^ N`. -/
theorem exists_cost_ge (t : PCTree N r K) (q : ℕ) (hcorrect : ∀ σ, Splits q (t.run σ) σ) :
    ∃ σ, N ! ≤ 2 ^ (K * t.cost σ) * q ^ N := by
  obtain ⟨σ, -, hσ⟩ := Finset.exists_max_image (univ : Finset (Equiv.Perm (Fin N)))
    (fun σ => t.cost σ) ⟨1, mem_univ _⟩
  exact ⟨σ, factorial_le t q (t.cost σ) hcorrect (fun τ => hσ τ (mem_univ _))⟩

/-- Lemma PCS (worst case): a packed comparison algorithm (`K` comparisons per operation) that
splits every order of `N` items into an ordered partition with parts of at most `q` items performs
at least `(log2 N! - N log2 q) / K` operations on some input order. -/
theorem lower_bound (t : PCTree N r K) (q d : ℕ) (hK : 0 < K) (hq : 0 < q)
    (hcorrect : ∀ σ, Splits q (t.run σ) σ) (hd : ∀ σ, t.cost σ ≤ d) :
    (Real.logb 2 (N ! : ℕ) - N * Real.logb 2 q) / K ≤ d := by
  have h := factorial_le t q d hcorrect hd
  have h1 : ((N ! : ℕ) : ℝ) ≤ (2 : ℝ) ^ (K * d) * (q : ℝ) ^ N := by exact_mod_cast h
  have hpos : (0 : ℝ) < ((N ! : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_pos N
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h2 := Real.logb_le_logb_of_le (b := 2) (by norm_num) hpos h1
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num), mul_one] at h2
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  rw [div_le_iff₀ hK']
  push_cast at h2
  linarith

end PCTree

/-! ## The Stirling step and the bound for `q ≤ √N` -/

/-- `N log2 N - N log2 e ≤ log2 N!`. -/
theorem stirling_lower (N : ℕ) :
    N * Real.logb 2 N - N * Real.logb 2 (Real.exp 1) ≤ Real.logb 2 (N ! : ℕ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have hfac : (0 : ℝ) < ((N ! : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_pos N
    have h := Real.pow_div_factorial_le_exp (x := (N : ℝ)) hN'.le N
    rw [div_le_iff₀ hfac] at h
    have h2 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h
    rw [Real.logb_mul (Real.exp_pos _).ne' hfac.ne', Real.logb_pow] at h2
    have h3 : Real.logb 2 (Real.exp N) = N * Real.logb 2 (Real.exp 1) := by
      simp only [Real.logb, Real.log_exp]
      ring
    rw [h3] at h2
    linarith

/-- Lemma PCS with `q ≤ √N` (worst case): at least `N ((1/2) log2 N - log2 e) / K` operations. -/
theorem PCTree.lower_bound_sqrt (t : PCTree N r K) (q d : ℕ) (hK : 0 < K) (hq : 0 < q)
    (hqN : q * q ≤ N) (hcorrect : ∀ σ, Splits q (t.run σ) σ) (hd : ∀ σ, t.cost σ ≤ d) :
    N * (Real.logb 2 N / 2 - Real.logb 2 (Real.exp 1)) / K ≤ d := by
  have h := PCTree.lower_bound t q d hK hq hcorrect hd
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hqN' : (q : ℝ) ^ 2 ≤ (N : ℝ) := by
    have : q ^ 2 ≤ N := by rw [pow_two]; exact hqN
    exact_mod_cast this
  have h2 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hqN'
  rw [Real.logb_pow] at h2
  push_cast at h2
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h3 : (N : ℝ) * Real.logb 2 q ≤ N * (Real.logb 2 N / 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hN0
  have h4 := stirling_lower N
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  refine le_trans ?_ h
  apply div_le_div_of_nonneg_right _ hK'.le
  linarith

/-- Lemma PCS as stated in the note: `q = ⌊√N⌋`, `N ≥ 1`. -/
theorem PCTree.lower_bound_natSqrt (t : PCTree N r K) (d : ℕ) (hK : 0 < K) (hN : 0 < N)
    (hcorrect : ∀ σ, Splits (Nat.sqrt N) (t.run σ) σ) (hd : ∀ σ, t.cost σ ≤ d) :
    N * (Real.logb 2 N / 2 - Real.logb 2 (Real.exp 1)) / K ≤ d :=
  PCTree.lower_bound_sqrt t (Nat.sqrt N) d hK (Nat.sqrt_pos.mpr hN) (Nat.sqrt_le N) hcorrect hd

end Sortproofs.V64B.PackedCompare

#print axioms Sortproofs.V64B.PackedCompare.card_consistent_le_prod_factorial
#print axioms Sortproofs.V64B.PackedCompare.prod_factorial_le_pow
#print axioms Sortproofs.V64B.PackedCompare.card_consistent_le_pow
#print axioms Sortproofs.V64B.PackedCompare.factorial_le_card_leaves_mul
#print axioms Sortproofs.V64B.PackedCompare.leaves_ge_div
#print axioms Sortproofs.V64B.PackedCompare.PTree.leaves_le_pow_depth
#print axioms Sortproofs.V64B.PackedCompare.PTree.logb_le_depth
#print axioms Sortproofs.V64B.PackedCompare.PTree.depth_lower_bound
#print axioms Sortproofs.V64B.PackedCompare.PCTree.factorial_le
#print axioms Sortproofs.V64B.PackedCompare.PCTree.exists_cost_ge
#print axioms Sortproofs.V64B.PackedCompare.PCTree.lower_bound
#print axioms Sortproofs.V64B.PackedCompare.stirling_lower
#print axioms Sortproofs.V64B.PackedCompare.PCTree.lower_bound_sqrt
#print axioms Sortproofs.V64B.PackedCompare.PCTree.lower_bound_natSqrt
