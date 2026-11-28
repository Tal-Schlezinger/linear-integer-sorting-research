import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
import Mathlib.Order.Monotone.Basic

/-!
# Counting core of v62 Theorem AP1

Abstract setting: a finite set `A` (inside a type `α`) is partitioned into units `U i`, `i ∈ I`.
`C : α → β` is any map. On each unit, `C` takes at most `2 ^ p i` values.
The fibre of `x` is `{y ∈ A | C y = C x}`.

Main result (`ap1_count`, division-free form, multiplied by `2 ^ c`):
if every unit has exactly `2 ^ μ` elements, then for all `j c`,

  2^c · #{x ∈ A | #fibre(x) < 2^(j+1)}
    ≤ 2^c · ∑_{i ∈ I, μ ≤ p i + j + c} #U i  +  ∑_{i ∈ I, p i + j + c < μ} #U i.

(`μ ≤ p i + j + c` is `p_U ≥ μ - j - c` and `p i + j + c < μ` is `p_U ≤ μ - j - c - 1`,
written without natural-number subtraction.)

Neither monotonicity of `C` nor the fact that units are intervals is needed;
`ap1_count_ordered` restates the theorem with these hypotheses for faithfulness.
-/

open Finset

namespace V62.AP1

variable {α β ι : Type*} [DecidableEq α] [DecidableEq β]

/-- Fibre size of `x` inside `A` under `C`. -/
def fib (A : Finset α) (C : α → β) (x : α) : ℕ := #{y ∈ A | C y = C x}

omit [DecidableEq α] in
/-- Pigeonhole core: if `S ⊆ A`, `C` takes at most `m` values on `S`, and every `x ∈ S` has
fibre (in `A`) of size `< K`, then `#S ≤ m * K`. -/
theorem card_small_le (A S : Finset α) (C : α → β) (m K : ℕ) (hSA : S ⊆ A)
    (himg : #(S.image C) ≤ m) (hsmall : ∀ x ∈ S, fib A C x < K) :
    #S ≤ m * K := by
  have h1 : #S ≤ K * #(S.image C) := by
    apply card_le_mul_card_image
    intro b hb
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hb
    have hsub : ({a ∈ S | C a = C x} : Finset α) ⊆ {y ∈ A | C y = C x} :=
      filter_subset_filter _ hSA
    exact (card_le_card hsub).trans (hsmall x hx).le
  calc #S ≤ K * #(S.image C) := h1
    _ ≤ K * m := Nat.mul_le_mul_left _ himg
    _ = m * K := Nat.mul_comm _ _

omit [DecidableEq α] in
/-- Per-unit bound: the keys of a unit `U ⊆ A` lying in fibres of size `< 2^(j+1)` number at most
`2^(p + j + 1)` when `C` takes at most `2^p` values on `U`. -/
theorem unit_small_le (A U : Finset α) (C : α → β) (p j : ℕ) (hUA : U ⊆ A)
    (himg : #(U.image C) ≤ 2 ^ p) :
    #{x ∈ U | fib A C x < 2 ^ (j + 1)} ≤ 2 ^ (p + j + 1) := by
  have h := card_small_le A {x ∈ U | fib A C x < 2 ^ (j + 1)} C (2 ^ p) (2 ^ (j + 1))
    ((filter_subset _ _).trans hUA)
    ((card_le_card (image_subset_image (filter_subset _ _))).trans himg)
    (fun x hx => (mem_filter.mp hx).2)
  calc _ ≤ 2 ^ p * 2 ^ (j + 1) := h
    _ = 2 ^ (p + j + 1) := (pow_add 2 p (j + 1)).symm

/-- General version: units need not have equal size; a unit counts as "small" when
`2 ^ (p i + j + c + 1) ≤ #U i`, and every other unit is charged its full size. -/
theorem ap1_count_general (A : Finset α) (I : Finset ι) (U : ι → Finset α)
    (hdisj : (I : Set ι).PairwiseDisjoint U) (hcover : A = I.biUnion U)
    (C : α → β) (p : ι → ℕ) (himg : ∀ i ∈ I, #((U i).image C) ≤ 2 ^ p i) (j c : ℕ)
    (small : ι → Prop) [DecidablePred small]
    (hsmall : ∀ i ∈ I, small i → 2 ^ (p i + j + c + 1) ≤ #(U i)) :
    2 ^ c * #{x ∈ A | fib A C x < 2 ^ (j + 1)} ≤
      2 ^ c * ∑ i ∈ I with ¬ small i, #(U i) + ∑ i ∈ I with small i, #(U i) := by
  have hUA : ∀ i ∈ I, U i ⊆ A := fun i hi => by
    rw [hcover]; exact subset_biUnion_of_mem U hi
  -- split the count over the units
  have hsplit : #{x ∈ A | fib A C x < 2 ^ (j + 1)} =
      ∑ i ∈ I, #{x ∈ U i | fib A C x < 2 ^ (j + 1)} := by
    have hA : ({x ∈ A | fib A C x < 2 ^ (j + 1)} : Finset α) =
        I.biUnion (fun i => {x ∈ U i | fib A C x < 2 ^ (j + 1)}) := by
      ext x
      constructor
      · intro hx
        obtain ⟨hxA, hxs⟩ := mem_filter.mp hx
        have hxA' := hxA
        rw [hcover] at hxA'
        obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hxA'
        exact mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨hxi, hxs⟩⟩
      · intro hx
        obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
        obtain ⟨hxU, hxs⟩ := mem_filter.mp hxi
        exact mem_filter.mpr ⟨hUA i hi hxU, hxs⟩
    rw [hA]
    apply card_biUnion
    intro a ha b hb hab
    exact disjoint_filter_filter (hdisj ha hb hab)
  -- per-unit bound
  have hper : ∀ i ∈ I, 2 ^ c * #{x ∈ U i | fib A C x < 2 ^ (j + 1)} ≤
      if small i then #(U i) else 2 ^ c * #(U i) := by
    intro i hi
    split_ifs with hs
    · calc 2 ^ c * #{x ∈ U i | fib A C x < 2 ^ (j + 1)}
          ≤ 2 ^ c * 2 ^ (p i + j + 1) :=
            Nat.mul_le_mul_left _ (unit_small_le A (U i) C (p i) j (hUA i hi) (himg i hi))
        _ = 2 ^ (p i + j + c + 1) := by rw [← pow_add]; congr 1; omega
        _ ≤ #(U i) := hsmall i hi hs
    · exact Nat.mul_le_mul_left _ (card_le_card (filter_subset _ _))
  calc 2 ^ c * #{x ∈ A | fib A C x < 2 ^ (j + 1)}
      = ∑ i ∈ I, 2 ^ c * #{x ∈ U i | fib A C x < 2 ^ (j + 1)} := by
        rw [hsplit, mul_sum]
    _ ≤ ∑ i ∈ I, (if small i then #(U i) else 2 ^ c * #(U i)) := sum_le_sum hper
    _ = ∑ i ∈ I with small i, #(U i) + ∑ i ∈ I with ¬ small i, 2 ^ c * #(U i) := sum_ite _ _
    _ = 2 ^ c * ∑ i ∈ I with ¬ small i, #(U i) + ∑ i ∈ I with small i, #(U i) := by
        rw [← mul_sum, add_comm]

/-- **Counting core of Theorem AP1** (division-free form). Units of exactly `2 ^ μ` keys
partition `A`; `C` takes at most `2 ^ p i` values on unit `i`. Then the number of keys whose fibre
has fewer than `2 ^ (j+1)` elements, times `2 ^ c`, is at most `2 ^ c` times the total size of
the units with `p_U ≥ μ - j - c`, plus the total size of the units with `p_U ≤ μ - j - c - 1`. -/
theorem ap1_count (A : Finset α) (I : Finset ι) (U : ι → Finset α)
    (hdisj : (I : Set ι).PairwiseDisjoint U) (hcover : A = I.biUnion U)
    (μ : ℕ) (hsize : ∀ i ∈ I, #(U i) = 2 ^ μ)
    (C : α → β) (p : ι → ℕ) (himg : ∀ i ∈ I, #((U i).image C) ≤ 2 ^ p i) (j c : ℕ) :
    2 ^ c * #{x ∈ A | #{y ∈ A | C y = C x} < 2 ^ (j + 1)} ≤
      2 ^ c * ∑ i ∈ I with μ ≤ p i + j + c, #(U i) +
        ∑ i ∈ I with p i + j + c < μ, #(U i) := by
  have h := ap1_count_general A I U hdisj hcover C p himg j c (fun i => p i + j + c < μ)
    (fun i hi hs => by
      rw [hsize i hi]
      exact Nat.pow_le_pow_right (by omega) hs)
  simp only [not_lt] at h
  exact h

/-- Same as `ap1_count`, stated with the paper's hypotheses: `A` lies in a linear order, every
unit is an interval of `A`, and `C` is monotone on `A`. (These hypotheses are not needed.) -/
theorem ap1_count_ordered {α β ι : Type*} [LinearOrder α] [LinearOrder β]
    (A : Finset α) (I : Finset ι) (U : ι → Finset α)
    (hdisj : (I : Set ι).PairwiseDisjoint U) (hcover : A = I.biUnion U)
    (_hinterval : ∀ i ∈ I, ∀ x ∈ U i, ∀ z ∈ U i, ∀ y ∈ A, x ≤ y → y ≤ z → y ∈ U i)
    (μ : ℕ) (hsize : ∀ i ∈ I, #(U i) = 2 ^ μ)
    (C : α → β) (_hmono : MonotoneOn C A)
    (p : ι → ℕ) (himg : ∀ i ∈ I, #((U i).image C) ≤ 2 ^ p i) (j c : ℕ) :
    2 ^ c * #{x ∈ A | #{y ∈ A | C y = C x} < 2 ^ (j + 1)} ≤
      2 ^ c * ∑ i ∈ I with μ ≤ p i + j + c, #(U i) +
        ∑ i ∈ I with p i + j + c < μ, #(U i) :=
  ap1_count A I U hdisj hcover μ hsize C p himg j c

end V62.AP1

#print axioms V62.AP1.ap1_count_general
#print axioms V62.AP1.ap1_count
#print axioms V62.AP1.ap1_count_ordered
