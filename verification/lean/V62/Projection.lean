/-
v48 Lemma 2 (exact order-preserving projection), the key bit lemma, and the
companion fact "fibres of a monotone map are order-convex".

Words are modelled as natural numbers (w-bit words are those below 2^w, but
nothing below needs the bound), bits via `Nat.testBit`, and
`msb n = Nat.log 2 n` (meaningful for `n > 0`).
-/
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Monotone.Basic

namespace V62.Projection

open Finset

/-- Most significant bit position of a positive natural number. -/
def msb (n : ℕ) : ℕ := Nat.log 2 n

/-- The set of branching positions `R(A) = { msb (x xor y) : x, y ∈ A, x ≠ y }`. -/
def R (A : Finset ℕ) : Finset ℕ :=
  ((A ×ˢ A).filter (fun q => q.1 ≠ q.2)).image (fun q => msb (q.1 ^^^ q.2))

/-- Rank of a position `p` in `P`: the number of elements of `P` below `p`. -/
def rank (P : Finset ℕ) (p : ℕ) : ℕ := (P.filter (· < p)).card

/-- Projection of `x` onto the positions `P`: the bits of `x` at the positions of `P`,
packed in increasing order of position. -/
def proj (P : Finset ℕ) (x : ℕ) : ℕ :=
  ∑ p ∈ P.filter (fun p => x.testBit p), 2 ^ rank P p

lemma mem_R {A : Finset ℕ} {x y : ℕ} (hx : x ∈ A) (hy : y ∈ A) (hxy : x ≠ y) :
    msb (x ^^^ y) ∈ R A := by
  unfold R
  exact mem_image.2 ⟨(x, y), mem_filter.2 ⟨mem_product.2 ⟨hx, hy⟩, hxy⟩, rfl⟩

lemma xor_ne_zero {x y : ℕ} (h : x ≠ y) : x ^^^ y ≠ 0 := by
  intro h0
  apply h
  apply Nat.eq_of_testBit_eq
  intro i
  have := congrArg (fun n => n.testBit i) h0
  simp only [Nat.testBit_xor, Nat.zero_testBit] at this
  cases hx : x.testBit i <;> cases hy : y.testBit i <;> simp_all

/-- For `n > 0`, bit `msb n` of `n` is set and all higher bits are clear. -/
lemma testBit_msb {n : ℕ} (hn : n ≠ 0) : n.testBit (msb n) = true := by
  by_contra h
  have h' : n.testBit (msb n) = false := by simpa using h
  have hlt : n < 2 ^ msb n := by
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h'
    · apply Nat.testBit_lt_two_pow
      calc n < 2 ^ (msb n).succ := Nat.lt_pow_succ_log_self Nat.one_lt_two n
        _ ≤ 2 ^ i := Nat.pow_le_pow_right Nat.two_pos hi
  exact absurd (Nat.pow_log_le_self 2 hn) (not_le.2 hlt)

lemma testBit_above_msb (n : ℕ) {i : ℕ} (hi : msb n < i) : n.testBit i = false := by
  apply Nat.testBit_lt_two_pow
  calc n < 2 ^ (msb n).succ := Nat.lt_pow_succ_log_self Nat.one_lt_two n
    _ ≤ 2 ^ i := Nat.pow_le_pow_right Nat.two_pos hi

/-- Two words agree on every bit above `msb (x xor y)`. -/
lemma agree_above_msb_xor (x y : ℕ) {i : ℕ} (hi : msb (x ^^^ y) < i) :
    x.testBit i = y.testBit i := by
  have := testBit_above_msb (x ^^^ y) hi
  rw [Nat.testBit_xor] at this
  cases hx : x.testBit i <;> cases hy : y.testBit i <;> simp_all

/-- **Key bit lemma.** For `x < y`, at the highest differing bit `d = msb (x xor y)`,
`y` has a 1 and `x` has a 0, and they agree on all bits above `d`. -/
theorem key_bit {x y : ℕ} (hxy : x < y) :
    x.testBit (msb (x ^^^ y)) = false ∧ y.testBit (msb (x ^^^ y)) = true ∧
      ∀ i, msb (x ^^^ y) < i → x.testBit i = y.testBit i := by
  have hne : x ^^^ y ≠ 0 := xor_ne_zero hxy.ne
  have hd := testBit_msb hne
  rw [Nat.testBit_xor] at hd
  have hab := fun i (hi : msb (x ^^^ y) < i) => agree_above_msb_xor x y hi
  refine ⟨?_, ?_, hab⟩
  · cases hx : x.testBit (msb (x ^^^ y)) <;> cases hy : y.testBit (msb (x ^^^ y))
    all_goals simp_all
    exact absurd (Nat.lt_of_testBit _ hy hx (fun j hj => (hab j hj).symm)) (not_lt.2 hxy.le)
  · cases hx : x.testBit (msb (x ^^^ y)) <;> cases hy : y.testBit (msb (x ^^^ y))
    all_goals simp_all
    exact absurd (Nat.lt_of_testBit _ hy hx (fun j hj => (hab j hj).symm)) (not_lt.2 hxy.le)

/-- Packing all of `Q` with weights `2 ^ rank` gives less than `2 ^ |Q|`. -/
lemma sum_two_pow_rank_lt (Q : Finset ℕ) : ∑ p ∈ Q, 2 ^ rank Q p < 2 ^ Q.card := by
  induction Q using Finset.induction_on_max with
  | empty => simp
  | insert a s hlt ih =>
    have ha : a ∉ s := fun h => lt_irrefl a (hlt a h)
    rw [sum_insert ha, card_insert_of_notMem ha]
    have hra : rank (insert a s) a = s.card := by
      unfold rank
      rw [filter_insert, ite_eq_right (lt_irrefl a), filter_true_of_mem hlt]
    have hrs : ∑ p ∈ s, 2 ^ rank (insert a s) p = ∑ p ∈ s, 2 ^ rank s p := by
      apply sum_congr rfl
      intro p hp
      unfold rank
      rw [filter_insert, ite_eq_right (not_lt.2 (hlt p hp).le)]
    rw [hra, hrs, pow_succ]
    omega

lemma proj_lt (P : Finset ℕ) (x : ℕ) : proj P x < 2 ^ P.card :=
  lt_of_le_of_lt (sum_le_sum_of_subset (filter_subset _ _)) (sum_two_pow_rank_lt P)

/-- **v48 Lemma 2 core.** If `x < y` and their highest differing position lies in `P`,
then `proj P x < proj P y`. -/
theorem proj_lt_proj {P : Finset ℕ} {x y : ℕ} (hxy : x < y) (hd : msb (x ^^^ y) ∈ P) :
    proj P x < proj P y := by
  obtain ⟨hx0, hy1, hagree⟩ := key_bit hxy
  set d := msb (x ^^^ y)
  let g : ℕ → ℕ → ℕ := fun z p => if z.testBit p then 2 ^ rank P p else 0
  have hproj : ∀ z, proj P z = ∑ p ∈ P, g z p := fun z => by
    unfold proj; rw [sum_filter]
  -- split off the positions below `d`
  have hsplit : ∀ z, ∑ p ∈ P, g z p =
      ∑ p ∈ P.filter (· < d), g z p + ∑ p ∈ P.filter (fun p => ¬ p < d), g z p :=
    fun z => (sum_filter_add_sum_filter_not P (· < d) (g z)).symm
  have hdmem : d ∈ P.filter (fun p => ¬ p < d) := mem_filter.2 ⟨hd, lt_irrefl d⟩
  have hhigh : ∀ z, ∑ p ∈ P.filter (fun p => ¬ p < d), g z p =
      g z d + ∑ p ∈ (P.filter (fun p => ¬ p < d)).erase d, g z p :=
    fun z => (add_sum_erase _ _ hdmem).symm
  have hsame : ∑ p ∈ (P.filter (fun p => ¬ p < d)).erase d, g x p =
      ∑ p ∈ (P.filter (fun p => ¬ p < d)).erase d, g y p := by
    apply sum_congr rfl
    intro p hp
    have hp' := mem_erase.1 hp
    have hgt : d < p := lt_of_le_of_ne (not_lt.1 (mem_filter.1 hp'.2).2) (Ne.symm hp'.1)
    simp only [g, hagree p hgt]
  -- the low part of `x` is below `2 ^ rank P d`
  have hlow : ∑ p ∈ P.filter (· < d), g x p < 2 ^ rank P d := by
    set Q := P.filter (· < d)
    have h1 : ∑ p ∈ Q, g x p ≤ ∑ p ∈ Q, 2 ^ rank P p := by
      apply sum_le_sum
      intro p _
      simp only [g]
      split_ifs <;> simp
    have h2 : ∑ p ∈ Q, 2 ^ rank P p = ∑ p ∈ Q, 2 ^ rank Q p := by
      apply sum_congr rfl
      intro p hp
      have hpd : p < d := (mem_filter.1 hp).2
      unfold rank
      congr 2
      ext q
      simp only [Q, mem_filter]
      constructor
      · rintro ⟨hq, hqp⟩; exact ⟨⟨hq, lt_trans hqp hpd⟩, hqp⟩
      · rintro ⟨⟨hq, _⟩, hqp⟩; exact ⟨hq, hqp⟩
    have h3 := sum_two_pow_rank_lt Q
    exact lt_of_le_of_lt (h1.trans_eq h2) h3
  have hgx : g x d = 0 := by simp [g, hx0]
  have hgy : g y d = 2 ^ rank P d := by simp [g, hy1]
  rw [hproj, hproj, hsplit, hsplit, hhigh, hhigh, hgx, hgy, hsame]
  omega

/-- **v48 Lemma 2 (exact order-preserving projection).** If `R(A) ⊆ P`, then the
projection onto `P` is strictly increasing on `A`. -/
theorem proj_strictMonoOn {A P : Finset ℕ} (hR : R A ⊆ P) :
    StrictMonoOn (proj P) (A : Set ℕ) := by
  intro x hx y hy hxy
  exact proj_lt_proj hxy (hR (mem_R hx hy hxy.ne))

/-- The same statement phrased for `w`-bit words, with the codes being `|P|`-bit words. -/
theorem proj_strictMonoOn_words {w : ℕ} {A P : Finset ℕ} (_hA : ∀ x ∈ A, x < 2 ^ w)
    (hR : R A ⊆ P) :
    StrictMonoOn (proj P) (A : Set ℕ) ∧ ∀ x, proj P x < 2 ^ P.card :=
  ⟨proj_strictMonoOn hR, proj_lt P⟩

/-- **Fibres of a monotone map are order-convex** (on a set `S`). -/
theorem fibre_convex_on {α β : Type*} [Preorder α] [PartialOrder β] {S : Set α}
    {C : α → β} (hC : MonotoneOn C S) {x y z : α} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (hxy : x ≤ y) (hyz : y ≤ z) (h : C x = C z) : C y = C x :=
  le_antisymm (h ▸ hC hy hz hyz) (hC hx hy hxy)

/-- Global version: fibres of a monotone map are order-convex. -/
theorem fibre_convex {α β : Type*} [Preorder α] [PartialOrder β] {C : α → β}
    (hC : Monotone C) {x y z : α} (hxy : x ≤ y) (hyz : y ≤ z) (h : C x = C z) :
    C y = C x :=
  le_antisymm (h ▸ hC hyz) (hC hxy)

/-- Fibres as sets: each fibre of a monotone map is `Set.OrdConnected`. -/
theorem fibre_ordConnected {α β : Type*} [Preorder α] [PartialOrder β] {C : α → β}
    (hC : Monotone C) (c : β) : (C ⁻¹' {c}).OrdConnected := by
  refine ⟨fun x hx z hz y hy => ?_⟩
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx hz ⊢
  rw [fibre_convex hC hy.1 hy.2 (hx.trans hz.symm), hx]

end V62.Projection

#print axioms V62.Projection.key_bit
#print axioms V62.Projection.proj_lt_proj
#print axioms V62.Projection.proj_strictMonoOn
#print axioms V62.Projection.proj_strictMonoOn_words
#print axioms V62.Projection.fibre_convex_on
#print axioms V62.Projection.fibre_convex
#print axioms V62.Projection.fibre_ordConnected
