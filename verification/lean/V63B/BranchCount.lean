/-
  v63 / packed_levels, Section 4.1: Proposition K
  ("a set G of m distinct keys has r(G) >= log2 m, so k(G) = floor(w/r(G)) <= w/log2 m;
   in particular k(G) < log2 m whenever m > 2^sqrt(w)").

  Words are natural numbers, bits are `Nat.testBit`, `msb n = Nat.log 2 n`.
  * `R G = { msb (x xor y) : x ≠ y ∈ G }` (branching positions).
  * `varying G` = positions where two keys of `G` differ; the window of the note is
    `[lo, hi] = [min varying, max varying]`, of length `window G = hi - lo + 1`
    (`0` when `|G| ≤ 1`, i.e. when no bit varies).
  * Packing factor `k(G) = w / window G` (natural-number division; for `|G| ≤ 1`
    this is `w / 0 = 0`).

  The order-preserving projection (v48 Lemma 2) is copied from
  `Sortproofs/V62/Projection.lean`.
-/
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section

namespace V63B.BranchCount

open Finset

/-! ### Projection (copied from V62.Projection) -/

/-- Most significant bit position of a positive natural number. -/
def msb (n : ℕ) : ℕ := Nat.log 2 n

/-- The set of branching positions `R(A) = { msb (x xor y) : x, y ∈ A, x ≠ y }`. -/
def R (A : Finset ℕ) : Finset ℕ :=
  ((A ×ˢ A).filter (fun q => q.1 ≠ q.2)).image (fun q => msb (q.1 ^^^ q.2))

/-- Rank of a position `p` in `P`: the number of elements of `P` below `p`. -/
def rank (P : Finset ℕ) (p : ℕ) : ℕ := (P.filter (· < p)).card

/-- Projection of `x` onto the positions `P`. -/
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

lemma agree_above_msb_xor (x y : ℕ) {i : ℕ} (hi : msb (x ^^^ y) < i) :
    x.testBit i = y.testBit i := by
  have := testBit_above_msb (x ^^^ y) hi
  rw [Nat.testBit_xor] at this
  cases hx : x.testBit i <;> cases hy : y.testBit i <;> simp_all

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

theorem proj_lt_proj {P : Finset ℕ} {x y : ℕ} (hxy : x < y) (hd : msb (x ^^^ y) ∈ P) :
    proj P x < proj P y := by
  obtain ⟨hx0, hy1, hagree⟩ := key_bit hxy
  set d := msb (x ^^^ y)
  let g : ℕ → ℕ → ℕ := fun z p => if z.testBit p then 2 ^ rank P p else 0
  have hproj : ∀ z, proj P z = ∑ p ∈ P, g z p := fun z => by
    unfold proj; rw [sum_filter]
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

/-- **v48 Lemma 2.** If `R(A) ⊆ P`, the projection onto `P` is strictly increasing on `A`. -/
theorem proj_strictMonoOn {A P : Finset ℕ} (hR : R A ⊆ P) :
    StrictMonoOn (proj P) (A : Set ℕ) := by
  intro x hx y hy hxy
  exact proj_lt_proj hxy (hR (mem_R hx hy hxy.ne))

/-! ### Proposition K: counting via the projection -/

/-- If `R(G) ⊆ P` then `|G| ≤ 2^|P|`: the projection onto `P` is injective on `G`
and takes values below `2^|P|`. -/
theorem card_le_two_pow_of_R_subset {G P : Finset ℕ} (hR : R G ⊆ P) :
    G.card ≤ 2 ^ P.card := by
  have hinj : Set.InjOn (proj P) (G : Set ℕ) := (proj_strictMonoOn hR).injOn
  have h := Finset.card_le_card_of_injOn (proj P) (t := range (2 ^ P.card))
    (fun x _ => by simpa using proj_lt P x) hinj
  simpa using h

/-- **Proposition K (branching-position form).** `2^|R(G)| ≥ |G|`. -/
theorem card_le_two_pow_card_R (G : Finset ℕ) : G.card ≤ 2 ^ (R G).card :=
  card_le_two_pow_of_R_subset subset_rfl

/-- `|R(G)| ≥ ⌈log₂ m⌉` (the statement of the task). -/
theorem clog_card_le_card_R (G : Finset ℕ) : Nat.clog 2 G.card ≤ (R G).card :=
  Nat.clog_le_of_le_pow (card_le_two_pow_card_R G)

/-- `|R(G)| ≥ ⌊log₂ m⌋`. -/
theorem log_card_le_card_R (G : Finset ℕ) : Nat.log 2 G.card ≤ (R G).card :=
  (Nat.log_le_clog 2 G.card).trans (clog_card_le_card_R G)

/-- Real form: `log₂ m ≤ |R(G)|` for `m ≥ 1`. -/
theorem logb_card_le_card_R {G : Finset ℕ} (hG : G.Nonempty) :
    Real.logb 2 G.card ≤ (R G).card := by
  have hpos : (0 : ℝ) < G.card := by exact_mod_cast hG.card_pos
  rw [Real.logb_le_iff_le_rpow one_lt_two hpos, Real.rpow_natCast]
  exact_mod_cast card_le_two_pow_card_R G

/-! ### The note's proof: keys agree outside a set of positions -/

/-- `R(G)` is contained in any set of positions outside which all keys agree. -/
lemma R_subset_of_agree {G W : Finset ℕ}
    (h : ∀ x ∈ G, ∀ y ∈ G, ∀ i ∉ W, x.testBit i = y.testBit i) : R G ⊆ W := by
  intro d hd
  unfold R at hd
  obtain ⟨⟨x, y⟩, hq, rfl⟩ := mem_image.1 hd
  obtain ⟨hxy, hne⟩ := mem_filter.1 hq
  obtain ⟨hx, hy⟩ := mem_product.1 hxy
  by_contra hW
  have hb := testBit_msb (xor_ne_zero hne)
  rw [Nat.testBit_xor, h x hx y hy _ hW] at hb
  simp at hb

/-- **Proposition K (the note's proof).** If the keys of `G` agree at every position
outside `W`, then `|G| ≤ 2^|W|`. -/
theorem card_le_two_pow_of_agree {G W : Finset ℕ}
    (h : ∀ x ∈ G, ∀ y ∈ G, ∀ i ∉ W, x.testBit i = y.testBit i) : G.card ≤ 2 ^ W.card :=
  card_le_two_pow_of_R_subset (R_subset_of_agree h)

/-- Interval version: keys agreeing outside `[lo, hi]` number at most `2^(hi + 1 - lo)`. -/
theorem card_le_two_pow_of_agree_Icc {G : Finset ℕ} {lo hi : ℕ}
    (h : ∀ x ∈ G, ∀ y ∈ G, ∀ i, (i < lo ∨ hi < i) → x.testBit i = y.testBit i) :
    G.card ≤ 2 ^ (hi + 1 - lo) := by
  have := card_le_two_pow_of_agree (W := Icc lo hi) (G := G) (fun x hx y hy i hi' => by
    apply h x hx y hy i
    simp only [mem_Icc, not_and_or, not_le] at hi'
    exact hi')
  simpa [Nat.card_Icc] using this

/-! ### The window `[lo, hi]` of the note -/

/-- Positions where two keys of `G` differ (all such positions are `≤ max G`). -/
def varying (G : Finset ℕ) : Finset ℕ :=
  (range (G.sup id + 1)).filter (fun i => ∃ x ∈ G, ∃ y ∈ G, x.testBit i ≠ y.testBit i)

/-- The window as a set of positions: `[min varying, max varying]` (empty if nothing varies). -/
def windowSet (G : Finset ℕ) : Finset ℕ :=
  if h : (varying G).Nonempty then Icc ((varying G).min' h) ((varying G).max' h) else ∅

/-- `r(G)`: the window length `hi - lo + 1` (`0` if no bit varies). -/
def window (G : Finset ℕ) : ℕ :=
  if h : (varying G).Nonempty then (varying G).max' h + 1 - (varying G).min' h else 0

lemma card_windowSet (G : Finset ℕ) : (windowSet G).card = window G := by
  unfold windowSet window
  split_ifs <;> simp [Nat.card_Icc]

lemma agree_outside_windowSet (G : Finset ℕ) :
    ∀ x ∈ G, ∀ y ∈ G, ∀ i ∉ windowSet G, x.testBit i = y.testBit i := by
  intro x hx y hy i hi
  by_contra hne
  have hlt : i < G.sup id + 1 := by
    by_contra hge
    replace hge := not_lt.1 hge
    have hz : ∀ z ∈ G, z.testBit i = false := fun z hz => by
      apply Nat.testBit_lt_two_pow
      have hzle : z ≤ G.sup id := le_sup (f := id) hz
      calc z < 2 ^ z := Nat.lt_two_pow_self
        _ ≤ 2 ^ i := Nat.pow_le_pow_right Nat.two_pos (by omega)
    exact hne ((hz x hx).trans (hz y hy).symm)
  have hv : i ∈ varying G := mem_filter.2 ⟨mem_range.2 hlt, x, hx, y, hy, hne⟩
  have hne' : (varying G).Nonempty := ⟨i, hv⟩
  apply hi
  unfold windowSet
  simp only [hne', ↓reduceDIte, mem_Icc]
  exact ⟨min'_le _ _ hv, le_max' _ _ hv⟩

/-- **Proposition K, `r(G) ≥ log₂ m`, as `m ≤ 2^r(G)`.** -/
theorem card_le_two_pow_window (G : Finset ℕ) : G.card ≤ 2 ^ window G := by
  rw [← card_windowSet]
  exact card_le_two_pow_of_agree (agree_outside_windowSet G)

/-- `r(G) ≥ ⌈log₂ m⌉`. -/
theorem clog_card_le_window (G : Finset ℕ) : Nat.clog 2 G.card ≤ window G :=
  Nat.clog_le_of_le_pow (card_le_two_pow_window G)

/-- Real form `r(G) ≥ log₂ m`. -/
theorem logb_card_le_window {G : Finset ℕ} (hG : G.Nonempty) :
    Real.logb 2 G.card ≤ window G := by
  have hpos : (0 : ℝ) < G.card := by exact_mod_cast hG.card_pos
  rw [Real.logb_le_iff_le_rpow one_lt_two hpos, Real.rpow_natCast]
  exact_mod_cast card_le_two_pow_window G

/-- **Proposition K, packing factor (natural numbers).**
`k(G) = ⌊w / r(G)⌋ ≤ ⌊w / ⌈log₂ m⌉⌋` (with `w / 0 = 0`). -/
theorem packing_le_nat (w : ℕ) (G : Finset ℕ) : w / window G ≤ w / Nat.clog 2 G.card := by
  rcases Nat.eq_zero_or_pos (window G) with h0 | hpos
  · simp [h0]
  rcases Nat.eq_zero_or_pos (Nat.clog 2 G.card) with hc | hc
  · -- `⌈log₂ m⌉ = 0` means `m ≤ 1`, so nothing varies and the window is empty.
    have hm : G.card ≤ 1 := by
      by_contra hm
      replace hm := not_le.1 hm
      exact absurd hc (Nat.clog_pos one_lt_two hm).ne'
    have hv : ¬ (varying G).Nonempty := by
      rintro ⟨i, hi⟩
      obtain ⟨-, x, hx, y, hy, hne⟩ := mem_filter.1 hi
      exact hne (by rw [Finset.card_le_one.1 hm x hx y hy])
    simp [window, hv] at hpos
  · exact Nat.div_le_div_left (clog_card_le_window G) hc

/-- **Proposition K, packing factor (reals).** For `m ≥ 2`: `k(G) ≤ w / log₂ m`. -/
theorem packing_le_real (w : ℕ) {G : Finset ℕ} (hG : 2 ≤ G.card) :
    ((w / window G : ℕ) : ℝ) ≤ (w : ℝ) / Real.logb 2 G.card := by
  have hlog : 0 < Real.logb 2 (G.card : ℝ) := by
    apply Real.logb_pos one_lt_two
    exact_mod_cast hG
  have hle := logb_card_le_window (G := G) (card_pos.1 (by omega))
  calc ((w / window G : ℕ) : ℝ) ≤ (w : ℝ) / (window G : ℝ) := Nat.cast_div_le
    _ ≤ (w : ℝ) / Real.logb 2 G.card :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg w) hlog hle

/-- **Proposition K, last clause.** If `m > 2^√w` then `k(G) < log₂ m`. -/
theorem packing_lt_log (w : ℕ) {G : Finset ℕ}
    (hG : (2 : ℝ) ^ Real.sqrt w < G.card) :
    ((w / window G : ℕ) : ℝ) < Real.logb 2 G.card := by
  have hcardpos : (0 : ℝ) < G.card := lt_trans (Real.rpow_pos_of_pos two_pos _) hG
  have hL : Real.sqrt w < Real.logb 2 G.card :=
    (Real.lt_logb_iff_rpow_lt one_lt_two hcardpos).2 hG
  have hs0 := Real.sqrt_nonneg (w : ℝ)
  have hLpos : 0 < Real.logb 2 (G.card : ℝ) := lt_of_le_of_lt hs0 hL
  have hG2 : 2 ≤ G.card := by
    by_contra h
    replace h := not_le.1 h
    have h1 : (G.card : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 h
    have := Real.one_le_rpow (x := 2) (z := Real.sqrt w) one_le_two hs0
    linarith
  have hk := packing_le_real w hG2
  have hw : (w : ℝ) < Real.logb 2 G.card * Real.logb 2 G.card := by
    have hsq := Real.sq_sqrt (Nat.cast_nonneg w : (0 : ℝ) ≤ w)
    nlinarith
  have : (w : ℝ) / Real.logb 2 G.card < Real.logb 2 G.card := by
    rw [div_lt_iff₀ hLpos]; exact hw
  linarith

end V63B.BranchCount

#print axioms V63B.BranchCount.proj_strictMonoOn
#print axioms V63B.BranchCount.card_le_two_pow_card_R
#print axioms V63B.BranchCount.log_card_le_card_R
#print axioms V63B.BranchCount.clog_card_le_card_R
#print axioms V63B.BranchCount.logb_card_le_card_R
#print axioms V63B.BranchCount.card_le_two_pow_of_agree
#print axioms V63B.BranchCount.card_le_two_pow_of_agree_Icc
#print axioms V63B.BranchCount.card_le_two_pow_window
#print axioms V63B.BranchCount.clog_card_le_window
#print axioms V63B.BranchCount.logb_card_le_window
#print axioms V63B.BranchCount.packing_le_nat
#print axioms V63B.BranchCount.packing_le_real
#print axioms V63B.BranchCount.packing_lt_log
