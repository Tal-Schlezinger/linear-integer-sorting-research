import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
# V90, auditor `a_t1_proof`, claim T1-projection (Lemma P of the audit note)

Setting.  Selected bit positions `P = [p₀, p₁, …, p_{m-1}]`, strictly increasing
(`P.Pairwise (· < ·)`).  The compact ordered gather is `gather P x = ∑ᵢ bit(x, pᵢ) 2^i`
(`gather_eq_sum`).  A raw dyadic interval is `rawInterval h q = {x | x / 2^h = q}`.
`lowCount P h = #{i : pᵢ < h}` and `prefixCode P h q` is the ordered gather of the prefix `q`
at the selected positions `≥ h`.

Main statements (all deterministic, no probability, no running time):

* `lemma_P`, `gather_image_rawInterval`: the image of a raw dyadic interval under an ordered
  gather is the aligned dyadic interval `[G 2^a, (G+1) 2^a)`, `a = lowCount P h`,
  `G = gather P (q 2^h) / 2^a = prefixCode P h q`, and `gather P (q 2^h) = G 2^a`.
* `gather_mem_aligned`: code bits `a..m-1` are fixed, the low `a` code bits are the gather of
  the selected low bits.  `filter_lt_eq_take`: the positions below `h` are `p₀..p_{a-1}`.
* `aligned_nested_or_disjoint`, `envelopes_laminar`: aligned intervals, hence the projected
  envelopes of any two terminals, are nested or disjoint.
* Controls: `control_N1_not_interval` (a bit-reversing gather: the order hypothesis is needed),
  `control_N2` (the gather is not monotone), `equal_envelopes_example`.
* Wording fix (padded ordered gather `pgather P T x = ∑ᵢ bit(x, pᵢ) 2^{tᵢ}`, targets `T`
  strictly increasing): the image has `2^a` points (`pgather_image_ncard`), need not be an
  interval (`padded_not_interval`), lies in the aligned interval of length `2^{t_a}`
  (`pgather_image_subset_aligned_top`) and of length `2^{t_{a-1}+1}`
  (`pgather_image_subset_aligned_last`), and no aligned interval of length `≤ 2^{t_{a-1}}`
  contains it (`pgather_envelope_minimal`).

Not in this file: the count certificate (Hall condition on the laminar family), the
feasible-label rule, the sweep, and every cost statement of target T1.
-/

namespace V90.T1Projection

open Set

/-- Compact ordered gather: `gather [p₀, p₁, …] x = ∑ᵢ bit(x, pᵢ) 2^i`. -/
def gather : List ℕ → ℕ → ℕ
  | [], _ => 0
  | p :: ps, x => (x.testBit p).toNat + 2 * gather ps x

@[simp] theorem gather_nil (x : ℕ) : gather [] x = 0 := rfl

@[simp] theorem gather_cons (p : ℕ) (ps : List ℕ) (x : ℕ) :
    gather (p :: ps) x = (x.testBit p).toNat + 2 * gather ps x := rfl

/-- The recursive definition is the formula of the note. -/
theorem gather_eq_sum (P : List ℕ) (x : ℕ) :
    gather P x = ∑ i : Fin P.length, (x.testBit P[i]).toNat * 2 ^ (i : ℕ) := by
  induction P with
  | nil => simp
  | cons p ps ih =>
    rw [gather_cons, ih, Finset.mul_sum]
    simp [Fin.sum_univ_succ, pow_succ]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

/-- The same formula with `bit(x, p) = x / 2^p % 2`. -/
theorem gather_eq_sum_div (P : List ℕ) (x : ℕ) :
    gather P x = ∑ i : Fin P.length, (x / 2 ^ P[i] % 2) * 2 ^ (i : ℕ) := by
  rw [gather_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.toNat_testBit]

theorem gather_congr {P : List ℕ} {x y : ℕ}
    (h : ∀ p ∈ P, x.testBit p = y.testBit p) : gather P x = gather P y := by
  induction P with
  | nil => rfl
  | cons p ps ih =>
    simp only [gather_cons]
    rw [h p (by simp), ih fun p' hp' => h p' (by simp [hp'])]

theorem gather_lt (P : List ℕ) (x : ℕ) : gather P x < 2 ^ P.length := by
  induction P with
  | nil => simp
  | cons p ps ih =>
    simp only [gather_cons, List.length_cons, pow_succ]
    have : (x.testBit p).toNat ≤ 1 := Bool.toNat_le _
    omega

theorem gather_append (L₁ L₂ : List ℕ) (x : ℕ) :
    gather (L₁ ++ L₂) x = gather L₁ x + 2 ^ L₁.length * gather L₂ x := by
  induction L₁ with
  | nil => simp
  | cons p ps ih =>
    simp only [List.cons_append, gather_cons, ih, List.length_cons, pow_succ]
    ring

theorem gather_zero (P : List ℕ) : gather P 0 = 0 := by
  induction P with
  | nil => rfl
  | cons p ps ih => simp [ih]

/-- Positions below `h` only see `x % 2^h`. -/
theorem gather_low {P : List ℕ} {h : ℕ} (hP : ∀ p ∈ P, p < h) (x : ℕ) :
    gather P x = gather P (x % 2 ^ h) := by
  refine gather_congr fun p hp => ?_
  rw [Nat.testBit_mod_two_pow]
  simp [hP p hp]

/-- Positions at or above `h` only see `x / 2^h`, at the shifted positions. -/
theorem gather_high {P : List ℕ} {h : ℕ} (hP : ∀ p ∈ P, h ≤ p) (x : ℕ) :
    gather P x = gather (P.map (· - h)) (x / 2 ^ h) := by
  induction P with
  | nil => rfl
  | cons p ps ih =>
    have hp : h ≤ p := hP p (by simp)
    simp only [List.map_cons, gather_cons]
    rw [ih fun p' hp' => hP p' (by simp [hp']), Nat.testBit_div_two_pow]
    congr 3
    omega

/-- Scatter: code bit `i` of `y` goes to position `pᵢ` (used to realise every low code). -/
def scatter : List ℕ → ℕ → ℕ
  | [], _ => 0
  | p :: ps, y => (if y.testBit 0 then 2 ^ p else 0) ||| scatter ps (y / 2)

theorem scatter_lt {P : List ℕ} {h : ℕ} (hP : ∀ p ∈ P, p < h) (y : ℕ) :
    scatter P y < 2 ^ h := by
  induction P generalizing y with
  | nil => simp [scatter]
  | cons p ps ih =>
    simp only [scatter]
    refine Nat.or_lt_two_pow ?_ (ih (fun p' hp' => hP p' (by simp [hp'])) _)
    split
    · exact Nat.pow_lt_pow_right (by norm_num) (hP p (by simp))
    · positivity

theorem testBit_scatter_of_notMem {P : List ℕ} {j : ℕ} (hj : j ∉ P) (y : ℕ) :
    (scatter P y).testBit j = false := by
  induction P generalizing y with
  | nil => simp [scatter]
  | cons p ps ih =>
    simp only [List.mem_cons, not_or] at hj
    simp only [scatter, Nat.testBit_or, ih hj.2, Bool.or_false]
    split
    · rw [Nat.testBit_two_pow]
      simpa using fun h => hj.1 h.symm
    · simp

theorem gather_scatter {P : List ℕ} (hP : P.Nodup) (y : ℕ) :
    gather P (scatter P y) = y % 2 ^ P.length := by
  induction P generalizing y with
  | nil => simp [Nat.mod_one]
  | cons p ps ih =>
    rw [List.nodup_cons] at hP
    have h1 : (scatter (p :: ps) y).testBit p = y.testBit 0 := by
      simp only [scatter, Nat.testBit_or, testBit_scatter_of_notMem hP.1, Bool.or_false]
      split <;> simp_all
    have h2 : gather ps (scatter (p :: ps) y) = gather ps (scatter ps (y / 2)) := by
      refine gather_congr fun p' hp' => ?_
      have hne : p ≠ p' := fun h => hP.1 (h ▸ hp')
      simp only [scatter, Nat.testBit_or]
      split
      · rw [Nat.testBit_two_pow]; simp [hne]
      · simp
    rw [gather_cons, h1, h2, ih hP.2, List.length_cons, pow_succ, mul_comm (2 ^ ps.length) 2,
      Nat.mod_mul, Nat.toNat_testBit]
    simp

/-- A strictly increasing list splits at `h` into the part below and the part at or above. -/
theorem split_sorted {P : List ℕ} (hP : P.Pairwise (· < ·)) (h : ℕ) :
    P = P.filter (· < h) ++ P.filter (h ≤ ·) := by
  induction P with
  | nil => rfl
  | cons p ps ih =>
    rw [List.pairwise_cons] at hP
    by_cases hp : p < h
    · have : ¬ h ≤ p := by omega
      simp only [List.filter_cons, hp, this, decide_true, decide_false, ite_true,
        List.cons_append]
      simp only [Bool.false_eq_true, ite_false]
      congr 1
      exact ih hP.2
    · have h1 : ps.filter (· < h) = [] := by
        rw [List.filter_eq_nil_iff]
        intro p' hp'
        have := hP.1 p' hp'
        simp only [decide_eq_true_eq]; omega
      have h2 : ps.filter (h ≤ ·) = ps := by
        rw [List.filter_eq_self]
        intro p' hp'
        have := hP.1 p' hp'
        simp only [decide_eq_true_eq]; omega
      have : h ≤ p := by omega
      simp [hp, this, h1, h2]

/-! ## Lemma P: the gather of a raw dyadic interval -/

/-- The raw numeric envelope of a terminal: all `x` whose bits at positions `≥ h` spell `q`. -/
def rawInterval (h q : ℕ) : Set ℕ := {x | x / 2 ^ h = q}

/-- The aligned dyadic interval `[G 2^a, (G+1) 2^a)`: its start is a multiple of its length. -/
def aligned (a G : ℕ) : Set ℕ := Ico (G * 2 ^ a) ((G + 1) * 2 ^ a)

theorem div_two_pow_eq_iff (a G y : ℕ) :
    y / 2 ^ a = G ↔ G * 2 ^ a ≤ y ∧ y < (G + 1) * 2 ^ a := by
  have hpos : 0 < 2 ^ a := by positivity
  rw [← Nat.le_div_iff_mul_le hpos, ← Nat.div_lt_iff_lt_mul hpos]
  omega

theorem mem_aligned {a G y : ℕ} : y ∈ aligned a G ↔ y / 2 ^ a = G := by
  rw [div_two_pow_eq_iff]; rfl

/-- A raw dyadic interval is the aligned interval `[q 2^h, (q+1) 2^h)`. -/
theorem rawInterval_eq_aligned (h q : ℕ) : rawInterval h q = aligned h q := by
  ext x; rw [mem_aligned]; rfl

theorem ncard_aligned (a G : ℕ) : (aligned a G).ncard = 2 ^ a := by
  unfold aligned
  rw [← Finset.coe_Ico, Set.ncard_coe_finset, Nat.card_Ico, add_mul, one_mul]
  exact Nat.add_sub_cancel_left _ _

/-- `a = #{i : pᵢ < h}`: the number of selected positions in the variable suffix. -/
def lowCount (P : List ℕ) (h : ℕ) : ℕ := (P.filter (· < h)).length

/-- The selected bits of the prefix `q`, in order (position `p ≥ h` reads bit `p - h` of `q`). -/
def prefixCode (P : List ℕ) (h q : ℕ) : ℕ := gather ((P.filter (h ≤ ·)).map (· - h)) q

theorem mem_filter_lt {P : List ℕ} {h p : ℕ} (hp : p ∈ P.filter (· < h)) : p < h := by
  simpa using (List.mem_filter.1 hp).2

theorem mem_filter_ge {P : List ℕ} {h p : ℕ} (hp : p ∈ P.filter (h ≤ ·)) : h ≤ p := by
  simpa using (List.mem_filter.1 hp).2

theorem lowCount_le (P : List ℕ) (h : ℕ) : lowCount P h ≤ P.length :=
  List.length_filter_le _ _

/-- Because the list is increasing, the positions below `h` are exactly `p₀ … p_{a-1}`. -/
theorem filter_lt_eq_take {P : List ℕ} (hP : P.Pairwise (· < ·)) (h : ℕ) :
    P.filter (· < h) = P.take (lowCount P h) := by
  have e := split_sorted hP h
  have key : (P.filter (· < h) ++ P.filter (h ≤ ·)).take (P.filter (· < h)).length
      = P.filter (· < h) := List.take_left' rfl
  rw [← e] at key
  exact key.symm

/-- ... and the positions at or above `h` are exactly `p_a … p_{m-1}`. -/
theorem filter_ge_eq_drop {P : List ℕ} (hP : P.Pairwise (· < ·)) (h : ℕ) :
    P.filter (h ≤ ·) = P.drop (lowCount P h) := by
  have e := split_sorted hP h
  have key : (P.filter (· < h) ++ P.filter (h ≤ ·)).drop (P.filter (· < h)).length
      = P.filter (h ≤ ·) := List.drop_left' rfl
  rw [← e] at key
  exact key.symm

/-- `g(x) = g_low(x mod 2^h) + 2^a · (selected bits of the prefix x >> h)`. -/
theorem gather_decomp {P : List ℕ} (hP : P.Pairwise (· < ·)) (h x : ℕ) :
    gather P x = gather (P.filter (· < h)) (x % 2 ^ h)
      + 2 ^ lowCount P h * prefixCode P h (x / 2 ^ h) := by
  have e1 := gather_low (P := P.filter (· < h)) (h := h) (fun p hp => mem_filter_lt hp) x
  have e2 := gather_high (P := P.filter (h ≤ ·)) (h := h) (fun p hp => mem_filter_ge hp) x
  calc gather P x = gather (P.filter (· < h) ++ P.filter (h ≤ ·)) x := by
        rw [← split_sorted hP h]
    _ = gather (P.filter (· < h)) (x % 2 ^ h)
          + 2 ^ lowCount P h * prefixCode P h (x / 2 ^ h) := by
        rw [gather_append, e1, e2]; rfl

/-- `g(q 2^h)` is `G · 2^a` with `G` the selected bits of the prefix: a multiple of `2^a`. -/
theorem gather_base {P : List ℕ} (hP : P.Pairwise (· < ·)) (h q : ℕ) :
    gather P (q * 2 ^ h) = prefixCode P h q * 2 ^ lowCount P h := by
  have h0 : q * 2 ^ h % 2 ^ h = 0 := Nat.mul_mod_left _ _
  have h1 : q * 2 ^ h / 2 ^ h = q := Nat.mul_div_cancel _ (by positivity)
  rw [gather_decomp hP h, h0, h1, gather_zero, zero_add, mul_comm]

/-- On the raw interval the code bits `a..m-1` are fixed (`= G`), and the low `a` code bits are
the gather of the selected low bits. -/
theorem gather_mem_aligned {P : List ℕ} (hP : P.Pairwise (· < ·)) {h q x : ℕ}
    (hx : x ∈ rawInterval h q) :
    gather P x / 2 ^ lowCount P h = prefixCode P h q ∧
    gather P x % 2 ^ lowCount P h = gather (P.filter (· < h)) (x % 2 ^ h) := by
  have hx' : x / 2 ^ h = q := hx
  have hlt : gather (P.filter (· < h)) (x % 2 ^ h) < 2 ^ lowCount P h := gather_lt _ _
  rw [gather_decomp hP h x, hx']
  constructor
  · rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlt, zero_add]
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-- **Lemma P.** For an increasing list of selected positions, the compact ordered gather maps
the raw dyadic interval `{x : x >> h = q}` onto the aligned dyadic interval
`[G 2^a, (G+1) 2^a)`, `a = #{i : pᵢ < h}`, `G` = the selected bits of `q` in order. -/
theorem gather_image_rawInterval {P : List ℕ} (hP : P.Pairwise (· < ·)) (h q : ℕ) :
    gather P '' rawInterval h q = aligned (lowCount P h) (prefixCode P h q) := by
  ext y
  rw [mem_aligned]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (gather_mem_aligned hP hx).1
  · intro hy
    have hnd : (P.filter (· < h)).Nodup :=
      (List.Pairwise.imp (fun hab => Nat.ne_of_lt hab) hP).filter _
    obtain ⟨s, hs, hgs⟩ :
        ∃ s, s < 2 ^ h ∧ gather (P.filter (· < h)) s = y % 2 ^ lowCount P h :=
      ⟨scatter (P.filter (· < h)) y, scatter_lt (fun p hp => mem_filter_lt hp) _,
        gather_scatter hnd y⟩
    have e1 : (s + q * 2 ^ h) % 2 ^ h = s := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs]
    have e2 : (s + q * 2 ^ h) / 2 ^ h = q := by
      rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hs, zero_add]
    refine ⟨s + q * 2 ^ h, e2, ?_⟩
    rw [gather_decomp hP h, e1, e2, hgs, ← hy]
    exact Nat.mod_add_div y _

/-- Lemma P exactly in the form of the note: `G = g(q 2^h) >> a`, the image is
`[G 2^a, (G+1) 2^a)`, `g(q 2^h) = G 2^a` is a multiple of `2^a`, and `G` is the ordered gather
of the prefix `q` at the selected positions `≥ h`. -/
theorem lemma_P {P : List ℕ} (hP : P.Pairwise (· < ·)) (h q : ℕ) :
    let a := (P.filter (· < h)).length
    let G := gather P (q * 2 ^ h) / 2 ^ a
    gather P '' {x | x / 2 ^ h = q} = Ico (G * 2 ^ a) ((G + 1) * 2 ^ a)
      ∧ gather P (q * 2 ^ h) = G * 2 ^ a
      ∧ G = gather ((P.filter (h ≤ ·)).map (· - h)) q := by
  intro a G
  have hG : G = prefixCode P h q := by
    show gather P (q * 2 ^ h) / 2 ^ lowCount P h = _
    rw [gather_base hP, Nat.mul_div_cancel _ (by positivity)]
  refine ⟨?_, ?_, hG⟩
  · rw [hG]; exact gather_image_rawInterval hP h q
  · rw [hG]; exact gather_base hP h q

/-- The projected envelope has exactly `2^a` points. -/
theorem gather_image_ncard {P : List ℕ} (hP : P.Pairwise (· < ·)) (h q : ℕ) :
    (gather P '' rawInterval h q).ncard = 2 ^ lowCount P h := by
  rw [gather_image_rawInterval hP, ncard_aligned]

/-! ## Aligned intervals are disjoint or nested -/

theorem aligned_subset_or_disjoint_of_le {a b : ℕ} (hab : a ≤ b) (G H : ℕ) :
    aligned a G ⊆ aligned b H ∨ Disjoint (aligned a G) (aligned b H) := by
  have key : ∀ y, y / 2 ^ b = y / 2 ^ a / 2 ^ (b - a) := by
    intro y
    have e : a + (b - a) = b := by omega
    rw [Nat.div_div_eq_div_mul, ← pow_add, e]
  by_cases hG : G / 2 ^ (b - a) = H
  · left
    intro y hy
    rw [mem_aligned] at hy ⊢
    rw [key, hy, hG]
  · right
    rw [Set.disjoint_left]
    intro y hy hy'
    rw [mem_aligned] at hy hy'
    exact hG (by rw [← hy, ← key, hy'])

theorem aligned_nested_or_disjoint (a b G H : ℕ) :
    aligned a G ⊆ aligned b H ∨ aligned b H ⊆ aligned a G ∨
      Disjoint (aligned a G) (aligned b H) := by
  rcases le_total a b with hab | hab
  · rcases aligned_subset_or_disjoint_of_le hab G H with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  · rcases aligned_subset_or_disjoint_of_le hab H G with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h.symm)

/-- The projected envelopes of any two terminals (raw dyadic intervals) under one ordered
gather are nested or disjoint: the family of envelopes is laminar. -/
theorem envelopes_laminar {P : List ℕ} (hP : P.Pairwise (· < ·)) (h₁ q₁ h₂ q₂ : ℕ) :
    gather P '' rawInterval h₁ q₁ ⊆ gather P '' rawInterval h₂ q₂ ∨
    gather P '' rawInterval h₂ q₂ ⊆ gather P '' rawInterval h₁ q₁ ∨
    Disjoint (gather P '' rawInterval h₁ q₁) (gather P '' rawInterval h₂ q₂) := by
  rw [gather_image_rawInterval hP h₁ q₁, gather_image_rawInterval hP h₂ q₂]
  exact aligned_nested_or_disjoint _ _ _ _

/-! ## Controls and the equal-envelope example -/

theorem rawInterval_one_zero : rawInterval 1 0 = {0, 1} := by
  ext x
  show x / 2 ^ 1 = 0 ↔ x = 0 ∨ x = 1
  omega

/-- Control N1: a bit-reversing gather sends `{0, 1}` to `{0, 4}`. -/
theorem control_N1_image : gather [2, 1, 0] '' rawInterval 1 0 = {0, 4} := by
  have h0 : gather [2, 1, 0] 0 = 0 := by decide
  have h1 : gather [2, 1, 0] 1 = 4 := by decide
  rw [rawInterval_one_zero, Set.image_pair, h0, h1]

/-- Control N1: so the increasing order of the positions is needed in Lemma P. -/
theorem control_N1_not_interval :
    ¬ ∃ lo hi, gather [2, 1, 0] '' rawInterval 1 0 = Ico lo hi := by
  rintro ⟨lo, hi, h⟩
  rw [control_N1_image] at h
  have h0 : (0 : ℕ) ∈ Ico lo hi := by rw [← h]; simp
  have h4 : (4 : ℕ) ∈ Ico lo hi := by rw [← h]; simp
  have h1 : (1 : ℕ) ∈ ({0, 4} : Set ℕ) := by
    rw [h]; rw [mem_Ico] at h0 h4 ⊢; omega
  simp at h1

/-- Control N2: with an omitted bit the gather is not monotone. -/
theorem control_N2 : (1 : ℕ) < 2 ∧ gather [0] 2 < gather [0] 1 := by decide

/-- Equal envelopes are possible for terminals with disjoint raw intervals. -/
theorem equal_envelopes_example :
    Disjoint (rawInterval 1 0) (rawInterval 1 1) ∧
    gather [0] '' rawInterval 1 0 = gather [0] '' rawInterval 1 1 := by
  constructor
  · rw [Set.disjoint_left]
    intro x hx hx'
    have h1 : x / 2 ^ 1 = 0 := hx
    have h2 : x / 2 ^ 1 = 1 := hx'
    omega
  · have hP : ([0] : List ℕ).Pairwise (· < ·) := List.pairwise_singleton _ _
    have e : prefixCode [0] 1 0 = prefixCode [0] 1 1 := by decide
    rw [gather_image_rawInterval hP 1 0, gather_image_rawInterval hP 1 1, e]

/-! ## Padded ordered gather (the wording fix) -/

/-- Deposit: code bit `i` of `y` goes to target position `tᵢ` (`∑ᵢ bit(y, i) 2^{tᵢ}`). -/
def deposit : List ℕ → ℕ → ℕ
  | [], _ => 0
  | t :: ts, y => (y % 2) * 2 ^ t + deposit ts (y / 2)

/-- Padded ordered gather `∑ᵢ bit(x, pᵢ) 2^{tᵢ}` with sources `P` and targets `T`. -/
def pgather : List ℕ → List ℕ → ℕ → ℕ
  | p :: ps, t :: ts, x => (x.testBit p).toNat * 2 ^ t + pgather ps ts x
  | _, _, _ => 0

theorem deposit_zero (T : List ℕ) : deposit T 0 = 0 := by
  induction T with
  | nil => rfl
  | cons t ts ih => simp [deposit, ih]

/-- The padded gather is the compact gather followed by the deposit on the targets. -/
theorem pgather_eq_deposit (P T : List ℕ) (x : ℕ) :
    pgather P T x = deposit T (gather P x) := by
  induction P generalizing T with
  | nil => cases T <;> simp [pgather, deposit_zero]
  | cons p ps ih =>
    cases T with
    | nil => simp [pgather, deposit]
    | cons t ts =>
      have hb : (x.testBit p).toNat ≤ 1 := Bool.toNat_le _
      have e1 : ((x.testBit p).toNat + 2 * gather ps x) % 2 = (x.testBit p).toNat := by omega
      have e2 : ((x.testBit p).toNat + 2 * gather ps x) / 2 = gather ps x := by omega
      rw [pgather, gather_cons, deposit, e1, e2, ih]

theorem deposit_append (T₁ T₂ : List ℕ) (r G : ℕ) (hr : r < 2 ^ T₁.length) :
    deposit (T₁ ++ T₂) (r + 2 ^ T₁.length * G) = deposit T₁ r + deposit T₂ G := by
  induction T₁ generalizing r with
  | nil =>
    have : r = 0 := by simpa using hr
    simp [deposit, this]
  | cons t ts ih =>
    rw [List.length_cons, pow_succ] at hr
    have e : 2 ^ (t :: ts).length * G = 2 * (2 ^ ts.length * G) := by
      rw [List.length_cons, pow_succ]; ring
    have e1 : (r + 2 * (2 ^ ts.length * G)) % 2 = r % 2 := by omega
    have e2 : (r + 2 * (2 ^ ts.length * G)) / 2 = r / 2 + 2 ^ ts.length * G := by omega
    rw [e, List.cons_append, deposit, e1, e2, ih (r / 2) (by omega), deposit]
    ring

theorem deposit_split (T : List ℕ) {a : ℕ} (ha : a ≤ T.length) (r G : ℕ) (hr : r < 2 ^ a) :
    deposit T (r + 2 ^ a * G) = deposit (T.take a) r + deposit (T.drop a) G := by
  have hl : (T.take a).length = a := by rw [List.length_take]; omega
  have key := deposit_append (T.take a) (T.drop a) r G (by rw [hl]; exact hr)
  rw [List.take_append_drop, hl] at key
  exact key

theorem deposit_dvd {T : List ℕ} {τ : ℕ} (hT : ∀ t ∈ T, τ ≤ t) (y : ℕ) :
    2 ^ τ ∣ deposit T y := by
  induction T generalizing y with
  | nil => simp [deposit]
  | cons t ts ih =>
    rw [deposit]
    exact dvd_add (Dvd.dvd.mul_left (pow_dvd_pow 2 (hT t (by simp))) _)
      (ih (fun t' ht' => hT t' (by simp [ht'])) _)

theorem deposit_add_le {T : List ℕ} (hT : T.Pairwise (· < ·)) {τ : ℕ} (hτ : ∀ t ∈ T, t < τ)
    (s : ℕ) (hs : ∀ t ∈ T, s ≤ t) (hsτ : s ≤ τ) (y : ℕ) :
    deposit T y + 2 ^ s ≤ 2 ^ τ := by
  induction T generalizing y s with
  | nil =>
    show 0 + 2 ^ s ≤ 2 ^ τ
    rw [zero_add]
    exact Nat.pow_le_pow_right (by norm_num) hsτ
  | cons t ts ih =>
    rw [List.pairwise_cons] at hT
    have ht : t < τ := hτ t (by simp)
    have hst : s ≤ t := hs t (by simp)
    have h1 := ih hT.2 (fun t' ht' => hτ t' (by simp [ht'])) (t + 1)
      (fun t' ht' => hT.1 t' ht') ht (y / 2)
    have h2 : (2 : ℕ) ^ s ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) hst
    have h3 : y % 2 * 2 ^ t ≤ 1 * 2 ^ t := Nat.mul_le_mul_right _ (by omega)
    rw [pow_succ] at h1
    rw [deposit]
    omega

theorem deposit_lt {T : List ℕ} (hT : T.Pairwise (· < ·)) {τ : ℕ} (hτ : ∀ t ∈ T, t < τ)
    (y : ℕ) : deposit T y < 2 ^ τ := by
  have key := deposit_add_le hT hτ 0 (fun _ _ => Nat.zero_le _) (Nat.zero_le _) y
  rw [pow_zero] at key
  omega

/-- For increasing targets the deposit is strictly increasing on `[0, 2^m)`. -/
theorem deposit_lt_deposit {T : List ℕ} (hT : T.Pairwise (· < ·)) {y y' : ℕ} (h : y < y')
    (hy' : y' < 2 ^ T.length) : deposit T y < deposit T y' := by
  induction T generalizing y y' with
  | nil =>
    have : y' < 1 := by simpa using hy'
    omega
  | cons t ts ih =>
    rw [List.pairwise_cons] at hT
    rw [List.length_cons, pow_succ] at hy'
    rw [deposit, deposit]
    by_cases hlt : y / 2 < y' / 2
    · have h1 := ih hT.2 hlt (by omega)
      obtain ⟨k, hk⟩ := deposit_dvd (τ := t + 1) (fun t' ht' => hT.1 t' ht') (y / 2)
      obtain ⟨k', hk'⟩ := deposit_dvd (τ := t + 1) (fun t' ht' => hT.1 t' ht') (y' / 2)
      have hkk : k < k' := by
        by_contra hc
        have := Nat.mul_le_mul_left (2 ^ (t + 1)) (Nat.le_of_not_lt hc)
        omega
      have h2 : 2 ^ t * (k + 1) ≤ 2 ^ t * k' := Nat.mul_le_mul_left _ hkk
      rw [Nat.mul_succ] at h2
      have f : deposit ts (y / 2) = 2 * (2 ^ t * k) := by rw [hk, pow_succ]; ring
      have f' : deposit ts (y' / 2) = 2 * (2 ^ t * k') := by rw [hk', pow_succ]; ring
      have h3 : y % 2 * 2 ^ t ≤ 1 * 2 ^ t := Nat.mul_le_mul_right _ (by omega)
      have hpos : 0 < 2 ^ t := by positivity
      rw [f, f']
      omega
    · have e : y / 2 = y' / 2 := by omega
      have e0 : y % 2 = 0 := by omega
      have e1 : y' % 2 = 1 := by omega
      have hpos : 0 < 2 ^ t := by positivity
      rw [e, e0, e1]
      omega

theorem deposit_two_pow (T : List ℕ) (i : ℕ) (hi : i < T.length) :
    deposit T (2 ^ i) = 2 ^ T[i] := by
  induction T generalizing i with
  | nil => simp at hi
  | cons t ts ih =>
    cases i with
    | zero => simp [deposit, deposit_zero]
    | succ i =>
      have hi' : i < ts.length := by simpa using hi
      have e1 : (2 : ℕ) ^ (i + 1) % 2 = 0 := by rw [pow_succ]; omega
      have e2 : (2 : ℕ) ^ (i + 1) / 2 = 2 ^ i := by rw [pow_succ]; omega
      rw [deposit, e1, e2, ih i hi']
      simp

/-- The padded image is the deposit of the compact aligned interval. -/
theorem pgather_image_rawInterval {P : List ℕ} (hP : P.Pairwise (· < ·)) (T : List ℕ)
    (h q : ℕ) :
    pgather P T '' rawInterval h q
      = deposit T '' aligned (lowCount P h) (prefixCode P h q) := by
  rw [← gather_image_rawInterval hP, Set.image_image]
  exact Set.image_congr fun x _ => pgather_eq_deposit P T x

theorem lt_of_mem_aligned {P : List ℕ} (hP : P.Pairwise (· < ·)) {h q y : ℕ}
    (hy : y ∈ aligned (lowCount P h) (prefixCode P h q)) : y < 2 ^ P.length := by
  rw [← gather_image_rawInterval hP] at hy
  obtain ⟨x, _, rfl⟩ := hy
  exact gather_lt P x

/-- Padded gather: the image still has exactly `2^a` points. -/
theorem pgather_image_ncard {P T : List ℕ} (hP : P.Pairwise (· < ·))
    (hT : T.Pairwise (· < ·)) (hlen : P.length = T.length) (h q : ℕ) :
    (pgather P T '' rawInterval h q).ncard = 2 ^ lowCount P h := by
  rw [pgather_image_rawInterval hP, Set.InjOn.ncard_image, ncard_aligned]
  intro y hy y' hy' hyy'
  have hy1 : y < 2 ^ T.length := by rw [← hlen]; exact lt_of_mem_aligned hP hy
  have hy2 : y' < 2 ^ T.length := by rw [← hlen]; exact lt_of_mem_aligned hP hy'
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hl | hl
  · exact absurd hyy' (Nat.ne_of_lt (deposit_lt_deposit hT hl hy2))
  · exact absurd hyy'.symm (Nat.ne_of_lt (deposit_lt_deposit hT hl hy1))

/-- On the raw interval the padded gather is (deposit of the low code bits on the first `a`
targets) + (deposit of the fixed prefix code on the remaining targets). -/
theorem pgather_decomp {P T : List ℕ} (hP : P.Pairwise (· < ·)) (hlen : P.length = T.length)
    {h q x : ℕ} (hx : x ∈ rawInterval h q) :
    pgather P T x = deposit (T.take (lowCount P h)) (gather P x % 2 ^ lowCount P h)
      + deposit (T.drop (lowCount P h)) (prefixCode P h q) := by
  have ha : lowCount P h ≤ T.length := by rw [← hlen]; exact lowCount_le P h
  obtain ⟨h1, -⟩ := gather_mem_aligned hP hx
  have hsplit : gather P x
      = gather P x % 2 ^ lowCount P h + 2 ^ lowCount P h * prefixCode P h q := by
    rw [← h1]; exact (Nat.mod_add_div _ _).symm
  rw [pgather_eq_deposit]
  exact (congrArg (deposit T) hsplit).trans
    (deposit_split T ha _ _ (Nat.mod_lt _ (by positivity)))

theorem pgather_base {P T : List ℕ} (hP : P.Pairwise (· < ·)) (hlen : P.length = T.length)
    (h q : ℕ) :
    pgather P T (q * 2 ^ h) = deposit (T.drop (lowCount P h)) (prefixCode P h q) := by
  have hx : q * 2 ^ h ∈ rawInterval h q := Nat.mul_div_cancel _ (by positivity)
  rw [pgather_decomp hP hlen hx, gather_base hP, Nat.mul_mod_left, deposit_zero, zero_add]

/-- Padded gather, the aligned envelope. If the first `a` targets are below `τ` and the other
targets are at or above `τ`, the image lies in the aligned interval of length `2^τ` that starts
at the image of the base point `q 2^h` (a multiple of `2^τ`). -/
theorem pgather_image_subset_aligned {P T : List ℕ} (hP : P.Pairwise (· < ·))
    (hT : T.Pairwise (· < ·)) (hlen : P.length = T.length) {h q τ : ℕ}
    (hlo : ∀ t ∈ T.take (lowCount P h), t < τ) (hhi : ∀ t ∈ T.drop (lowCount P h), τ ≤ t) :
    pgather P T '' rawInterval h q ⊆ aligned τ (pgather P T (q * 2 ^ h) / 2 ^ τ)
      ∧ 2 ^ τ ∣ pgather P T (q * 2 ^ h) := by
  rw [pgather_base hP hlen]
  refine ⟨?_, deposit_dvd hhi _⟩
  rintro _ ⟨x, hx, rfl⟩
  have hlo' := deposit_lt (hT.sublist (List.take_sublist _ _)) hlo
    (gather P x % 2 ^ lowCount P h)
  obtain ⟨K, hK⟩ := deposit_dvd hhi (prefixCode P h q)
  rw [mem_aligned, pgather_decomp hP hlen hx, hK, Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt hlo', zero_add, Nat.mul_div_cancel_left _ (by positivity)]

theorem take_lt_getElem {T : List ℕ} (hT : T.Pairwise (· < ·)) {a : ℕ} (ha : a < T.length) :
    ∀ t ∈ T.take a, t < T[a] := by
  intro t ht
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
  have hi' : i < a := by
    have := hi
    rw [List.length_take] at this
    omega
  rw [List.getElem_take]
  exact List.pairwise_iff_getElem.1 hT i a (by omega) ha hi'

theorem getElem_le_drop {T : List ℕ} (hT : T.Pairwise (· < ·)) {a : ℕ} (ha : a < T.length) :
    ∀ t ∈ T.drop a, T[a] ≤ t := by
  intro t ht
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
  have hi' : a + i < T.length := by
    have := hi
    rw [List.length_drop] at this
    omega
  rw [List.getElem_drop]
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · exact le_refl _
  · exact le_of_lt (List.pairwise_iff_getElem.1 hT a (a + i) ha hi' (by omega))

theorem take_lt_last_succ {T : List ℕ} (hT : T.Pairwise (· < ·)) {a : ℕ} (ha0 : 0 < a)
    (ha : a ≤ T.length) : ∀ t ∈ T.take a, t < T[a - 1] + 1 := by
  intro t ht
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
  have hi' : i < a := by
    have := hi
    rw [List.length_take] at this
    omega
  rw [List.getElem_take]
  rcases Nat.lt_or_eq_of_le (show i ≤ a - 1 by omega) with hlt | heq
  · exact Nat.lt_succ_of_lt
      (List.pairwise_iff_getElem.1 hT i (a - 1) (by omega) (by omega) hlt)
  · subst heq
    exact Nat.lt_succ_self _

theorem last_succ_le_drop {T : List ℕ} (hT : T.Pairwise (· < ·)) {a : ℕ} (ha0 : 0 < a)
    (ha : a ≤ T.length) : ∀ t ∈ T.drop a, T[a - 1] + 1 ≤ t := by
  intro t ht
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
  have hi' : a + i < T.length := by
    have := hi
    rw [List.length_drop] at this
    omega
  rw [List.getElem_drop]
  exact List.pairwise_iff_getElem.1 hT (a - 1) (a + i) (by omega) hi' (by omega)

/-- Corrected sentence, first half: if a selected bit lies above the terminal top (`a < m`),
the padded image lies in the aligned interval of length `2^{t_a}`, `t_a` = the code position
of the lowest selected bit above the terminal top. -/
theorem pgather_image_subset_aligned_top {P T : List ℕ} (hP : P.Pairwise (· < ·))
    (hT : T.Pairwise (· < ·)) (hlen : P.length = T.length) (h q : ℕ)
    (ha : lowCount P h < T.length) :
    pgather P T '' rawInterval h q
        ⊆ aligned T[lowCount P h] (pgather P T (q * 2 ^ h) / 2 ^ T[lowCount P h])
      ∧ 2 ^ T[lowCount P h] ∣ pgather P T (q * 2 ^ h) :=
  pgather_image_subset_aligned hP hT hlen (take_lt_getElem hT ha) (getElem_le_drop hT ha)

/-- Corrected sentence, second half: if `a ≥ 1` the padded image lies in the aligned interval
of length `2^{t_{a-1}+1}`. -/
theorem pgather_image_subset_aligned_last {P T : List ℕ} (hP : P.Pairwise (· < ·))
    (hT : T.Pairwise (· < ·)) (hlen : P.length = T.length) (h q : ℕ)
    (ha0 : 0 < lowCount P h) (ha : lowCount P h ≤ T.length) :
    pgather P T '' rawInterval h q
        ⊆ aligned (T[lowCount P h - 1] + 1)
            (pgather P T (q * 2 ^ h) / 2 ^ (T[lowCount P h - 1] + 1))
      ∧ 2 ^ (T[lowCount P h - 1] + 1) ∣ pgather P T (q * 2 ^ h) :=
  pgather_image_subset_aligned hP hT hlen (take_lt_last_succ hT ha0 ha)
    (last_succ_le_drop hT ha0 ha)

theorem deposit_mem_image {P : List ℕ} (hP : P.Pairwise (· < ·)) (T : List ℕ) (h q : ℕ)
    {r : ℕ} (hr : r < 2 ^ lowCount P h) :
    deposit T (r + 2 ^ lowCount P h * prefixCode P h q) ∈ pgather P T '' rawInterval h q := by
  rw [pgather_image_rawInterval hP]
  refine Set.mem_image_of_mem _ ?_
  rw [mem_aligned, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hr, zero_add]

/-- ... and that one is the smallest: any aligned interval `{y : y >> τ = c}` containing the
padded image has `τ > t_{a-1}`, i.e. length at least `2^{t_{a-1}+1}`. -/
theorem pgather_envelope_minimal {P : List ℕ} (hP : P.Pairwise (· < ·)) (T : List ℕ)
    (h q : ℕ) (ha0 : 0 < lowCount P h) (ha : lowCount P h ≤ T.length) {τ c : ℕ}
    (hsub : pgather P T '' rawInterval h q ⊆ aligned τ c) :
    T[lowCount P h - 1] < τ := by
  have hl : (T.take (lowCount P h)).length = lowCount P h := by rw [List.length_take]; omega
  have hpos : (0 : ℕ) < 2 ^ lowCount P h := by positivity
  have hr1 : 2 ^ (lowCount P h - 1) < 2 ^ lowCount P h :=
    Nat.pow_lt_pow_right (by norm_num) (by omega)
  have m0 := hsub (deposit_mem_image hP T h q hpos)
  have m1 := hsub (deposit_mem_image hP T h q hr1)
  rw [mem_aligned] at m0 m1
  have d0 : deposit T (0 + 2 ^ lowCount P h * prefixCode P h q)
      = deposit (T.drop (lowCount P h)) (prefixCode P h q) := by
    rw [deposit_split T ha 0 _ hpos, deposit_zero, zero_add]
  have d1 : deposit T (2 ^ (lowCount P h - 1) + 2 ^ lowCount P h * prefixCode P h q)
      = 2 ^ T[lowCount P h - 1]
        + deposit (T.drop (lowCount P h)) (prefixCode P h q) := by
    rw [deposit_split T ha _ _ hr1,
      deposit_two_pow (T.take (lowCount P h)) (lowCount P h - 1) (by rw [hl]; omega),
      List.getElem_take]
  rw [d0] at m0
  rw [d1] at m1
  by_contra hcon
  have hle : 2 ^ τ ≤ 2 ^ T[lowCount P h - 1] :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have key : (deposit (T.drop (lowCount P h)) (prefixCode P h q) + 2 ^ τ) / 2 ^ τ
      ≤ (2 ^ T[lowCount P h - 1]
          + deposit (T.drop (lowCount P h)) (prefixCode P h q)) / 2 ^ τ :=
    Nat.div_le_div_right (by omega)
  rw [Nat.add_div_right _ (by positivity)] at key
  omega

/-- A padded image need not be an interval: sources `[0, 1]`, targets `[0, 2]`, the raw
interval `{0, 1, 2, 3}` goes to `{0, 1, 4, 5}`. -/
theorem padded_not_interval :
    ¬ ∃ lo hi, pgather [0, 1] [0, 2] '' rawInterval 2 0 = Ico lo hi := by
  rintro ⟨lo, hi, h⟩
  have m1 : (1 : ℕ) ∈ Ico lo hi := by
    rw [← h]; exact ⟨1, (by decide : (1 : ℕ) / 2 ^ 2 = 0), by decide⟩
  have m4 : (4 : ℕ) ∈ Ico lo hi := by
    rw [← h]; exact ⟨2, (by decide : (2 : ℕ) / 2 ^ 2 = 0), by decide⟩
  have m2 : (2 : ℕ) ∈ pgather [0, 1] [0, 2] '' rawInterval 2 0 := by
    rw [h]; rw [mem_Ico] at m1 m4 ⊢; omega
  obtain ⟨x, hx, hx2⟩ := m2
  have hx4 : x < 4 := by
    have : x / 2 ^ 2 = 0 := hx
    omega
  interval_cases x <;> exact absurd hx2 (by decide)

end V90.T1Projection

#print axioms V90.T1Projection.gather_eq_sum
#print axioms V90.T1Projection.lemma_P
#print axioms V90.T1Projection.gather_image_rawInterval
#print axioms V90.T1Projection.gather_mem_aligned
#print axioms V90.T1Projection.gather_image_ncard
#print axioms V90.T1Projection.filter_lt_eq_take
#print axioms V90.T1Projection.filter_ge_eq_drop
#print axioms V90.T1Projection.envelopes_laminar
#print axioms V90.T1Projection.aligned_nested_or_disjoint
#print axioms V90.T1Projection.control_N1_not_interval
#print axioms V90.T1Projection.control_N2
#print axioms V90.T1Projection.equal_envelopes_example
#print axioms V90.T1Projection.pgather_eq_deposit
#print axioms V90.T1Projection.pgather_image_ncard
#print axioms V90.T1Projection.pgather_image_subset_aligned
#print axioms V90.T1Projection.pgather_image_subset_aligned_top
#print axioms V90.T1Projection.pgather_image_subset_aligned_last
#print axioms V90.T1Projection.pgather_envelope_minimal
#print axioms V90.T1Projection.padded_not_interval
