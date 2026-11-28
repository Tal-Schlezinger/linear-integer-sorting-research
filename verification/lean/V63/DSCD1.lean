/-
v63 lean_cushion (c2): DSC Lemma D1 (predecessor/note.md, Section 1.2), deterministic part.

Self-contained; core Lean 4 only. Checked with Lean 4.36.0-rc2.

Setting.  The output nodes z_0, ..., z_{m-1} of Step 3 (an antichain of trie nodes, met left to
right).  Node i has
  * a window [lo i, k i - 1] (k i = msb(M_z) + 1, lo i = lsb(M_z); a leaf has lo = k = 0),
  * a base `bz i` with zeros on the window (base_z = a sample with the window cleared),
  * its dyadic interval dy (k i) (bz i) = { x : x / 2^k = bz / 2^k }  (the trie node),
  * Cube i = [ bz i + v 2^(lo i) : v = 0 .. 2^(k i - lo i) - 1 ]  (2^span elements).
The trie facts used (hypotheses of `antichain_ordered`):
  * node property: a sample lies in dy (k i) (bz i) iff it lies in the block of node i
    (the samples of a trie node are exactly the samples with its prefix);
  * every block is nonempty (witness a i);
  * blocks are left to right: i < j, s in block i, t in block j  ==>  s < t.

Proved (no `sorry`):
  cube_sorted       : each cube is strictly increasing                       (D1(a), part 1)
  cube_in_dy        : every element of Cube i lies in dy (k i) (bz i)        (D1(a), part 2)
  antichain_ordered : i < j  ==>  every word of dy_i < every word of dy_j    (D1(a), part 3)
  d1a               : the concatenation C of the cubes is strictly increasing  (D1(a))
  d1b_index         : in a strictly increasing list, index order = value order (D1(b) core)
  d1c               : |C| ≤ (c λ + 1)|S| when every cube has ≤ c λ k_z elements or is a leaf
-/

namespace Cushion.DSC

def inDy (k r x : Nat) : Prop := x / 2 ^ k = r / 2 ^ k
def start (k r : Nat) : Nat := r / 2 ^ k * 2 ^ k

theorem inDy_iff (k r x : Nat) :
    inDy k r x ↔ start k r ≤ x ∧ x < start k r + 2 ^ k := by
  unfold inDy start
  have hp := Nat.two_pow_pos k
  constructor
  · intro h
    have e := Nat.div_add_mod x (2 ^ k)
    have m := Nat.mod_lt x hp
    rw [h] at e
    constructor
    · rw [Nat.mul_comm]; omega
    · rw [Nat.mul_comm]; omega
  · intro ⟨h1, h2⟩
    exact Nat.div_eq_of_lt_le h1 (by rw [Nat.add_mul, Nat.one_mul]; exact h2)

theorem dy_nested {k₁ k₂ r₁ r₂ x : Nat} (hk : k₁ ≤ k₂)
    (h1 : inDy k₁ r₁ x) (h2 : inDy k₂ r₂ x) : ∀ y, inDy k₁ r₁ y → inDy k₂ r₂ y := by
  intro y hy
  unfold inDy at *
  have e : ∀ z, z / 2 ^ k₂ = z / 2 ^ k₁ / 2 ^ (k₂ - k₁) := by
    intro z; rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.add_sub_cancel' hk]
  rw [e y, hy, ← h1, ← e x, h2]

def fld (lo k x : Nat) : Nat := x / 2 ^ lo % 2 ^ (k - lo)

theorem decomp {lo k : Nat} (hl : lo ≤ k) (x : Nat) :
    x = 2 ^ k * (x / 2 ^ k) + 2 ^ lo * fld lo k x + x % 2 ^ lo := by
  have e1 := (Nat.div_add_mod x (2 ^ lo)).symm
  have e2 := (Nat.div_add_mod (x / 2 ^ lo) (2 ^ (k - lo))).symm
  have e3 : x / 2 ^ lo / 2 ^ (k - lo) = x / 2 ^ k := by
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.add_sub_cancel' hl]
  have e4 : 2 ^ k = 2 ^ lo * 2 ^ (k - lo) := by
    rw [← Nat.pow_add, Nat.add_sub_cancel' hl]
  rw [e3] at e2
  unfold fld
  generalize x / 2 ^ k = Q at e2 ⊢
  generalize x / 2 ^ lo % 2 ^ (k - lo) = f at e2 ⊢
  generalize x / 2 ^ lo = q at e1 e2
  subst e2
  rw [e4, Nat.mul_add, Nat.mul_assoc] at *
  exact e1

/-- The cube of a node: `base + v 2^lo` for `v < 2^(k - lo)`, in increasing `v`. -/
def cube (base lo k : Nat) : List Nat := (List.range (2 ^ (k - lo))).map (fun v => base + v * 2 ^ lo)

theorem cube_length (base lo k : Nat) : (cube base lo k).length = 2 ^ (k - lo) := by
  simp [cube]

theorem cube_sorted (base lo k : Nat) : (cube base lo k).Pairwise (· < ·) := by
  unfold cube
  rw [List.pairwise_map]
  apply List.Pairwise.imp _ List.pairwise_lt_range
  intro a b hab
  have := Nat.mul_lt_mul_of_pos_right hab (Nat.two_pow_pos lo)
  omega

/-- Every cube element lies in the node's dyadic interval (base has zeros on the window). -/
theorem cube_in_dy {base lo k : Nat} (hl : lo ≤ k) (hz : fld lo k base = 0) :
    ∀ y ∈ cube base lo k, inDy k base y := by
  intro y hy
  unfold cube at hy
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hy
  rw [List.mem_range] at hv
  have eb := decomp hl base
  rw [hz, Nat.mul_zero, Nat.add_zero] at eb
  have hc := Nat.mod_lt base (Nat.two_pow_pos lo)
  have e4 : 2 ^ k = 2 ^ (k - lo) * 2 ^ lo := by rw [← Nat.pow_add, Nat.sub_add_cancel hl]
  have hvb : (v + 1) * 2 ^ lo ≤ 2 ^ k := by rw [e4]; exact Nat.mul_le_mul_right _ hv
  rw [Nat.succ_mul] at hvb
  have hpk := Nat.two_pow_pos k
  unfold inDy
  generalize base / 2 ^ k = A at eb
  generalize base % 2 ^ lo = c at eb hc
  have hlt : v * 2 ^ lo + c < 2 ^ k := by omega
  have hlt2 : c < 2 ^ k := by omega
  have q1 : (base + v * 2 ^ lo) / 2 ^ k = A := by
    rw [eb, show 2 ^ k * A + c + v * 2 ^ lo = 2 ^ k * A + (v * 2 ^ lo + c) by omega,
      Nat.mul_add_div hpk, Nat.div_eq_of_lt hlt, Nat.add_zero]
  have q2 : base / 2 ^ k = A := by
    rw [eb, Nat.mul_add_div hpk, Nat.div_eq_of_lt hlt2, Nat.add_zero]
  exact q1

/-- **Antichain nodes are ordered.** -/
theorem antichain_ordered (m : Nat) (kz bz a : Nat → Nat) (Smp : Nat → Prop)
    (blk : Nat → Nat → Prop)
    (hnode : ∀ i, i < m → ∀ s, Smp s → (inDy (kz i) (bz i) s ↔ blk i s))
    (hwit : ∀ i, i < m → Smp (a i) ∧ blk i (a i))
    (hblk : ∀ i j, i < j → j < m → ∀ s t, blk i s → blk j t → s < t) :
    ∀ i j, i < j → j < m → ∀ x y, inDy (kz i) (bz i) x → inDy (kz j) (bz j) y → x < y := by
  intro i j hij hjm x y hx hy
  have him : i < m := Nat.lt_trans hij hjm
  have ai := hwit i him
  have aj := hwit j hjm
  have ai_in : inDy (kz i) (bz i) (a i) := (hnode i him _ ai.1).2 ai.2
  have aj_in : inDy (kz j) (bz j) (a j) := (hnode j hjm _ aj.1).2 aj.2
  have hlt : a i < a j := hblk i j hij hjm _ _ ai.2 aj.2
  -- the two dyadic intervals are disjoint
  have disj : ∀ z, inDy (kz i) (bz i) z → inDy (kz j) (bz j) z → False := by
    intro z hzi hzj
    rcases Nat.le_total (kz i) (kz j) with hk | hk
    · have := dy_nested hk hzi hzj (a i) ai_in
      have hb := (hnode j hjm _ ai.1).1 this
      exact Nat.lt_irrefl _ (hblk i j hij hjm _ _ ai.2 hb)
    · have := dy_nested hk hzj hzi (a j) aj_in
      have hb := (hnode i him _ aj.1).1 this
      exact Nat.lt_irrefl _ (hblk i j hij hjm _ _ hb aj.2)
  rcases Nat.lt_or_ge x y with h | h
  · exact h
  · exfalso
    rw [inDy_iff] at hx hy ai_in aj_in
    -- the larger start lies in both intervals
    rcases Nat.le_total (start (kz i) (bz i)) (start (kz j) (bz j)) with hs | hs
    · apply disj (start (kz j) (bz j))
      · rw [inDy_iff]; omega
      · rw [inDy_iff]; omega
    · apply disj (start (kz i) (bz i))
      · rw [inDy_iff]; omega
      · rw [inDy_iff]; omega

/-- **D1(a).**  The concatenation of the cubes, in node order, is strictly increasing. -/
theorem d1a (m : Nat) (kz lo bz a : Nat → Nat) (Smp : Nat → Prop) (blk : Nat → Nat → Prop)
    (hlk : ∀ i, lo i ≤ kz i)
    (hz : ∀ i, fld (lo i) (kz i) (bz i) = 0)
    (hnode : ∀ i, i < m → ∀ s, Smp s → (inDy (kz i) (bz i) s ↔ blk i s))
    (hwit : ∀ i, i < m → Smp (a i) ∧ blk i (a i))
    (hblk : ∀ i j, i < j → j < m → ∀ s t, blk i s → blk j t → s < t) :
    (((List.range m).map (fun i => cube (bz i) (lo i) (kz i))).flatten).Pairwise (· < ·) := by
  rw [List.pairwise_flatten]
  constructor
  · intro l hl
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hl
    exact cube_sorted _ _ _
  · rw [List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ List.pairwise_lt_range
    intro i j hi hj hij x hx y hy
    rw [List.mem_range] at hi hj
    exact antichain_ordered m kz bz a Smp blk hnode hwit hblk i j hij hj x y
      (cube_in_dy (hlk i) (hz i) x hx) (cube_in_dy (hlk j) (hz j) y hy)

/-- **D1(b), core.**  In a strictly increasing list, the index order is the value order; so the
flag scan over `C` outputs the found keys in increasing order, and `H` is injective. -/
theorem d1b_index {C : List Nat} (hC : C.Pairwise (· < ·)) (i j : Nat)
    (hi : i < C.length) (hj : j < C.length) : C[i] < C[j] ↔ i < j := by
  rw [List.pairwise_iff_getElem] at hC
  constructor
  · intro h
    rcases Nat.lt_trichotomy i j with h1 | h1 | h1
    · exact h1
    · subst h1; exact absurd h (Nat.lt_irrefl _)
    · have := hC j i hj hi h1; omega
  · intro h; exact hC i j hi hj h

theorem d1b_inj {C : List Nat} (hC : C.Pairwise (· < ·)) (i j : Nat)
    (hi : i < C.length) (hj : j < C.length) (h : C[i] = C[j]) : i = j := by
  rcases Nat.lt_trichotomy i j with h1 | h1 | h1
  · have := (d1b_index hC i j hi hj).2 h1; omega
  · exact h1
  · have := (d1b_index hC j i hj hi).2 h1; omega

/-- **D1(c).**  Node `t` has cube size `t.1` and block size `t.2`.  A dense internal node has
`t.1 ≤ cl * t.2` (with `cl = c / p = c λ`), a leaf has `t.1 = 1 ≤ t.2`.  If the blocks are
disjoint parts of `S` (sum of block sizes `≤ |S|`), then `|C| ≤ (cl + 1) |S|`. -/
theorem d1c (cl nS : Nat) (nodes : List (Nat × Nat))
    (hdense : ∀ t ∈ nodes, t.1 ≤ cl * t.2 ∨ (t.1 = 1 ∧ 1 ≤ t.2))
    (hsum : (nodes.map Prod.snd).sum ≤ nS) :
    (nodes.map Prod.fst).sum ≤ (cl + 1) * nS := by
  have key : ∀ L : List (Nat × Nat), (∀ t ∈ L, t.1 ≤ cl * t.2 ∨ (t.1 = 1 ∧ 1 ≤ t.2)) →
      (L.map Prod.fst).sum ≤ (cl + 1) * (L.map Prod.snd).sum := by
    intro L hL
    induction L with
    | nil => simp
    | cons t L ih =>
      simp only [List.map_cons, List.sum_cons]
      have h1 := ih (fun u hu => hL u (List.mem_cons_of_mem _ hu))
      have h2 : t.1 ≤ (cl + 1) * t.2 := by
        rcases hL t (List.mem_cons_self ..) with h | ⟨h, h'⟩
        · rw [Nat.succ_mul]; omega
        · rw [Nat.succ_mul]; omega
      rw [Nat.mul_add]; omega
  have := key nodes hdense
  have := Nat.mul_le_mul_left (cl + 1) hsum
  omega

end Cushion.DSC

#print axioms Cushion.DSC.d1a
#print axioms Cushion.DSC.d1b_index
#print axioms Cushion.DSC.d1c
-- small evaluation: two nodes, windows [1,2] and [0,0]
#eval ((List.range 2).map (fun i => Cushion.DSC.cube ([8, 16].getD i 0) ([1, 0].getD i 0) ([3, 1].getD i 0))).flatten
