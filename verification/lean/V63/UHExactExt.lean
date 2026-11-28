/-
v63 lean_cushion (c1): UH Lemma Exact (pointer_chase/note.md, Section 2.2).

Self-contained; core Lean 4 only. Checked with Lean 4.36.0-rc2.

Setting.  Classes are indexed by i < m.  Class i is (rep i, lo i, k i) with lo i ≤ k i; its
window is the positions [lo i, k i - 1] (the note's [lo, hi] with hi = k - 1), and rep i has
zeros on its window (the procedure zeroes them).  The hull of class i is
[rep i, rep i + (2^(k i) - 2^(lo i))]; since rep i is zero on the window,
rep i + (2^k - 2^lo) = rep i OR win i.  The hull check keeps classes whose hulls are strictly
increasing and disjoint:  hullTop i < rep (i+1) for consecutive classes (`hull_chain` extends
this to all pairs).
A key x *matches* class i iff ((x XOR rep i) AND NOT win i) = 0, i.e. x agrees with rep i at
every position outside the window (`agreeOut`).  Its label is (i, fld x) with
fld x = (x >> lo) AND (2^(k-lo) - 1).

Proved (no `sorry`):
  hull_bounds     : a matching key lies in the hull of its class
  hull_chain      : consecutive hull check  ==>  hullTop i < rep j for all i < j
  exact           : x < y  iff  label x <lex label y         (Lemma Exact)
  exact_inj       : equal labels  ==>  equal keys
-/

namespace Cushion.UHExact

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

theorem field_order {lo k x y : Nat} (hl : lo ≤ k)
    (hhi : x / 2 ^ k = y / 2 ^ k) (hlo : x % 2 ^ lo = y % 2 ^ lo) :
    x < y ↔ fld lo k x < fld lo k y := by
  have ex := decomp hl x
  have ey := decomp hl y
  rw [hhi, hlo] at ex
  constructor
  · intro hxy
    rcases Nat.lt_or_ge (fld lo k x) (fld lo k y) with h1 | h1
    · exact h1
    · exfalso
      have : 2 ^ lo * fld lo k y ≤ 2 ^ lo * fld lo k x := Nat.mul_le_mul_left _ h1
      omega
  · intro hf
    have : 2 ^ lo * fld lo k x < 2 ^ lo * fld lo k y :=
      (Nat.mul_lt_mul_left (Nat.two_pow_pos lo)).2 hf
    omega

/-- `x` agrees with `rep` at every position outside `[lo, k-1]`. -/
def agreeOut (lo k x rep : Nat) : Prop := ∀ b, (b < lo ∨ k ≤ b) → x.testBit b = rep.testBit b
/-- `rep` is zero on `[lo, k-1]`. -/
def zeroIn (lo k rep : Nat) : Prop := ∀ b, lo ≤ b → b < k → rep.testBit b = false

theorem div_of_agree {lo k x rep : Nat} (h : agreeOut lo k x rep) : x / 2 ^ k = rep / 2 ^ k := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
  exact h _ (Or.inr (Nat.le_add_left _ _))

theorem mod_of_agree {lo k x rep : Nat} (h : agreeOut lo k x rep) : x % 2 ^ lo = rep % 2 ^ lo := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases hi : i < lo
  · simp only [hi, decide_true, Bool.true_and]; exact h i (Or.inl hi)
  · simp [hi]

theorem fld_zero {lo k rep : Nat} (h : zeroIn lo k rep) : fld lo k rep = 0 := by
  apply Nat.eq_of_testBit_eq; intro i
  unfold fld
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.zero_testBit]
  by_cases hi : i < k - lo
  · simp only [hi, decide_true, Bool.true_and]; exact h _ (Nat.le_add_left _ _) (by omega)
  · simp [hi]

def hullTop (lo k rep : Nat) : Nat := rep + (2 ^ k - 2 ^ lo)

/-- A matching key lies in the hull of its class: `rep ≤ x ≤ rep + (2^k - 2^lo)`. -/
theorem hull_bounds {lo k x rep : Nat} (hl : lo ≤ k) (ha : agreeOut lo k x rep)
    (hz : zeroIn lo k rep) : rep ≤ x ∧ x ≤ hullTop lo k rep := by
  have ex := decomp hl x
  have er := decomp hl rep
  rw [div_of_agree ha, mod_of_agree ha] at ex
  rw [fld_zero hz, Nat.mul_zero, Nat.add_zero] at er
  have hf : fld lo k x < 2 ^ (k - lo) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have e4 : 2 ^ k = 2 ^ lo * 2 ^ (k - lo) := by rw [← Nat.pow_add, Nat.add_sub_cancel' hl]
  have hb : 2 ^ lo * fld lo k x + 2 ^ lo ≤ 2 ^ k := by
    rw [e4, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hf
  unfold hullTop
  constructor <;> omega

/-- The consecutive hull check implies the check for every pair. -/
theorem hull_chain (rep lo k : Nat → Nat)
    (hcons : ∀ i, hullTop (lo i) (k i) (rep i) < rep (i + 1)) :
    ∀ i j, i < j → hullTop (lo i) (k i) (rep i) < rep j := by
  intro i j hij
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hij with h | h
    · have h1 := ih h
      have h2 : rep j ≤ hullTop (lo j) (k j) (rep j) := by unfold hullTop; omega
      have h3 := hcons j
      omega
    · subst h; exact hcons i

/-- **Lemma Exact.**  For matched keys, the key order is the lexicographic label order. -/
theorem exact (m : Nat) (rep lo k c : Nat → Nat) (K : Nat → Prop)
    (hlk : ∀ i, lo i ≤ k i)
    (hz : ∀ i, zeroIn (lo i) (k i) (rep i))
    (hull : ∀ i j, i < j → j < m → hullTop (lo i) (k i) (rep i) < rep j)
    (hc : ∀ x, K x → c x < m)
    (hmatch : ∀ x, K x → agreeOut (lo (c x)) (k (c x)) x (rep (c x)))
    (x y : Nat) (hx : K x) (hy : K y) :
    x < y ↔ (c x < c y ∨ (c x = c y ∧ fld (lo (c x)) (k (c x)) x < fld (lo (c y)) (k (c y)) y)) := by
  have bx := hull_bounds (hlk _) (hmatch x hx) (hz _)
  have by' := hull_bounds (hlk _) (hmatch y hy) (hz _)
  rcases Nat.lt_trichotomy (c x) (c y) with h | h | h
  · have := hull _ _ h (hc y hy)
    constructor
    · intro _; exact Or.inl h
    · intro _; omega
  · have e1 := div_of_agree (hmatch x hx); have e2 := div_of_agree (hmatch y hy)
    have f1 := mod_of_agree (hmatch x hx); have f2 := mod_of_agree (hmatch y hy)
    rw [h] at e1 f1 ⊢
    have hfo := field_order (hlk (c y)) (e1.trans e2.symm) (f1.trans f2.symm)
    constructor
    · intro hxy; exact Or.inr ⟨rfl, hfo.1 hxy⟩
    · intro hh
      rcases hh with hh | ⟨_, hh⟩
      · exact absurd hh (Nat.lt_irrefl _)
      · exact hfo.2 hh
  · have := hull _ _ h (hc x hx)
    constructor
    · intro _; omega
    · intro hh
      rcases hh with hh | ⟨hh, _⟩ <;> omega

/-- Labels determine keys. -/
theorem exact_inj (rep lo k c : Nat → Nat) (K : Nat → Prop)
    (hlk : ∀ i, lo i ≤ k i)
    (hmatch : ∀ x, K x → agreeOut (lo (c x)) (k (c x)) x (rep (c x)))
    (x y : Nat) (hx : K x) (hy : K y) (hcc : c x = c y)
    (hf : fld (lo (c x)) (k (c x)) x = fld (lo (c y)) (k (c y)) y) : x = y := by
  have e1 := div_of_agree (hmatch x hx); have e2 := div_of_agree (hmatch y hy)
  have f1 := mod_of_agree (hmatch x hx); have f2 := mod_of_agree (hmatch y hy)
  rw [hcc] at e1 f1 hf
  have ex := decomp (hlk (c y)) x
  have ey := decomp (hlk (c y)) y
  rw [e1.trans e2.symm, f1.trans f2.symm, hf] at ex
  omega

end Cushion.UHExact


namespace Cushion.UHExact

/-- Verifier addition: bounded version of hull_chain (only i+1 < m used). -/
theorem hull_chain_fin (m : Nat) (rep lo k : Nat → Nat)
    (hcons : ∀ i, i + 1 < m → hullTop (lo i) (k i) (rep i) < rep (i + 1)) :
    ∀ i j, i < j → j < m → hullTop (lo i) (k i) (rep i) < rep j := by
  intro i j hij hjm
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hij with h | h
    · have h1 := ih h (by omega)
      have h2 : rep j ≤ hullTop (lo j) (k j) (rep j) := by unfold hullTop; omega
      have h3 := hcons j hjm
      omega
    · subst h; exact hcons i hjm

/-- Verifier addition: Lemma Exact from the consecutive (one-scan) hull check of m classes. -/
theorem exact_cons (m : Nat) (rep lo k c : Nat → Nat) (K : Nat → Prop)
    (hlk : ∀ i, lo i ≤ k i)
    (hz : ∀ i, zeroIn (lo i) (k i) (rep i))
    (hcons : ∀ i, i + 1 < m → hullTop (lo i) (k i) (rep i) < rep (i + 1))
    (hc : ∀ x, K x → c x < m)
    (hmatch : ∀ x, K x → agreeOut (lo (c x)) (k (c x)) x (rep (c x)))
    (x y : Nat) (hx : K x) (hy : K y) :
    x < y ↔ (c x < c y ∨ (c x = c y ∧ fld (lo (c x)) (k (c x)) x < fld (lo (c y)) (k (c y)) y)) :=
  exact m rep lo k c K hlk hz (hull_chain_fin m rep lo k hcons) hc hmatch x y hx hy

/-- Verifier addition: hullTop is rep OR win when rep is zero on the window. -/
theorem hullTop_eq_or {lo k rep : Nat} (hl : lo ≤ k) (hz : zeroIn lo k rep) :
    hullTop lo k rep = rep ||| (2 ^ k - 2 ^ lo) := by
  have er := decomp hl rep
  rw [fld_zero hz, Nat.mul_zero, Nat.add_zero] at er
  have e4 : 2 ^ k = 2 ^ lo * 2 ^ (k - lo) := by rw [← Nat.pow_add, Nat.add_sub_cancel' hl]
  have hpos : 1 ≤ 2 ^ (k - lo) := Nat.two_pow_pos _
  have hw : 2 ^ k - 2 ^ lo = 2 ^ lo * (2 ^ (k - lo) - 1) := by
    rw [Nat.mul_sub, Nat.mul_one, ← e4]
  have hR : rep % 2 ^ lo < 2 ^ lo := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hlok : 2 ^ lo ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hl
  have hR2 : rep % 2 ^ lo < 2 ^ k := by omega
  -- low part: R + 2^lo * F < 2^k
  have hlow : 2 ^ lo * (2 ^ (k - lo) - 1) + rep % 2 ^ lo < 2 ^ k := by
    rw [← hw]; omega
  have a1 : rep = 2 ^ k * (rep / 2 ^ k) ||| rep % 2 ^ lo := by
    rw [← Nat.two_pow_add_eq_or_of_lt hR2]; exact er
  have a2 : 2 ^ lo * (2 ^ (k - lo) - 1) + rep % 2 ^ lo
      = 2 ^ lo * (2 ^ (k - lo) - 1) ||| rep % 2 ^ lo :=
    Nat.two_pow_add_eq_or_of_lt hR _
  have a3 : 2 ^ k * (rep / 2 ^ k) + (2 ^ lo * (2 ^ (k - lo) - 1) + rep % 2 ^ lo)
      = 2 ^ k * (rep / 2 ^ k) ||| (2 ^ lo * (2 ^ (k - lo) - 1) + rep % 2 ^ lo) :=
    Nat.two_pow_add_eq_or_of_lt hlow _
  unfold hullTop
  rw [hw]
  have s : rep + 2 ^ lo * (2 ^ (k - lo) - 1)
      = 2 ^ k * (rep / 2 ^ k) + (2 ^ lo * (2 ^ (k - lo) - 1) + rep % 2 ^ lo) := by omega
  rw [s, a3, a2]
  conv => rhs; rw [a1]
  rw [Nat.or_assoc, Nat.or_comm (rep % 2 ^ lo)]

end Cushion.UHExact

#print axioms Cushion.UHExact.exact
#print axioms Cushion.UHExact.exact_inj
#print axioms Cushion.UHExact.hull_chain
#print axioms Cushion.UHExact.hull_chain_fin
#print axioms Cushion.UHExact.exact_cons
#print axioms Cushion.UHExact.hullTop_eq_or
