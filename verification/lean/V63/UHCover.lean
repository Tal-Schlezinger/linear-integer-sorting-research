/-
v63 lean_cushion (b): UH Lemma Cover (pointer_chase/note.md, Section 2.1), with explicit
natural-number arithmetic, plus the "lookup" consequence used by Theorem UH.

Self-contained; core Lean 4 only. Checked with Lean 4.36.0-rc2.

Parameters (h ≥ 1 is the hole width; h = mu for scale-1 units):
  d = ceil(h/2) = (h+1)/2,  skip length S = h + d,  read length R = 3h,  period P = S + R,
  phase k (k = 0, 1, ...) is phi_k = k (d+1),  number of phases nPh = ceil(P/(d+1)).
For even h: S = 1.5 h and P = 4.5 h.
Position p is a *skip* position of phase phi iff (p - phi) mod P < S; the read mask M_phi is
the set of the other positions.  In ℕ we write (p - phi) mod P as (p + (P - phi)) % P, which
is the same residue whenever phi ≤ P (shown for every phase used: `phase_le`).
A window [lo, lo + h' - 1] is *handled* by phi iff (lo - phi) mod P + h' ≤ S.

Proved here (no `sorry`):
  nPh_le_nine        : nPh h ≤ 9 for every h
  phase_le           : every phase used is ≤ P (so the ℕ encoding of "mod" is faithful)
  cover              : (Lemma Cover) for h ≥ 1, h' ≤ h and every lo, some phase k < nPh h
                       handles [lo, lo + h' - 1]
  handled_window     : a handled window consists of skip positions only
  mask_eq            : if x and r differ only inside a window of skip positions, then
                       x AND M = r AND M for every M with no bit at a skip position
  cover_lookup       : the combination used in Theorem UH
-/

namespace Cushion.UH

def dd (h : Nat) : Nat := (h + 1) / 2
def S (h : Nat) : Nat := h + dd h
def R (h : Nat) : Nat := 3 * h
def P (h : Nat) : Nat := S h + R h
def phase (h k : Nat) : Nat := k * (dd h + 1)
def nPh (h : Nat) : Nat := (P h + dd h) / (dd h + 1)

/-- `(p - phi) mod P`, for `phi ≤ P`. -/
def off (h phi p : Nat) : Nat := (p + (P h - phi)) % P h
def skip (h phi p : Nat) : Prop := off h phi p < S h
def handled (h phi lo h' : Nat) : Prop := off h phi lo + h' ≤ S h

-- The examples quoted in the note.
example : nPh 2 = 5 := by decide
example : nPh 8 = 8 := by decide
example : nPh 12 = 8 := by decide
example : nPh 64 = 9 := by decide
example : S 64 = 96 ∧ P 64 = 288 := by decide   -- 1.5 h and 4.5 h

theorem P_pos {h : Nat} (hh : 1 ≤ h) : 0 < P h := by unfold P S R dd; omega

theorem nPh_le_nine (h : Nat) : nPh h ≤ 9 := by
  unfold nPh
  have : (P h + dd h) / (dd h + 1) < 10 := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    unfold P S R dd; omega
  omega

theorem phase_le {h k : Nat} (hk : k < nPh h) : phase h k ≤ P h := by
  unfold nPh at hk; unfold phase
  have h1 : k + 1 ≤ (P h + dd h) / (dd h + 1) := hk
  rw [Nat.le_div_iff_mul_le (by omega), Nat.succ_mul] at h1
  omega

/-- **Lemma Cover.** -/
theorem cover {h h' : Nat} (hh : 1 ≤ h) (hle : h' ≤ h) (lo : Nat) :
    ∃ k, k < nPh h ∧ handled h (phase h k) lo h' := by
  have hP := P_pos hh
  have hd : 0 < dd h + 1 := by omega
  let r := lo % P h
  have hr : r < P h := Nat.mod_lt _ hP
  refine ⟨r / (dd h + 1), ?_, ?_⟩
  · -- r / (d+1) < nPh
    unfold nPh
    have e := Nat.div_add_mod r (dd h + 1)
    have m := Nat.mod_lt r hd
    have : r / (dd h + 1) + 1 ≤ (P h + dd h) / (dd h + 1) := by
      rw [Nat.le_div_iff_mul_le hd, Nat.succ_mul, Nat.mul_comm]
      omega
    omega
  · unfold handled off phase
    have hrdef : r = lo % P h := rfl
    have e := Nat.div_add_mod' r (dd h + 1)     -- r / (d+1) * (d+1) + r % (d+1) = r
    have m := Nat.mod_lt r hd
    have elo := Nat.div_add_mod lo (P h)       -- P * (lo / P) + lo % P = lo
    obtain ⟨phi, hphi⟩ : ∃ phi, phi = r / (dd h + 1) * (dd h + 1) := ⟨_, rfl⟩
    rw [← hphi]
    rw [← hphi] at e
    have hsucc : P h * (lo / P h + 1) = P h * (lo / P h) + P h := Nat.mul_succ _ _
    have key : lo + (P h - phi) = P h * (lo / P h + 1) + (r - phi) := by omega
    rw [key, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    unfold S; omega

/-- Every position of a handled window is a skip position. -/
theorem handled_window {h phi lo h' : Nat} (hh : 1 ≤ h) (hd : handled h phi lo h') :
    ∀ p, lo ≤ p → p < lo + h' → skip h phi p := by
  intro p h1 h2
  unfold handled at hd; unfold skip off at *
  have hP := P_pos hh
  have hSP : S h ≤ P h := by unfold P; omega
  have e : p + (P h - phi) = (lo + (P h - phi)) + (p - lo) := by omega
  rw [e, ← Nat.mod_add_mod, Nat.mod_eq_of_lt (by omega)]
  omega

/-- If `x` and `r` differ only at positions where `M` has no bit, then `x AND M = r AND M`. -/
theorem mask_eq {x r M : Nat} (hM : ∀ p, x.testBit p ≠ r.testBit p → M.testBit p = false) :
    x &&& M = r &&& M := by
  apply Nat.eq_of_testBit_eq
  intro p
  rw [Nat.testBit_and, Nat.testBit_and]
  by_cases hx : x.testBit p = r.testBit p
  · rw [hx]
  · rw [hM p hx]; simp

/-- **Cover + lookup (the use of Lemma Cover in Theorem UH).**  Let `x` and `r` differ only on
a window `[lo, lo + h' - 1]` with `h' ≤ h`.  Then some phase `k < nPh h ≤ 9` has the property:
for every word `M` that has no bit at a skip position of phase `k` (in particular for the read
mask `M_phi` restricted to `[0, W)`), `x AND M = r AND M`. -/
theorem cover_lookup {h h' lo x r : Nat} (hh : 1 ≤ h) (hle : h' ≤ h)
    (hxr : ∀ p, x.testBit p ≠ r.testBit p → lo ≤ p ∧ p < lo + h') :
    ∃ k, k < nPh h ∧ ∀ M : Nat, (∀ p, M.testBit p = true → ¬ skip h (phase h k) p) →
      x &&& M = r &&& M := by
  obtain ⟨k, hk, hhd⟩ := cover hh hle lo
  refine ⟨k, hk, ?_⟩
  intro M hM
  apply mask_eq
  intro p hp
  obtain ⟨a, b⟩ := hxr p hp
  have hs := handled_window hh hhd p a b
  cases hb : M.testBit p with
  | false => rfl
  | true => exact absurd hs (hM p hb)

end Cushion.UH

#print axioms Cushion.UH.cover
#print axioms Cushion.UH.cover_lookup
#print axioms Cushion.UH.nPh_le_nine
#print axioms Cushion.UH.phase_le
