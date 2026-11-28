import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Finset.Card
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Lemma RES (explorer `universal`, v64), corrected form

Keys are natural numbers, `A : Finset ℕ` a set of keys.

* `delta x y = Nat.log 2 (x ^^^ y)` is the most significant differing position.
* `q A x = inf_{y ∈ A, y ≠ x} delta x y` (defined via `sInf`; meaningful when `x` has another
  key in `A`, which holds for every `x ∈ A` when `|A| ≥ 2`).
* `InWindow z j b`: all set bits of `z` lie in the window `[j, j+b)`, i.e. `2^j ∣ z` and
  `z < 2^(j+b)`.
* `x` is `b`-isolated in `A` if for no `y ∈ A, y ≠ x` the word `x ^^^ y` lies in any `b`-window.

Main results (all deterministic):
* `not_isolated_of_q_lt` : (i) `q x < b` (i.e. `q x ≤ b-1`) ⇒ `x` not `b`-isolated.
* `window_start_ge` / `mod_eq_of_window` : (ii) if `x ^^^ y` lies in `[j, j+b)` with `y ≠ x`,
  then `q x + 1 - b ≤ j` and `x ≡ y (mod 2^(q x + 1 - b))` (`ℕ`-truncated subtraction;
  for `q x < b` the statement is trivial).
* `uniqueLow_subset_iso_subset_qge` : `{x : b ≤ q x ∧ low (q x - b + 1) bits unique}
  ⊆ ISO_b(A) ⊆ {x : b ≤ q x}` (for `|A| ≥ 2`).
* `strict_left`, `strict_right` : both inclusions can be strict
  (`A = {0,17,136}, b = 2` and `A = {0,12}, b = 2`).
* `iso_not_certified`, `iso_alone_in_group` : the abstract tools corollary. Any certifier
  whose deterministic core is "a certified non-sample key agrees with another key outside a
  window of width `w ≤ b`" (UH, UH2, MD, DSC in v63), and any grouping in which keys sharing
  a group agree outside a window of width `≤ b` (MASKHASH non-fallback groups), never certify
  / group a `b`-isolated non-sample key: `ISO_b(A) \ S ⊆ residual`.
* `residual_not_subset_iso` : the converse inclusion does NOT follow from that core (even the
  certifier that certifies nothing satisfies it, while `{0,1}` has no isolated key).
  So the original claim "the residual consists exactly of tail-isolated keys" is false;
  only "tail-isolated keys are always residual" holds.

The tool part is formalized relative to the v63 TI-tools core as a hypothesis (the concrete
algorithms UH/UH2/MD/DSC/MASKHASH are not modeled).
-/

namespace V64.UniversalRES

open Nat

/-- Most significant differing position of `x` and `y`. -/
noncomputable def delta (x y : ℕ) : ℕ := Nat.log 2 (x ^^^ y)

/-- Last branching position of `x` in `A`: the minimum of `delta x y` over the other keys. -/
noncomputable def q (A : Finset ℕ) (x : ℕ) : ℕ :=
  sInf {d | ∃ y ∈ A, y ≠ x ∧ delta x y = d}

/-- `z` has all its set bits inside the window `[j, j+b)`. -/
def InWindow (z j b : ℕ) : Prop := 2 ^ j ∣ z ∧ z < 2 ^ (j + b)

/-- `x` is `b`-isolated in `A`. -/
def Isolated (b : ℕ) (A : Finset ℕ) (x : ℕ) : Prop :=
  ∀ y ∈ A, y ≠ x → ∀ j, ¬ InWindow (x ^^^ y) j b

/-! ### Basic facts -/

theorem xor_eq_zero_iff {a b : ℕ} : a ^^^ b = 0 ↔ a = b := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    have := congrArg (fun z => z.testBit i) h
    simp only [testBit_xor, zero_testBit] at this
    cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all
  · rintro rfl; exact Nat.xor_self a

theorem mod_eq_of_dvd_xor {x y k : ℕ} (h : 2 ^ k ∣ x ^^^ y) : x % 2 ^ k = y % 2 ^ k := by
  have h0 : (x ^^^ y) % 2 ^ k = 0 := Nat.mod_eq_zero_of_dvd h
  rw [Nat.xor_mod_two_pow] at h0
  exact xor_eq_zero_iff.mp h0

theorem q_le {A : Finset ℕ} {x y : ℕ} (hy : y ∈ A) (hyx : y ≠ x) : q A x ≤ delta x y :=
  Nat.sInf_le ⟨y, hy, hyx, rfl⟩

theorem q_attained {A : Finset ℕ} {x : ℕ} (h : ∃ y ∈ A, y ≠ x) :
    ∃ y ∈ A, y ≠ x ∧ delta x y = q A x := by
  obtain ⟨y, hy, hyx⟩ := h
  exact Nat.sInf_mem (s := {d | ∃ y ∈ A, y ≠ x ∧ delta x y = d}) ⟨_, y, hy, hyx, rfl⟩

theorem exists_other {A : Finset ℕ} (hA : 2 ≤ A.card) {x : ℕ} (_hx : x ∈ A) :
    ∃ y ∈ A, y ≠ x := by
  by_contra h
  push Not at h
  have : A ⊆ {x} := fun y hy => Finset.mem_singleton.mpr (h y hy)
  have := Finset.card_le_card this
  simp at this
  omega

/-- Upper bound: `x ^^^ y < 2^(delta x y + 1)`. -/
theorem xor_lt (x y : ℕ) : x ^^^ y < 2 ^ (delta x y + 1) :=
  Nat.lt_pow_succ_log_self (by norm_num) _

/-- Lower bound: `2^(delta x y) ≤ x ^^^ y` for `x ≠ y`. -/
theorem pow_delta_le {x y : ℕ} (h : x ≠ y) : 2 ^ delta x y ≤ x ^^^ y :=
  Nat.pow_log_le_self 2 (fun h0 => h (xor_eq_zero_iff.mp h0))

theorem InWindow.mono {z j w b : ℕ} (h : InWindow z j w) (hwb : w ≤ b) : InWindow z j b :=
  ⟨h.1, lt_of_lt_of_le h.2 (Nat.pow_le_pow_right (by norm_num) (by omega))⟩

/-! ### Lemma RES -/

/-- (i) If `q x ≤ b - 1` (i.e. `q x < b`) and `x` has another key, `x` is not `b`-isolated. -/
theorem not_isolated_of_q_lt {A : Finset ℕ} {x b : ℕ} (hoth : ∃ y ∈ A, y ≠ x)
    (hq : q A x < b) : ¬ Isolated b A x := by
  intro hiso
  obtain ⟨y, hy, hyx, hd⟩ := q_attained hoth
  apply hiso y hy hyx 0
  refine ⟨by simp, ?_⟩
  calc x ^^^ y < 2 ^ (delta x y + 1) := xor_lt x y
    _ ≤ 2 ^ (0 + b) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- (ii) If `x ^^^ y` lies in the `b`-window `[j, j+b)`, `y ∈ A`, `y ≠ x`,
then `j ≥ q x - b + 1` (stated as `q x + 1 ≤ j + b`). -/
theorem window_start_ge {A : Finset ℕ} {x y j b : ℕ} (hy : y ∈ A) (hyx : y ≠ x)
    (hw : InWindow (x ^^^ y) j b) : q A x + 1 ≤ j + b := by
  have h1 := pow_delta_le (Ne.symm hyx)
  have h2 : delta x y < j + b :=
    (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp (lt_of_le_of_lt h1 hw.2)
  have := q_le hy hyx
  omega

/-- (ii), second half: then `x ≡ y (mod 2^(q x - b + 1))`. -/
theorem mod_eq_of_window {A : Finset ℕ} {x y j b : ℕ} (hy : y ∈ A) (hyx : y ≠ x)
    (hw : InWindow (x ^^^ y) j b) : x % 2 ^ (q A x + 1 - b) = y % 2 ^ (q A x + 1 - b) := by
  have hj : q A x + 1 - b ≤ j := by have := window_start_ge hy hyx hw; omega
  exact mod_eq_of_dvd_xor ((Nat.pow_dvd_pow 2 hj).trans hw.1)

/-- Consequence: `b`-isolated (and having another key) implies `q x ≥ b`. -/
theorem q_ge_of_isolated {A : Finset ℕ} {x b : ℕ} (hoth : ∃ y ∈ A, y ≠ x)
    (hiso : Isolated b A x) : b ≤ q A x := by
  by_contra h
  exact not_isolated_of_q_lt hoth (by omega) hiso

/-- Consequence: unique low part (`q x - b + 1` bits) implies `b`-isolated. -/
theorem isolated_of_unique_low {A : Finset ℕ} {x b : ℕ}
    (huniq : ∀ y ∈ A, y ≠ x → x % 2 ^ (q A x + 1 - b) ≠ y % 2 ^ (q A x + 1 - b)) :
    Isolated b A x := by
  intro y hy hyx j hw
  exact huniq y hy hyx (mod_eq_of_window hy hyx hw)

/-- The set of keys with a unique deep suffix (and `q x ≥ b`, i.e. `q x - b + 1 > 0`). -/
def UniqueLow (b : ℕ) (A : Finset ℕ) : Set ℕ :=
  {x | x ∈ A ∧ b ≤ q A x ∧
    ∀ y ∈ A, y ≠ x → x % 2 ^ (q A x + 1 - b) ≠ y % 2 ^ (q A x + 1 - b)}

/-- `ISO_b(A)`. -/
def ISO (b : ℕ) (A : Finset ℕ) : Set ℕ := {x | x ∈ A ∧ Isolated b A x}

/-- `{x ∈ A : q x ≥ b}`. -/
def QGe (b : ℕ) (A : Finset ℕ) : Set ℕ := {x | x ∈ A ∧ b ≤ q A x}

/-- Corrected Lemma RES, set form (for `|A| ≥ 2`). -/
theorem uniqueLow_subset_iso_subset_qge (b : ℕ) (A : Finset ℕ) (hA : 2 ≤ A.card) :
    UniqueLow b A ⊆ ISO b A ∧ ISO b A ⊆ QGe b A := by
  constructor
  · rintro x ⟨hx, -, hu⟩
    exact ⟨hx, isolated_of_unique_low hu⟩
  · rintro x ⟨hx, hiso⟩
    exact ⟨hx, q_ge_of_isolated (exists_other hA hx) hiso⟩

/-! ### Both inclusions can be strict -/

theorem delta_zero_17 : delta 0 17 = 4 := by
  unfold delta
  exact Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)

theorem delta_zero_12 : delta 0 12 = 3 := by
  unfold delta
  exact Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)

theorem not_inWindow_odd {z j : ℕ} (hz : z % 2 = 1) (hb : 2 ^ 2 ≤ z) : ¬ InWindow z j 2 := by
  rintro ⟨hd, hl⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp at hl; omega
  · have : 2 ^ 1 ∣ z := (Nat.pow_dvd_pow 2 hj : 2 ^ 1 ∣ 2 ^ j).trans hd
    omega

/-- Left inclusion strict: in `A = {0,17,136}`, `b = 2`, key `0` is `2`-isolated but its deep
suffix (low `q - 1` bits) is shared with `136`. -/
theorem strict_left :
    (0 : ℕ) ∈ ISO 2 {0, 17, 136} ∧ (0 : ℕ) ∉ UniqueLow 2 {0, 17, 136} := by
  constructor
  · refine ⟨by simp, ?_⟩
    intro y hy hy0 j hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact hy0 rfl
    · exact not_inWindow_odd (by norm_num) (by norm_num) hw
    · obtain ⟨hd, hl⟩ := hw
      simp only [Nat.zero_xor] at hd hl
      by_cases hj : j ≤ 3
      · have : 2 ^ (j + 2) ≤ 2 ^ 5 := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      · have : 2 ^ 4 ∣ 136 := (Nat.pow_dvd_pow 2 (by omega)).trans hd
        norm_num at this
  · rintro ⟨-, -, hu⟩
    have hq : q {0, 17, 136} 0 ≤ 4 := by
      rw [← delta_zero_17]; exact q_le (by simp) (by norm_num)
    apply hu 136 (by simp) (by norm_num)
    have hk : q {0, 17, 136} 0 + 1 - 2 ≤ 3 := by omega
    have : 2 ^ (q {0, 17, 136} 0 + 1 - 2) ∣ 136 :=
      (Nat.pow_dvd_pow 2 hk).trans (by norm_num)
    rw [Nat.zero_mod, eq_comm]
    exact Nat.mod_eq_zero_of_dvd this

/-- Right inclusion strict: in `A = {0,12}`, `b = 2`, `q 0 = 3 ≥ 2` but `0 ^^^ 12 = 12` lies in
the window `[2,4)`. -/
theorem strict_right :
    (0 : ℕ) ∈ QGe 2 {0, 12} ∧ (0 : ℕ) ∉ ISO 2 {0, 12} := by
  constructor
  · refine ⟨by simp, ?_⟩
    obtain ⟨y, hy, hy0, hd⟩ := q_attained (A := {0, 12}) (x := 0) ⟨12, by simp, by norm_num⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact absurd rfl hy0
    · rw [← hd, delta_zero_12]; norm_num
  · rintro ⟨-, hiso⟩
    exact hiso 12 (by simp) (by norm_num) 2 ⟨by norm_num, by norm_num⟩

/-! ### The tools corollary (relative to the v63 TI-tools deterministic core) -/

/-- Deterministic core of a window certifier (UH/UH2 hole `≤ b`, MD cell `≤ b`,
DSC dense window `≤ b`): every certified non-sample key agrees with another key outside a
window of width at most `b`. -/
def CertCore (b : ℕ) (A S : Finset ℕ) (cert : ℕ → Prop) : Prop :=
  ∀ x ∈ A, x ∉ S → cert x → ∃ y ∈ A, y ≠ x ∧ ∃ j w, w ≤ b ∧ InWindow (x ^^^ y) j w

/-- Deterministic core of MASKHASH: two distinct keys in a common (non-fallback) group
agree outside a window of width at most `b`. -/
def GroupCore {α : Type*} (b : ℕ) (A : Finset ℕ) (g : ℕ → α) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, y ≠ x → g y = g x → ∃ j w, w ≤ b ∧ InWindow (x ^^^ y) j w

/-- A `b`-isolated non-sample key is never certified by a tool satisfying the core. -/
theorem iso_not_certified {b : ℕ} {A S : Finset ℕ} {cert : ℕ → Prop}
    (hcore : CertCore b A S cert) {x : ℕ} (hx : x ∈ ISO b A) (hxS : x ∉ S) : ¬ cert x := by
  intro hc
  obtain ⟨y, hy, hyx, j, w, hwb, hw⟩ := hcore x hx.1 hxS hc
  exact hx.2 y hy hyx j (hw.mono hwb)

/-- A `b`-isolated key is alone in its MASKHASH group. -/
theorem iso_alone_in_group {α : Type*} {b : ℕ} {A : Finset ℕ} {g : ℕ → α}
    (hcore : GroupCore b A g) {x : ℕ} (hx : x ∈ ISO b A) :
    ∀ y ∈ A, y ≠ x → g y ≠ g x := by
  intro y hy hyx hg
  obtain ⟨j, w, hwb, hw⟩ := hcore x hx.1 y hy hyx hg
  exact hx.2 y hy hyx j (hw.mono hwb)

/-- The residual of a family of certifiers plus a grouping: non-sample keys that no
certifier certifies and that are alone in their group. -/
def Residual {ι α : Type*} (A S : Finset ℕ) (cert : ι → ℕ → Prop) (g : ℕ → α) : Set ℕ :=
  {x | x ∈ A ∧ x ∉ S ∧ (∀ i, ¬ cert i x) ∧ ∀ y ∈ A, y ≠ x → g y ≠ g x}

/-- Corrected tools statement: `ISO_b(A) \ S ⊆ residual`, for any finite family of
certifiers satisfying the core (e.g. UH, UH2, MD, DSC with `b` at least their widths) and a
grouping satisfying the MASKHASH core. -/
theorem iso_diff_sample_subset_residual {ι α : Type*} {b : ℕ} {A S : Finset ℕ}
    {cert : ι → ℕ → Prop} {g : ℕ → α} (hcert : ∀ i, CertCore b A S (cert i))
    (hgroup : GroupCore b A g) :
    ISO b A \ (S : Set ℕ) ⊆ Residual A S cert g := by
  rintro x ⟨hx, hxS⟩
  exact ⟨hx.1, hxS, fun i => iso_not_certified (hcert i) hx hxS, iso_alone_in_group hgroup hx⟩

/-- The converse inclusion does not follow from the core: with `A = {0,1}`, empty sample, the
certifier that certifies nothing and the injective grouping `id` satisfy the cores for every
`b ≥ 1`, the residual is all of `A`, but no key is `b`-isolated. -/
theorem residual_not_subset_iso (b : ℕ) (hb : 1 ≤ b) :
    CertCore b {0, 1} ∅ (fun _ => False) ∧ GroupCore b {0, 1} (id : ℕ → ℕ) ∧
    (0 : ℕ) ∈ Residual (ι := Unit) {0, 1} ∅ (fun _ _ => False) (id : ℕ → ℕ) ∧
    (0 : ℕ) ∉ ISO b {0, 1} := by
  refine ⟨fun _ _ _ h => h.elim, fun x _ y _ hyx hg => absurd hg hyx, ⟨by simp, by simp,
    fun _ h => h, fun y _ hy0 hg => hy0 hg⟩, ?_⟩
  rintro ⟨-, hiso⟩
  apply hiso 1 (by simp) (by norm_num) 0
  refine ⟨by simp, ?_⟩
  simp only [Nat.zero_xor, Nat.zero_add]
  have : 2 ^ 1 ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hb
  omega

end V64.UniversalRES

#print axioms V64.UniversalRES.not_isolated_of_q_lt
#print axioms V64.UniversalRES.window_start_ge
#print axioms V64.UniversalRES.mod_eq_of_window
#print axioms V64.UniversalRES.q_ge_of_isolated
#print axioms V64.UniversalRES.isolated_of_unique_low
#print axioms V64.UniversalRES.uniqueLow_subset_iso_subset_qge
#print axioms V64.UniversalRES.strict_left
#print axioms V64.UniversalRES.strict_right
#print axioms V64.UniversalRES.iso_not_certified
#print axioms V64.UniversalRES.iso_alone_in_group
#print axioms V64.UniversalRES.iso_diff_sample_subset_residual
#print axioms V64.UniversalRES.residual_not_subset_iso
