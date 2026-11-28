/-
v62 parameter note, Proposition 1 (F3): padding invariance.

Model.
* Words are natural numbers; a `w`-bit word is one below `2 ^ w`; bits via `Nat.testBit`.
* `msb n = Nat.log 2 n` (meaningful for `n > 0`).
* `φ : ℕ → ℕ` is a position map that is strictly increasing on `{0, …, w-1}`
  (hypothesis `StrictOnRange w φ`) and sends `{0, …, w-1}` into `{0, …, w'-1}`
  (hypothesis `∀ p < w, φ p < w'`).  Values of `φ` outside `[0, w)` are irrelevant.
* `spread φ w x = ∑_{p < w, bit p of x = 1} 2 ^ φ p`: bit `φ p` of the result is bit `p` of `x`,
  every other bit is `0`.
* `R A = { msb (x xor y) : x, y ∈ A, x ≠ y }` (branching positions of the Patricia trie;
  this equals the set of the adjacent `d_i = msb (x_i xor x_{i+1})` used in the note),
  `r A = |R A|`.
* Distinguishing prefix of a key `x ∈ A` (`w`-bit words): a prefix of length `ℓ` (the top `ℓ`
  bits, positions `[w-ℓ, w)`) separates `x` from `y` iff `x`, `y` differ at some position in
  `[w-ℓ, w)`, iff `ℓ ≥ w - msb (x xor y)` (lemma `prefix_separates_iff`).  Hence the length of
  the shortest prefix of `x` separating it from every other key is
      `dpLen w A x = max_{y ∈ A, y ≠ x} (w - msb (x xor y))`
  (1 + the maximal msb-agreement length; `0` if `A = {x}`), the distinguishing prefix occupies
  positions `[w - dpLen w A x, w)`, and
      `rho w A x = |R A ∩ [w - dpLen w A x, w)|`.
  (For `|A| ≥ 2` one has `w - dpLen = δ_x = min_y msb (x xor y)`, the note's leaf-parent
  position.)
-/
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.BitIndices
import Mathlib.Combinatorics.Colex
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace V62.Padding

open Finset

/-- Most significant bit position of a positive natural number. -/
def msb (n : ℕ) : ℕ := Nat.log 2 n

/-- `φ` is strictly increasing on the positions `{0, …, w-1}`. -/
def StrictOnRange (w : ℕ) (φ : ℕ → ℕ) : Prop := ∀ p q, p < q → q < w → φ p < φ q

/-- The padded word: bit `φ p` of `spread φ w x` is bit `p` of `x` (`p < w`), all others `0`. -/
def spread (φ : ℕ → ℕ) (w x : ℕ) : ℕ :=
  ∑ q ∈ ((range w).filter (fun p => x.testBit p)).image φ, 2 ^ q

/-- Branching positions `R(A) = { msb (x xor y) : x, y ∈ A, x ≠ y }`. -/
def R (A : Finset ℕ) : Finset ℕ :=
  ((A ×ˢ A).filter (fun q => q.1 ≠ q.2)).image (fun q => msb (q.1 ^^^ q.2))

/-- `r(A) = |R(A)|`. -/
def r (A : Finset ℕ) : ℕ := (R A).card

/-- Length of the distinguishing prefix of `x` in `A` (`w`-bit words): the largest, over the
other keys `y`, of `w - msb (x xor y)` = 1 + (length of the common prefix of `x` and `y`). -/
def dpLen (w : ℕ) (A : Finset ℕ) (x : ℕ) : ℕ := (A.erase x).sup (fun y => w - msb (x ^^^ y))

/-- `ρ_x`: number of positions of `R(A)` inside the distinguishing prefix `[w - dpLen, w)`. -/
def rho (w : ℕ) (A : Finset ℕ) (x : ℕ) : ℕ :=
  ((R A).filter (fun p => w - dpLen w A x ≤ p)).card

/-! ### Bit lemmas -/

lemma xor_ne_zero {x y : ℕ} (h : x ≠ y) : x ^^^ y ≠ 0 := by
  intro h0
  apply h
  apply Nat.eq_of_testBit_eq
  intro i
  have := congrArg (fun n => n.testBit i) h0
  simp only [Nat.testBit_xor, Nat.zero_testBit] at this
  cases hx : x.testBit i <;> cases hy : y.testBit i <;> simp_all

lemma testBit_above_msb (n : ℕ) {i : ℕ} (hi : msb n < i) : n.testBit i = false := by
  apply Nat.testBit_lt_two_pow
  calc n < 2 ^ (msb n).succ := Nat.lt_pow_succ_log_self Nat.one_lt_two n
    _ ≤ 2 ^ i := Nat.pow_le_pow_right Nat.two_pos hi

lemma testBit_msb {n : ℕ} (hn : n ≠ 0) : n.testBit (msb n) = true := by
  by_contra h
  have h' : n.testBit (msb n) = false := by simpa using h
  have hlt : n < 2 ^ msb n := by
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h'
    · exact testBit_above_msb n hi
  exact absurd (Nat.pow_log_le_self 2 hn) (not_le.2 hlt)

/-- Characterisation of `msb`: the set bit above which all bits are clear. -/
lemma msb_eq_of {n m : ℕ} (hm : n.testBit m = true) (habove : ∀ i, m < i → n.testBit i = false) :
    msb n = m := by
  unfold msb
  apply Nat.log_eq_of_pow_le_of_lt_pow (Nat.ge_two_pow_of_testBit hm)
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  exact habove i (by omega)

lemma agree_above_msb_xor (x y : ℕ) {i : ℕ} (hi : msb (x ^^^ y) < i) :
    x.testBit i = y.testBit i := by
  have := testBit_above_msb (x ^^^ y) hi
  rw [Nat.testBit_xor] at this
  cases hx : x.testBit i <;> cases hy : y.testBit i <;> simp_all

lemma differ_at_msb_xor {x y : ℕ} (h : x ≠ y) :
    x.testBit (msb (x ^^^ y)) ≠ y.testBit (msb (x ^^^ y)) := by
  have hd := testBit_msb (xor_ne_zero h)
  rw [Nat.testBit_xor] at hd
  cases hx : x.testBit (msb (x ^^^ y)) <;> cases hy : y.testBit (msb (x ^^^ y)) <;> simp_all

/-- For `x < y`: at `msb (x xor y)`, `x` has `0` and `y` has `1`. -/
lemma key_bit {x y : ℕ} (hxy : x < y) :
    x.testBit (msb (x ^^^ y)) = false ∧ y.testBit (msb (x ^^^ y)) = true := by
  have hd := differ_at_msb_xor hxy.ne
  have hab := fun i (hi : msb (x ^^^ y) < i) => agree_above_msb_xor x y hi
  cases hx : x.testBit (msb (x ^^^ y)) <;> cases hy : y.testBit (msb (x ^^^ y))
  all_goals simp_all
  exact absurd (Nat.lt_of_testBit _ hy hx (fun j hj => (hab j hj).symm)) (not_lt.2 hxy.le)

lemma msb_xor_lt {w x y : ℕ} (hx : x < 2 ^ w) (hy : y < 2 ^ w) (hxy : x ≠ y) :
    msb (x ^^^ y) < w := by
  by_contra h
  have h1 := testBit_msb (xor_ne_zero hxy)
  have h2 : (x ^^^ y).testBit (msb (x ^^^ y)) = false :=
    Nat.testBit_lt_two_pow (lt_of_lt_of_le (Nat.xor_lt_two_pow hx hy)
      (Nat.pow_le_pow_right Nat.two_pos (not_lt.1 h)))
  rw [h1] at h2
  exact Bool.noConfusion h2

/-- A prefix of length `ℓ` (positions `[w-ℓ, w)`) separates `x` from `y` iff
`w - msb (x xor y) ≤ ℓ`.  This justifies the definition of `dpLen`. -/
theorem prefix_separates_iff {w x y ℓ : ℕ} (hx : x < 2 ^ w) (hy : y < 2 ^ w) (hxy : x ≠ y) :
    (∃ i, w - ℓ ≤ i ∧ i < w ∧ x.testBit i ≠ y.testBit i) ↔ w - msb (x ^^^ y) ≤ ℓ := by
  have hm := msb_xor_lt hx hy hxy
  constructor
  · rintro ⟨i, hi1, _, hi3⟩
    by_contra hcon
    exact hi3 (agree_above_msb_xor x y (by omega))
  · intro h
    exact ⟨msb (x ^^^ y), by omega, hm, differ_at_msb_xor hxy⟩

/-! ### Bits of `spread` -/

lemma testBit_sum_two_pow (s : Finset ℕ) (j : ℕ) :
    (∑ i ∈ s, 2 ^ i).testBit j = true ↔ j ∈ s := by
  rw [← Nat.mem_bitIndices, ← List.mem_toFinset, Finset.toFinset_bitIndices_sum_two_pow]

lemma testBit_spread (φ : ℕ → ℕ) (w x q : ℕ) :
    (spread φ w x).testBit q = true ↔ ∃ p, p < w ∧ x.testBit p = true ∧ φ p = q := by
  unfold spread
  rw [testBit_sum_two_pow]
  simp only [mem_image, mem_filter, mem_range]
  constructor
  · rintro ⟨p, ⟨h1, h2⟩, h3⟩; exact ⟨p, h1, h2, h3⟩
  · rintro ⟨p, h1, h2, h3⟩; exact ⟨p, ⟨h1, h2⟩, h3⟩

lemma StrictOnRange.le_iff {w : ℕ} {φ : ℕ → ℕ} (hφ : StrictOnRange w φ) {a b : ℕ}
    (ha : a < w) (hb : b < w) : φ a ≤ φ b ↔ a ≤ b := by
  constructor
  · intro h
    by_contra hc
    exact absurd h (not_le.2 (hφ b a (by omega) ha))
  · intro h
    rcases Nat.eq_or_lt_of_le h with rfl | h
    · exact le_rfl
    · exact (hφ a b h hb).le

lemma StrictOnRange.inj {w : ℕ} {φ : ℕ → ℕ} (hφ : StrictOnRange w φ) {a b : ℕ}
    (ha : a < w) (hb : b < w) (h : φ a = φ b) : a = b :=
  le_antisymm ((hφ.le_iff ha hb).1 h.le) ((hφ.le_iff hb ha).1 h.ge)

/-- Bit `φ p` of `spread x` is bit `p` of `x`. -/
lemma testBit_spread_phi {w : ℕ} {φ : ℕ → ℕ} (hφ : StrictOnRange w φ) (x : ℕ) {p : ℕ}
    (hp : p < w) : (spread φ w x).testBit (φ p) = x.testBit p := by
  rw [Bool.eq_iff_iff, testBit_spread]
  constructor
  · rintro ⟨p', hp', h1, h2⟩
    rw [← hφ.inj hp' hp h2]; exact h1
  · intro h; exact ⟨p, hp, h, rfl⟩

/-- Bits of `spread x` off the image `φ [0, w)` are `0`. -/
lemma testBit_spread_off {w : ℕ} {φ : ℕ → ℕ} (x q : ℕ) (hq : ∀ p, p < w → φ p ≠ q) :
    (spread φ w x).testBit q = false := by
  by_contra h
  have h' : (spread φ w x).testBit q = true := by simpa using h
  obtain ⟨p, hp, _, hpq⟩ := (testBit_spread φ w x q).1 h'
  exact hq p hp hpq

/-- `spread` produces `w'`-bit words. -/
theorem spread_lt_two_pow {w w' : ℕ} {φ : ℕ → ℕ} (hφw : ∀ p, p < w → φ p < w') (x : ℕ) :
    spread φ w x < 2 ^ w' := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  apply testBit_spread_off
  intro p hp hpi
  have := hφw p hp
  omega

/-! ### Main theorems -/

/-- **F3 (i).** For `w`-bit `x ≠ y`: `msb (spread x xor spread y) = φ (msb (x xor y))`. -/
theorem msb_spread_xor {w : ℕ} {φ : ℕ → ℕ} (hφ : StrictOnRange w φ) {x y : ℕ}
    (hx : x < 2 ^ w) (hy : y < 2 ^ w) (hxy : x ≠ y) :
    msb (spread φ w x ^^^ spread φ w y) = φ (msb (x ^^^ y)) := by
  set m := msb (x ^^^ y) with hmdef
  have hm : m < w := msb_xor_lt hx hy hxy
  apply msb_eq_of
  · rw [Nat.testBit_xor, testBit_spread_phi hφ x hm, testBit_spread_phi hφ y hm]
    have := differ_at_msb_xor hxy
    rw [← hmdef] at this
    cases hx' : x.testBit m <;> cases hy' : y.testBit m <;> simp_all
  · intro i hi
    have heq : (spread φ w x).testBit i = (spread φ w y).testBit i := by
      rw [Bool.eq_iff_iff, testBit_spread, testBit_spread]
      have key : ∀ p, p < w → φ p = i → x.testBit p = y.testBit p := by
        intro p hp hpi
        apply agree_above_msb_xor
        rw [← hmdef]
        by_contra hc
        have := (hφ.le_iff hp hm).2 (not_lt.1 hc)
        omega
      constructor
      · rintro ⟨p, hp, h1, h2⟩; exact ⟨p, hp, (key p hp h2) ▸ h1, h2⟩
      · rintro ⟨p, hp, h1, h2⟩; exact ⟨p, hp, (key p hp h2).symm ▸ h1, h2⟩
    rw [Nat.testBit_xor, heq]
    simp

/-- **F3 (ii).** `spread` is strictly increasing on `w`-bit words. -/
theorem spread_lt_spread {w : ℕ} {φ : ℕ → ℕ} (hφ : StrictOnRange w φ) {x y : ℕ}
    (hx : x < 2 ^ w) (hy : y < 2 ^ w) (hxy : x < y) :
    spread φ w x < spread φ w y := by
  obtain ⟨h0, h1⟩ := key_bit hxy
  have hm : msb (x ^^^ y) < w := msb_xor_lt hx hy hxy.ne
  have hms := msb_spread_xor hφ hx hy hxy.ne
  apply Nat.lt_of_testBit (φ (msb (x ^^^ y)))
  · rw [testBit_spread_phi hφ x hm, h0]
  · rw [testBit_spread_phi hφ y hm, h1]
  · intro j hj
    rw [← hms] at hj
    exact agree_above_msb_xor _ _ hj

theorem spread_strictMonoOn {w : ℕ} {φ : ℕ → ℕ} (hφ : StrictOnRange w φ) :
    StrictMonoOn (spread φ w) {x | x < 2 ^ w} :=
  fun _ hx _ hy hxy => spread_lt_spread hφ hx hy hxy

lemma spread_inj {w : ℕ} {φ : ℕ → ℕ} (hφ : StrictOnRange w φ) {x y : ℕ}
    (hx : x < 2 ^ w) (hy : y < 2 ^ w) : spread φ w x = spread φ w y ↔ x = y := by
  constructor
  · intro h
    rcases lt_trichotomy x y with h' | h' | h'
    · exact absurd h (spread_lt_spread hφ hx hy h').ne
    · exact h'
    · exact absurd h (spread_lt_spread hφ hy hx h').ne'
  · rintro rfl; rfl

lemma R_lt {w : ℕ} {A : Finset ℕ} (hA : ∀ x ∈ A, x < 2 ^ w) {p : ℕ} (hp : p ∈ R A) : p < w := by
  unfold R at hp
  simp only [mem_image, mem_filter, mem_product] at hp
  obtain ⟨⟨x, y⟩, ⟨⟨hx, hy⟩, hxy⟩, rfl⟩ := hp
  exact msb_xor_lt (hA x hx) (hA y hy) hxy

/-- **F3 (iii).** `R(spread A) = φ (R A)`. -/
theorem R_spread {w : ℕ} {φ : ℕ → ℕ} (hφ : StrictOnRange w φ) {A : Finset ℕ}
    (hA : ∀ x ∈ A, x < 2 ^ w) : R (A.image (spread φ w)) = (R A).image φ := by
  ext q
  unfold R
  simp only [mem_image, mem_filter, mem_product, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩, hab⟩, rfl⟩
    have hxy : x ≠ y := fun h => hab (h ▸ rfl)
    exact ⟨msb (x ^^^ y), ⟨x, y, ⟨⟨hx, hy⟩, hxy⟩, rfl⟩,
      (msb_spread_xor hφ (hA x hx) (hA y hy) hxy).symm⟩
  · rintro ⟨p, ⟨x, y, ⟨⟨hx, hy⟩, hxy⟩, rfl⟩, rfl⟩
    refine ⟨spread φ w x, spread φ w y, ⟨⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩, ?_⟩,
      msb_spread_xor hφ (hA x hx) (hA y hy) hxy⟩
    exact fun h => hxy ((spread_inj hφ (hA x hx) (hA y hy)).1 h)

/-- **F3 (iv).** `r(spread A) = r(A)`. -/
theorem r_spread {w : ℕ} {φ : ℕ → ℕ} (hφ : StrictOnRange w φ) {A : Finset ℕ}
    (hA : ∀ x ∈ A, x < 2 ^ w) : r (A.image (spread φ w)) = r A := by
  unfold r
  rw [R_spread hφ hA]
  apply card_image_of_injOn
  intro a ha b hb h
  exact hφ.inj (R_lt hA ha) (R_lt hA hb) h

/-- The distinguishing-prefix threshold, below `w`: position `p < w` lies in the
distinguishing prefix of `x` iff some other key `y` has `msb (x xor y) ≤ p`. -/
lemma dp_threshold_iff {w : ℕ} {A : Finset ℕ} (hA : ∀ x ∈ A, x < 2 ^ w) {x p : ℕ}
    (hxA : x ∈ A) (hp : p < w) :
    w - dpLen w A x ≤ p ↔ ∃ y ∈ A, y ≠ x ∧ msb (x ^^^ y) ≤ p := by
  have h1 : w - dpLen w A x ≤ p ↔ w - p ≤ dpLen w A x := by omega
  rw [h1]
  unfold dpLen
  rw [Finset.le_sup_iff (by simp; omega)]
  constructor
  · rintro ⟨y, hy, hle⟩
    obtain ⟨hyx, hyA⟩ := mem_erase.1 hy
    have := msb_xor_lt (hA x hxA) (hA y hyA) (Ne.symm hyx)
    exact ⟨y, hyA, hyx, by omega⟩
  · rintro ⟨y, hyA, hyx, hle⟩
    exact ⟨y, mem_erase.2 ⟨hyx, hyA⟩, by omega⟩

/-- **F3 (v).** For every key `x ∈ A`, `ρ_{spread x}(spread A) = ρ_x(A)`, the left side computed
for `w'`-bit words. -/
theorem rho_spread {w w' : ℕ} {φ : ℕ → ℕ} (hφ : StrictOnRange w φ)
    (hφw : ∀ p, p < w → φ p < w') {A : Finset ℕ} (hA : ∀ x ∈ A, x < 2 ^ w) {x : ℕ}
    (hxA : x ∈ A) :
    rho w' (A.image (spread φ w)) (spread φ w x) = rho w A x := by
  have hA' : ∀ z ∈ A.image (spread φ w), z < 2 ^ w' := by
    intro z hz
    obtain ⟨u, _, rfl⟩ := mem_image.1 hz
    exact spread_lt_two_pow hφw u
  have hxA' : spread φ w x ∈ A.image (spread φ w) := mem_image_of_mem _ hxA
  unfold rho
  rw [R_spread hφ hA, filter_image, card_image_of_injOn]
  · congr 1
    apply filter_congr
    intro p hp
    have hpw := R_lt hA hp
    show _ ↔ _
    rw [dp_threshold_iff hA' hxA' (hφw p hpw), dp_threshold_iff hA hxA hpw]
    constructor
    · rintro ⟨z, hz, hzx, hle⟩
      obtain ⟨y, hyA, rfl⟩ := mem_image.1 hz
      have hyx : y ≠ x := fun h => hzx (h ▸ rfl)
      rw [msb_spread_xor hφ (hA x hxA) (hA y hyA) (Ne.symm hyx)] at hle
      exact ⟨y, hyA, hyx,
        (hφ.le_iff (msb_xor_lt (hA x hxA) (hA y hyA) (Ne.symm hyx)) hpw).1 hle⟩
    · rintro ⟨y, hyA, hyx, hle⟩
      refine ⟨spread φ w y, mem_image_of_mem _ hyA,
        fun h => hyx ((spread_inj hφ (hA y hyA) (hA x hxA)).1 h), ?_⟩
      rw [msb_spread_xor hφ (hA x hxA) (hA y hyA) (Ne.symm hyx)]
      exact (hφ.le_iff (msb_xor_lt (hA x hxA) (hA y hyA) (Ne.symm hyx)) hpw).2 hle
  · intro a ha b hb h
    exact hφ.inj (R_lt hA (mem_filter.1 ha).1) (R_lt hA (mem_filter.1 hb).1) h

end V62.Padding

#print axioms V62.Padding.msb_spread_xor
#print axioms V62.Padding.spread_lt_spread
#print axioms V62.Padding.spread_strictMonoOn
#print axioms V62.Padding.spread_lt_two_pow
#print axioms V62.Padding.prefix_separates_iff
#print axioms V62.Padding.R_spread
#print axioms V62.Padding.r_spread
#print axioms V62.Padding.rho_spread
