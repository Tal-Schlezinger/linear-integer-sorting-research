import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

/-!
# Claim MATE (explorer `wild`): the deterministic core of algorithm MATE(k)

We formalize the *correctness* half of Theorem MATE (in the skeptic-corrected form) together with
the deterministic lemmas that the expected-time half rests on. The probabilistic statements
(`P[t ≠ T] ≤ 2^-k`, `E|REST| = O(n/λ²)`, the running-time bound) are not formalized; only the
deterministic facts they use are (exactness criterion, exact group accepted, the count
`2^(μ-1)` of band values with the other top bit).

## Model

`S` is the finite key set, `μ ≥ 1` the band width, `T x` the bottom position of `band_1(x)`
(so the band is `[T x, T x + μ)`), `U x ⊆ S` the scale-1 unit of `x`. The hypotheses
(`UnitModel`) are exactly the RSUH-T facts the informal proof uses:
* `agree` : keys of `U x` agree with `x` on every bit `≥ T x + μ`;
* `band`  : distinct keys of `U x` differ somewhere at or above `T x` (inside the band);
* `propV` : (Proposition V) a key agreeing with `x` on every bit `≥ T x + μ` lies in `U x`;
* `sameT` : keys of one unit have the same `T`.

Mate lists: `ys x` is a nonempty list of keys of `U x` other than `x` (any lists at all).

## The algorithm (in `ℕ`, no negative shifts)

`c x = max_i log2 (x ^^^ y_i)`, `t = c - μ + 1`. We store `s x = c x + 1 = t + μ` (the cut
position of the prefix), so `p x = x >>> s x`. The `μ`-bit field at `t` is
`field μ s x = ((x <<< μ) >>> s) % 2^μ`, which equals `(x >>> t) % 2^μ` when `t ≥ 0`
and `(x <<< -t) % 2^μ` when `t < 0` (`field_of_le`, `field_of_ge`): this is the skeptic's
correction (the field at a negative `t` needs a left shift).

Groups are pairs `(s, p)`. Group `g` *extends* group `h` (`gext g h`) if `g`'s prefix is
an extension of `h`'s: `g.1 ≤ h.1 ∧ g.2 >>> (h.1 - g.1) = h.2`. The depth-first order of
step 3 is `keyLt` (left-aligned prefix, ties: shorter prefix first). Acceptance is the greedy
scan `greedy` (the stack is only an implementation of it). Accepted keys are ordered by
`algLt` (group order, then field).

## Main results
* `c_bounds`        : `T x ≤ c x < T x + μ` (so `t ≤ T`).
* `group_in_unit`   : a group lies inside one unit.
* `field_lt_iff`/`same_group_lt_iff` : inside a group the field order is the key order.
* `greedy_nonnested`: accepted groups are pairwise non-nested.
* `mate_correct`    : on the accepted keys, `x < y ↔ algLt x y`, for every mate lists.
* `mate_output_sorted` : any list of accepted keys arranged in the algorithm's order is sorted.
* `exact_iff`       : `c x = T x + μ - 1` iff some mate differs from `x` at the top band bit.
* `exact_group_accepted` : the exact group of a unit extends no other group, so it is accepted
  whenever it is big enough.
* `card_top_bit_differs` : among the `2^μ` band values exactly `2^(μ-1)` have the other top bit.
-/

namespace V64.WildMATE

open Nat

/-! ## Bit lemmas -/

theorem shr_eq_iff (x y a : ℕ) :
    x >>> a = y >>> a ↔ ∀ j, a ≤ j → x.testBit j = y.testBit j := by
  constructor
  · intro h j hj
    have := congrArg (fun n => n.testBit (j - a)) h
    simp only [testBit_shiftRight] at this
    rwa [show a + (j - a) = j by omega] at this
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [testBit_shiftRight]
    exact h _ (by omega)

theorem xor_ne_zero {x y : ℕ} (hxy : x ≠ y) : x ^^^ y ≠ 0 := by
  intro h
  apply hxy
  apply Nat.eq_of_testBit_eq
  intro i
  have := congrArg (fun n => n.testBit i) h
  simp only [testBit_xor, zero_testBit] at this
  cases hx : x.testBit i <;> cases hy : y.testBit i <;> simp_all

theorem testBit_log2_xor {x y : ℕ} (hxy : x ≠ y) :
    x.testBit (x ^^^ y).log2 ≠ y.testBit (x ^^^ y).log2 := by
  have := testBit_log2 (xor_ne_zero hxy)
  rw [testBit_xor] at this
  intro h
  rw [h] at this
  simp at this

theorem testBit_eq_of_log2_lt {x y j : ℕ} (hj : (x ^^^ y).log2 < j) :
    x.testBit j = y.testBit j := by
  have hlt : x ^^^ y < 2 ^ j :=
    lt_of_lt_of_le lt_log2_self (Nat.pow_le_pow_right (by decide) hj)
  have := testBit_lt_two_pow hlt
  rw [testBit_xor] at this
  cases hx : x.testBit j <;> cases hy : y.testBit j <;> simp_all

theorem log2_lt_of_shr_eq {x y a : ℕ} (hne : x ≠ y) (h : x >>> a = y >>> a) :
    (x ^^^ y).log2 < a := by
  by_contra hc
  exact testBit_log2_xor hne ((shr_eq_iff x y a).1 h _ (by omega))

theorem shr_eq_of_log2_lt {x y a : ℕ} (h : (x ^^^ y).log2 < a) : x >>> a = y >>> a :=
  (shr_eq_iff x y a).2 fun _ hj => testBit_eq_of_log2_lt (by omega)

theorem shr_mono_eq {x y a b : ℕ} (hab : a ≤ b) (h : x >>> a = y >>> a) :
    x >>> b = y >>> b :=
  (shr_eq_iff x y b).2 fun j hj => (shr_eq_iff x y a).1 h j (by omega)

/-- If `x` and `y` differ at bit `j` and agree above it, then `log2 (x ^^^ y) = j`. -/
theorem log2_xor_eq {x y j : ℕ} (hd : x.testBit j ≠ y.testBit j)
    (ha : ∀ i, j < i → x.testBit i = y.testBit i) : (x ^^^ y).log2 = j := by
  have hne : x ≠ y := by rintro rfl; exact hd rfl
  rcases lt_trichotomy (x ^^^ y).log2 j with h | h | h
  · exact absurd (testBit_eq_of_log2_lt h) hd
  · exact h
  · exact absurd (ha _ h) (testBit_log2_xor hne)

/-! ## The field (left shift at negative `t`) -/

/-- The `μ`-bit field at `t = s - μ`: bits `[s - μ, s)` of `x`, with zeros at negative
positions. -/
def field (mu s x : ℕ) : ℕ := (x <<< mu) >>> s % 2 ^ mu

theorem testBit_field (mu s x i : ℕ) : (field mu s x).testBit i =
    (decide (i < mu) && (decide (mu ≤ s + i) && x.testBit (s + i - mu))) := by
  simp only [field, testBit_mod_two_pow, testBit_shiftRight, testBit_shiftLeft]

/-- `t = s - μ ≥ 0`: the field is `(x >>> t) % 2^μ`. -/
theorem field_of_le {mu s : ℕ} (h : mu ≤ s) (x : ℕ) :
    field mu s x = (x >>> (s - mu)) % 2 ^ mu := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_field, testBit_mod_two_pow, testBit_shiftRight]
  have h1 : s + i - mu = s - mu + i := by omega
  have h2 : mu ≤ s + i := by omega
  simp [h1, h2]

/-- `t = s - μ ≤ 0`: the field is `(x <<< (-t)) % 2^μ` (the skeptic's left shift). -/
theorem field_of_ge {mu s : ℕ} (h : s ≤ mu) (x : ℕ) :
    field mu s x = (x <<< (mu - s)) % 2 ^ mu := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_field, testBit_mod_two_pow, testBit_shiftLeft]
  have h1 : s + i - mu = i - (mu - s) := by omega
  have h2 : (mu ≤ s + i) ↔ (i ≥ mu - s) := by omega
  simp [h1, h2]

/-- Pairwise core: if the top differing bit `m` of `x ≠ y` lies in `[s - μ, s)`, the field
at `s` decides the comparison. -/
theorem field_lt_iff {x y s mu : ℕ} (hxy : x ≠ y) (hlo : s ≤ (x ^^^ y).log2 + mu)
    (hhi : (x ^^^ y).log2 < s) : x < y ↔ field mu s x < field mu s y := by
  set m := (x ^^^ y).log2 with hmdef
  have hd := testBit_log2_xor hxy
  rw [← hmdef] at hd
  have habove : ∀ j, m < j → x.testBit j = y.testBit j :=
    fun j hj => testBit_eq_of_log2_lt hj
  have fabove : ∀ j, m + mu - s < j →
      (field mu s x).testBit j = (field mu s y).testBit j := by
    intro j hj
    rw [testBit_field, testBit_field, habove (s + j - mu) (by omega)]
  have fx : (field mu s x).testBit (m + mu - s) = x.testBit m := by
    rw [testBit_field]
    have h1 : m + mu - s < mu := by omega
    have h2 : mu ≤ s + (m + mu - s) := by omega
    have h3 : s + (m + mu - s) - mu = m := by omega
    simp [h1, h2, h3]
  have fy : (field mu s y).testBit (m + mu - s) = y.testBit m := by
    rw [testBit_field]
    have h1 : m + mu - s < mu := by omega
    have h2 : mu ≤ s + (m + mu - s) := by omega
    have h3 : s + (m + mu - s) - mu = m := by omega
    simp [h1, h2, h3]
  cases hx : x.testBit m <;> cases hy : y.testBit m
  · exact absurd (hx.trans hy.symm) hd
  · have h1 : x < y := lt_of_testBit m hx hy habove
    have h2 : field mu s x < field mu s y :=
      lt_of_testBit (m + mu - s) (fx.trans hx) (fy.trans hy) fabove
    exact ⟨fun _ => h2, fun _ => h1⟩
  · have h1 : y < x := lt_of_testBit m hy hx (fun j hj => (habove j hj).symm)
    have h2 : field mu s y < field mu s x :=
      lt_of_testBit (m + mu - s) (fy.trans hy) (fx.trans hx) (fun j hj => (fabove j hj).symm)
    exact ⟨fun h => absurd h1 (Nat.lt_asymm h), fun h => absurd h2 (Nat.lt_asymm h)⟩
  · exact absurd (hx.trans hy.symm) hd

/-! ## Left-aligned prefixes -/

/-- Left-aligned prefix `(x >>> s) <<< s`. -/
def lalign (s x : ℕ) : ℕ := (x >>> s) <<< s

theorem lalign_eq (s x : ℕ) : lalign s x = x / 2 ^ s * 2 ^ s := by
  simp [lalign, shiftLeft_eq, shiftRight_eq_div_pow]

theorem lalign_le (s x : ℕ) : lalign s x ≤ x := by
  rw [lalign_eq]; exact Nat.div_mul_le_self x _

theorem lalign_anti {a b : ℕ} (h : b ≤ a) (x : ℕ) : lalign a x ≤ lalign b x := by
  rw [lalign_eq, lalign_eq]
  have hp : 2 ^ a = 2 ^ b * 2 ^ (a - b) := by
    rw [← Nat.pow_add]; congr 1; omega
  rw [hp, ← Nat.div_div_eq_div_mul]
  calc x / 2 ^ b / 2 ^ (a - b) * (2 ^ b * 2 ^ (a - b))
      = (x / 2 ^ b / 2 ^ (a - b) * 2 ^ (a - b)) * 2 ^ b := by ring
    _ ≤ (x / 2 ^ b) * 2 ^ b := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)

theorem lt_lalign_of {a u w : ℕ} (h : u >>> a < w >>> a) : u < lalign a w := by
  rw [lalign_eq]
  rw [shiftRight_eq_div_pow, shiftRight_eq_div_pow] at h
  have hp : 0 < 2 ^ a := Nat.two_pow_pos a
  have h1 : u < u / 2 ^ a * 2 ^ a + 2 ^ a := Nat.lt_div_mul_add hp
  have h2 : (u / 2 ^ a + 1) * 2 ^ a ≤ w / 2 ^ a * 2 ^ a := Nat.mul_le_mul_right _ h
  rw [Nat.add_mul, one_mul] at h2
  omega

/-- Separation of non-nested prefixes: if `b ≤ a` and the prefixes of `x` and `y` above `a`
differ, the left-aligned prefixes `lalign a x`, `lalign b y` compare as `x` and `y`. -/
theorem sep {a b x y : ℕ} (hba : b ≤ a) (hne : x >>> a ≠ y >>> a) :
    (x < y ∧ lalign a x < lalign b y) ∨ (y < x ∧ lalign b y < lalign a x) := by
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · left
    have h1 := lt_lalign_of h
    have h2 := lalign_le a y
    have h3 := lalign_le a x
    have h4 := lalign_anti hba y
    exact ⟨by omega, by omega⟩
  · right
    have h1 := lt_lalign_of h
    have h2 := lalign_le a x
    have h3 := lalign_le b y
    exact ⟨by omega, by omega⟩

/-! ## The RSUH-T unit model and the mate lists -/

structure UnitModel (S : Finset ℕ) (mu : ℕ) (T : ℕ → ℕ) (U : ℕ → Finset ℕ) : Prop where
  agree : ∀ x ∈ S, ∀ y ∈ U x, y >>> (T x + mu) = x >>> (T x + mu)
  band : ∀ x ∈ S, ∀ y ∈ U x, y ≠ x → T x ≤ (x ^^^ y).log2
  propV : ∀ x ∈ S, ∀ y ∈ S, y >>> (T x + mu) = x >>> (T x + mu) → y ∈ U x
  sameT : ∀ x ∈ S, ∀ y ∈ U x, T y = T x
  sub : ∀ x ∈ S, U x ⊆ S

/-- Every key has a nonempty list of genuine unit-mates (any lists at all). -/
def MateLists (S : Finset ℕ) (U : ℕ → Finset ℕ) (ys : ℕ → List ℕ) : Prop :=
  ∀ x ∈ S, ys x ≠ [] ∧ ∀ y ∈ ys x, y ∈ U x ∧ y ≠ x

/-- `c x = max_i msb (x ^^^ y_i)`. -/
def cval (ys : ℕ → List ℕ) (x : ℕ) : ℕ :=
  (ys x).foldr (fun y m => max ((x ^^^ y).log2) m) 0

/-- Cut position `s = c + 1 = t + μ`. -/
def sval (ys : ℕ → List ℕ) (x : ℕ) : ℕ := cval ys x + 1

/-- The group `(s, p)` of a key. -/
def grp (ys : ℕ → List ℕ) (x : ℕ) : ℕ × ℕ := (sval ys x, x >>> sval ys x)

/-- `g` extends `h`: `g`'s prefix is `h`'s prefix followed by more bits (or equal). -/
def gext (g h : ℕ × ℕ) : Bool := decide (g.1 ≤ h.1) && (g.2 >>> (h.1 - g.1) == h.2)

theorem gext_iff (g h : ℕ × ℕ) :
    gext g h = true ↔ g.1 ≤ h.1 ∧ g.2 >>> (h.1 - g.1) = h.2 := by
  unfold gext; simp

theorem gext_grp (ys : ℕ → List ℕ) (x z : ℕ) :
    gext (grp ys x) (grp ys z) = true ↔
      sval ys x ≤ sval ys z ∧ x >>> sval ys z = z >>> sval ys z := by
  rw [gext_iff]
  simp only [grp]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [← shiftRight_add, show sval ys x + (sval ys z - sval ys x) = sval ys z by omega] at h2
    exact h2
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [← shiftRight_add, show sval ys x + (sval ys z - sval ys x) = sval ys z by omega]
    exact h2

/-! ### foldr-max facts -/

theorem le_foldr_max (f : ℕ → ℕ) (l : List ℕ) :
    ∀ y ∈ l, f y ≤ l.foldr (fun y m => max (f y) m) 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    intro y hy
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 hy with rfl | hy
    · exact le_max_left _ _
    · exact le_trans (ih y hy) (le_max_right _ _)

theorem foldr_max_lt (f : ℕ → ℕ) (l : List ℕ) (B : ℕ) (hB : 0 < B)
    (h : ∀ y ∈ l, f y < B) : l.foldr (fun y m => max (f y) m) 0 < B := by
  induction l with
  | nil => simpa using hB
  | cons a l ih =>
    simp only [List.foldr_cons]
    exact max_lt (h a (by simp)) (ih fun y hy => h y (by simp [hy]))

theorem foldr_max_mem (f : ℕ → ℕ) (l : List ℕ) (hl : l ≠ []) :
    ∃ y ∈ l, l.foldr (fun y m => max (f y) m) 0 = f y := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a l ih =>
    simp only [List.foldr_cons]
    by_cases hl' : l = []
    · subst hl'; exact ⟨a, by simp, by simp⟩
    · obtain ⟨y, hy, he⟩ := ih hl'
      rcases le_total (f a) (l.foldr (fun y m => max (f y) m) 0) with h | h
      · exact ⟨y, by simp [hy], by rw [max_eq_right h, he]⟩
      · exact ⟨a, by simp, max_eq_left h⟩

/-! ### Bounds on `c` and `t` -/

section Model

variable {S : Finset ℕ} {mu : ℕ} {T : ℕ → ℕ} {U : ℕ → Finset ℕ} {ys : ℕ → List ℕ}

theorem mate_log2_bounds (hM : UnitModel S mu T U) (hY : MateLists S U ys) {x y : ℕ}
    (hx : x ∈ S) (hy : y ∈ ys x) :
    T x ≤ (x ^^^ y).log2 ∧ (x ^^^ y).log2 < T x + mu := by
  obtain ⟨hyU, hyx⟩ := (hY x hx).2 y hy
  refine ⟨hM.band x hx y hyU hyx, ?_⟩
  exact log2_lt_of_shr_eq (Ne.symm hyx) (hM.agree x hx y hyU).symm

/-- `T ≤ c ≤ T + μ - 1`, i.e. `t ≤ T`. -/
theorem c_bounds (hM : UnitModel S mu T U) (hY : MateLists S U ys) {x : ℕ} (hx : x ∈ S) :
    T x ≤ cval ys x ∧ cval ys x < T x + mu := by
  obtain ⟨hne, _⟩ := hY x hx
  obtain ⟨y, hy, he⟩ := foldr_max_mem (fun y => (x ^^^ y).log2) (ys x) hne
  have hb := mate_log2_bounds hM hY hx hy
  refine ⟨?_, ?_⟩
  · unfold cval; rw [he]; exact hb.1
  · exact foldr_max_lt _ _ _ (by omega) fun z hz => (mate_log2_bounds hM hY hx hz).2

theorem s_bounds (hM : UnitModel S mu T U) (hY : MateLists S U ys) {x : ℕ} (hx : x ∈ S) :
    T x + 1 ≤ sval ys x ∧ sval ys x ≤ T x + mu := by
  have := c_bounds hM hY hx
  unfold sval; omega

/-! ### Groups are correct -/

/-- A group lies inside one unit (its prefix covers all bits above `band_1`). -/
theorem group_in_unit (hM : UnitModel S mu T U) (hY : MateLists S U ys) {x z : ℕ}
    (hx : x ∈ S) (hz : z ∈ S) (hg : grp ys x = grp ys z) : z ∈ U x := by
  simp only [grp, Prod.mk.injEq] at hg
  obtain ⟨hs, hp⟩ := hg
  have hb := s_bounds hM hY hx
  apply hM.propV x hx z hz
  have : z >>> sval ys x = x >>> sval ys x := by rw [hp, hs]
  exact shr_mono_eq hb.2 this

/-- Inside a group the field order is the key order. -/
theorem same_group_lt_iff (hM : UnitModel S mu T U) (hY : MateLists S U ys) {x z : ℕ}
    (hx : x ∈ S) (hz : z ∈ S) (hg : grp ys x = grp ys z) :
    x < z ↔ field mu (sval ys x) x < field mu (sval ys z) z := by
  by_cases hxz : x = z
  · subst hxz; simp
  have hzU := group_in_unit hM hY hx hz hg
  have hband := hM.band x hx z hzU (Ne.symm hxz)
  have hb := s_bounds hM hY hx
  simp only [grp, Prod.mk.injEq] at hg
  obtain ⟨hs, hp⟩ := hg
  rw [← hs]
  have hp' : x >>> sval ys x = z >>> sval ys x := by rw [hp, hs]
  exact field_lt_iff hxz (by omega) (log2_lt_of_shr_eq hxz hp')

/-! ### The algorithm's order on accepted keys -/

/-- Order used by steps 3-4: left-aligned group prefix, ties by larger `s` (shorter prefix)
first, then the `μ`-bit field. -/
def algLt (mu : ℕ) (ys : ℕ → List ℕ) (x y : ℕ) : Prop :=
  lalign (sval ys x) x < lalign (sval ys y) y ∨
  (lalign (sval ys x) x = lalign (sval ys y) y ∧ sval ys y < sval ys x) ∨
  (lalign (sval ys x) x = lalign (sval ys y) y ∧ sval ys x = sval ys y ∧
    field mu (sval ys x) x < field mu (sval ys y) y)

/-- Correctness of the accepted part: if the accepted groups are pairwise non-nested, the
algorithm's order equals the key order on the accepted keys. Holds for every mate lists. -/
theorem lt_iff_algLt_of_nonnested (hM : UnitModel S mu T U) (hY : MateLists S U ys)
    (A : Finset ℕ) (hAS : A ⊆ S)
    (hA : ∀ x ∈ A, ∀ z ∈ A, gext (grp ys x) (grp ys z) = true → grp ys x = grp ys z) :
    ∀ x ∈ A, ∀ y ∈ A, (x < y ↔ algLt mu ys x y) := by
  intro x hx y hy
  by_cases hg : grp ys x = grp ys y
  · have hfield := same_group_lt_iff hM hY (hAS hx) (hAS hy) hg
    have hs : sval ys x = sval ys y := congrArg Prod.fst hg
    have hp : x >>> sval ys x = y >>> sval ys y := congrArg Prod.snd hg
    have hl : lalign (sval ys x) x = lalign (sval ys y) y := by
      simp only [lalign]; rw [hp, hs]
    unfold algLt
    rw [hfield]
    constructor
    · intro h; exact Or.inr (Or.inr ⟨hl, hs, h⟩)
    · rintro (h | ⟨_, h⟩ | ⟨_, _, h⟩)
      · omega
      · omega
      · exact h
  · rcases le_total (sval ys y) (sval ys x) with hle | hle
    · have hne : x >>> sval ys x ≠ y >>> sval ys x := by
        intro h
        exact hg (hA y hy x hx ((gext_grp ys y x).2 ⟨hle, h.symm⟩)).symm
      rcases sep hle hne with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨fun _ => Or.inl h2, fun _ => h1⟩
      · constructor
        · intro h; omega
        · rintro (h | ⟨h, _⟩ | ⟨h, _⟩) <;> omega
    · have hne : y >>> sval ys y ≠ x >>> sval ys y := by
        intro h
        exact hg (hA x hx y hy ((gext_grp ys x y).2 ⟨hle, h.symm⟩))
      rcases sep hle hne with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · constructor
        · intro h; omega
        · rintro (h | ⟨h, _⟩ | ⟨h, _⟩) <;> omega
      · exact ⟨fun _ => Or.inl h2, fun _ => h1⟩

end Model

/-! ## Depth-first order and greedy acceptance -/

/-- Depth-first order of groups: left-aligned prefix, ties by larger `s` first. -/
def keyLt (g h : ℕ × ℕ) : Prop :=
  g.2 <<< g.1 < h.2 <<< h.1 ∨ (g.2 <<< g.1 = h.2 <<< h.1 ∧ h.1 < g.1)

theorem keyLt_irrefl (g : ℕ × ℕ) : ¬ keyLt g g := by
  unfold keyLt; omega

theorem keyLt_asymm {g h : ℕ × ℕ} (h1 : keyLt g h) : ¬ keyLt h g := by
  unfold keyLt at *
  generalize g.2 <<< g.1 = a at *
  generalize h.2 <<< h.1 = b at *
  omega

/-- If `g` strictly extends `h`, then `h` comes first in depth-first order. -/
theorem keyLt_of_gext {g h : ℕ × ℕ} (he : gext g h = true) (hne : g ≠ h) : keyLt h g := by
  obtain ⟨g1, g2⟩ := g
  obtain ⟨h1, h2⟩ := h
  rw [gext_iff] at he
  obtain ⟨hle, hp⟩ := he
  simp only at hle hp
  have key : h2 <<< h1 ≤ g2 <<< g1 := by
    rw [← hp]
    have : (g2 >>> (h1 - g1)) <<< h1 = lalign (h1 - g1) g2 <<< g1 := by
      simp only [lalign, shiftLeft_eq, shiftRight_eq_div_pow]
      rw [show h1 = (h1 - g1) + g1 by omega, Nat.pow_add, show h1 - g1 + g1 - g1 = h1 - g1 by omega]
      ring
    rw [this, shiftLeft_eq, shiftLeft_eq]
    exact Nat.mul_le_mul_right _ (lalign_le _ _)
  unfold keyLt
  simp only
  rcases Nat.lt_or_eq_of_le key with h | h
  · exact Or.inl h
  · right
    refine ⟨h, ?_⟩
    rcases Nat.lt_or_eq_of_le hle with h' | h'
    · exact h'
    · subst h'
      simp at hp
      exact absurd (by rw [hp]) hne

/-- The greedy scan of step 3 (the stack only implements it): a group is accepted if it is
big enough and does not extend an already accepted group. -/
def greedyGo (big : ℕ × ℕ → Bool) : List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ)
  | acc, [] => acc
  | acc, g :: l =>
      greedyGo big (if big g && acc.all (fun h => !gext g h) then acc ++ [g] else acc) l

def greedy (big : ℕ × ℕ → Bool) (gs : List (ℕ × ℕ)) : List (ℕ × ℕ) := greedyGo big [] gs

/-- One step of the scan preserves the invariant. -/
theorem step_inv {acc l : List (ℕ × ℕ)} {g : ℕ × ℕ}
    (hlt : ∀ a ∈ acc, ∀ g' ∈ g :: l, keyLt a g') (hp : ∀ a' ∈ l, keyLt g a')
    (hn : ∀ a ∈ acc, ∀ b ∈ acc, gext a b = true → a = b)
    (hc : ∀ h ∈ acc, gext g h = true → h = g) :
    (∀ a ∈ acc ++ [g], ∀ g' ∈ l, keyLt a g') ∧
    (∀ a ∈ acc ++ [g], ∀ b ∈ acc ++ [g], gext a b = true → a = b) := by
  simp only [List.mem_append, List.mem_singleton]
  refine ⟨?_, ?_⟩
  · rintro a (ha | rfl) g' hg'
    · exact hlt a ha g' (by simp [hg'])
    · exact hp g' hg'
  · rintro a (ha | rfl) b (hb | rfl) hab
    · exact hn a ha b hb hab
    · by_contra hne
      exact keyLt_asymm (hlt a ha b (by simp)) (keyLt_of_gext hab hne)
    · exact (hc b hb hab).symm
    · rfl

theorem all_not_gext {acc : List (ℕ × ℕ)} {g : ℕ × ℕ}
    (hc : (acc.all fun h => !gext g h) = true) : ∀ h ∈ acc, gext g h = true → h = g := by
  intro h hh he
  rw [List.all_eq_true] at hc
  have := hc h hh
  rw [he] at this
  exact absurd this (by decide)

theorem greedyGo_spec (big : ℕ × ℕ → Bool) :
    ∀ (l acc : List (ℕ × ℕ)), l.Pairwise keyLt →
      (∀ a ∈ acc, ∀ g ∈ l, keyLt a g) →
      (∀ a ∈ acc, ∀ b ∈ acc, gext a b = true → a = b) →
      (∀ a ∈ greedyGo big acc l, ∀ b ∈ greedyGo big acc l, gext a b = true → a = b) ∧
      (∀ a ∈ acc, a ∈ greedyGo big acc l) ∧
      (∀ a ∈ greedyGo big acc l, a ∈ acc ∨ a ∈ l) := by
  intro l
  induction l with
  | nil =>
    intro acc _ _ hn
    exact ⟨hn, fun a ha => ha, fun a ha => Or.inl ha⟩
  | cons g l ih =>
    intro acc hp hlt hn
    rw [List.pairwise_cons] at hp
    simp only [greedyGo]
    split
    · rename_i hc
      rw [Bool.and_eq_true] at hc
      obtain ⟨hlt', hn'⟩ := step_inv hlt hp.1 hn (all_not_gext hc.2)
      obtain ⟨r1, r2, r3⟩ := ih (acc ++ [g]) hp.2 hlt' hn'
      refine ⟨r1, fun a ha => r2 a (by simp [ha]), fun a ha => ?_⟩
      rcases r3 a ha with h | h
      · rcases List.mem_append.1 h with h | h
        · exact Or.inl h
        · simp at h; subst h; exact Or.inr (by simp)
      · exact Or.inr (by simp [h])
    · have hlt' : ∀ a ∈ acc, ∀ g' ∈ l, keyLt a g' :=
        fun a ha g' hg' => hlt a ha g' (by simp [hg'])
      obtain ⟨r1, r2, r3⟩ := ih acc hp.2 hlt' hn
      refine ⟨r1, r2, fun a ha => ?_⟩
      rcases r3 a ha with h | h
      · exact Or.inl h
      · exact Or.inr (by simp [h])

/-- Accepted groups are pairwise non-nested. -/
theorem greedy_nonnested (big : ℕ × ℕ → Bool) (gs : List (ℕ × ℕ)) (hs : gs.Pairwise keyLt) :
    ∀ a ∈ greedy big gs, ∀ b ∈ greedy big gs, gext a b = true → a = b :=
  (greedyGo_spec big gs [] hs (by simp) (by simp)).1

/-- A big group that extends no other listed group is accepted. -/
theorem greedyGo_accepts (big : ℕ × ℕ → Bool) :
    ∀ (l acc : List (ℕ × ℕ)) (g : ℕ × ℕ), l.Pairwise keyLt →
      (∀ a ∈ acc, ∀ g' ∈ l, keyLt a g') →
      (∀ a ∈ acc, ∀ b ∈ acc, gext a b = true → a = b) →
      g ∈ l → big g = true → (∀ h ∈ acc ++ l, gext g h = true → h = g) →
      g ∈ greedyGo big acc l := by
  intro l
  induction l with
  | nil => intro _ _ _ _ _ hg; simp at hg
  | cons g0 l ih =>
    intro acc g hp hlt hn hg hbig hext
    have hp' := List.pairwise_cons.1 hp
    rcases List.mem_cons.1 hg with rfl | hg'
    · -- g is the head: it is accepted now
      have hnot : g ∉ acc := fun hin => keyLt_irrefl g (hlt g hin g (by simp))
      have hc' : ∀ h ∈ acc, gext g h = true → h = g :=
        fun h hh he => hext h (by simp [hh]) he
      have hc : (big g && acc.all (fun h => !gext g h)) = true := by
        rw [Bool.and_eq_true, List.all_eq_true]
        refine ⟨hbig, fun h hh => ?_⟩
        cases he : gext g h
        · rfl
        · exact absurd (hc' h hh he ▸ hh) hnot
      simp only [greedyGo, hc, ite_true]
      obtain ⟨hlt', hn'⟩ := step_inv hlt hp'.1 hn hc'
      exact (greedyGo_spec big l (acc ++ [g]) hp'.2 hlt' hn').2.1 g (by simp)
    · simp only [greedyGo]
      split
      · rename_i hc
        rw [Bool.and_eq_true] at hc
        obtain ⟨hlt', hn'⟩ := step_inv hlt hp'.1 hn (all_not_gext hc.2)
        apply ih (acc ++ [g0]) g hp'.2 hlt' hn' hg' hbig
        intro h hh hgh
        apply hext h _ hgh
        simp only [List.mem_append, List.mem_cons] at hh ⊢
        tauto
      · apply ih acc g hp'.2 (fun a ha g' hg' => hlt a ha g' (by simp [hg'])) hn hg' hbig
        intro h hh hgh
        apply hext h _ hgh
        simp only [List.mem_append, List.mem_cons] at hh ⊢
        tauto


/-! ## Main theorems -/

section Main

variable {S : Finset ℕ} {mu : ℕ} {T : ℕ → ℕ} {U : ℕ → Finset ℕ} {ys : ℕ → List ℕ}

/-- **Theorem MATE, correctness (skeptic-corrected form).** For every RSUH-T-like unit model,
every lists of genuine unit-mates (any `k ≥ 1`), every list `gs` of groups in depth-first order
and every size test `big`, on the keys whose group is accepted by the greedy scan the
algorithm's order (group order, then the left-shift-corrected field) is the key order. -/
theorem mate_correct (hM : UnitModel S mu T U) (hY : MateLists S U ys)
    (big : ℕ × ℕ → Bool) (gs : List (ℕ × ℕ)) (hs : gs.Pairwise keyLt) :
    ∀ x ∈ S.filter (fun x => grp ys x ∈ greedy big gs),
    ∀ y ∈ S.filter (fun x => grp ys x ∈ greedy big gs),
      (x < y ↔ algLt mu ys x y) := by
  apply lt_iff_algLt_of_nonnested hM hY _ (Finset.filter_subset _ _)
  intro x hx z hz he
  simp only [Finset.mem_filter] at hx hz
  exact greedy_nonnested big gs hs _ hx.2 _ hz.2 he

/-- Consequently, any arrangement of accepted keys in the algorithm's order (as produced by
the radix sort of step 4) is strictly increasing; merging with the comparison-sorted REST
then gives the sorted output. -/
theorem mate_output_sorted (hM : UnitModel S mu T U) (hY : MateLists S U ys)
    (big : ℕ × ℕ → Bool) (gs : List (ℕ × ℕ)) (hs : gs.Pairwise keyLt) (out : List ℕ)
    (hout : ∀ x ∈ out, x ∈ S ∧ grp ys x ∈ greedy big gs)
    (hord : out.Pairwise (algLt mu ys)) : out.Pairwise (· < ·) := by
  have hc := mate_correct hM hY big gs hs
  refine List.Pairwise.imp_of_mem ?_ hord
  intro a b ha hb hab
  have ha' := hout a ha
  have hb' := hout b hb
  exact (hc a (by simp [ha'.1, ha'.2]) b (by simp [hb'.1, hb'.2])).2 hab

/-- **Exactness criterion.** `t(x) = T(x)` (i.e. `c = T + μ - 1`) iff some mate differs from
`x` at the top band bit `T + μ - 1`. -/
theorem exact_iff (hM : UnitModel S mu T U) (hY : MateLists S U ys) (hmu : 1 ≤ mu)
    {x : ℕ} (hx : x ∈ S) :
    cval ys x = T x + mu - 1 ↔
      ∃ y ∈ ys x, y.testBit (T x + mu - 1) ≠ x.testBit (T x + mu - 1) := by
  have hb := c_bounds hM hY hx
  constructor
  · intro hc
    obtain ⟨y, hy, he⟩ := foldr_max_mem (fun y => (x ^^^ y).log2) (ys x) (hY x hx).1
    have hyne : x ≠ y := Ne.symm ((hY x hx).2 y hy).2
    refine ⟨y, hy, fun h => ?_⟩
    have := testBit_log2_xor hyne
    have hcv : (x ^^^ y).log2 = T x + mu - 1 := by
      unfold cval at hc; rw [he] at hc; exact hc
    rw [hcv] at this
    exact this h.symm
  · rintro ⟨y, hy, hd⟩
    have hyb := mate_log2_bounds hM hY hx hy
    have hl : (x ^^^ y).log2 = T x + mu - 1 := by
      apply log2_xor_eq (Ne.symm hd)
      intro i hi
      exact testBit_eq_of_log2_lt (by omega)
    have : (x ^^^ y).log2 ≤ cval ys x := le_foldr_max (fun y => (x ^^^ y).log2) (ys x) y hy
    omega

/-- Every group of the unit of `x` extends the group of an exact key `x`. -/
theorem unit_groups_extend_exact (hM : UnitModel S mu T U) (hY : MateLists S U ys)
    (hmu : 1 ≤ mu) {x z : ℕ} (hx : x ∈ S) (hexact : cval ys x = T x + mu - 1)
    (hzU : z ∈ U x) : gext (grp ys z) (grp ys x) = true := by
  have hz : z ∈ S := hM.sub x hx hzU
  rw [gext_grp]
  have hTz := hM.sameT x hx z hzU
  have hbz := s_bounds hM hY hz
  have hsx : sval ys x = T x + mu := by unfold sval; omega
  refine ⟨by omega, ?_⟩
  rw [hsx]
  exact hM.agree x hx z hzU

/-- The exact group of a unit extends no other group of keys. -/
theorem exact_group_minimal (hM : UnitModel S mu T U) (hY : MateLists S U ys)
    (hmu : 1 ≤ mu) {x z : ℕ} (hx : x ∈ S) (hz : z ∈ S) (hexact : cval ys x = T x + mu - 1)
    (he : gext (grp ys x) (grp ys z) = true) : grp ys z = grp ys x := by
  rw [gext_grp] at he
  obtain ⟨hle, hp⟩ := he
  have hsx : sval ys x = T x + mu := by unfold sval; omega
  have hbz := s_bounds hM hY hz
  have hxU : x ∈ U z := hM.propV z hz x hx (shr_mono_eq hbz.2 hp)
  have hT := hM.sameT z hz x hxU
  have hs : sval ys z = sval ys x := by omega
  simp only [grp, Prod.mk.injEq]
  refine ⟨hs, ?_⟩
  rw [hs] at hp ⊢
  exact hp.symm

/-- **The exact group is accepted** whenever it is listed and big enough (for example
`big g` = "the group has `≥ 2` keys"), provided every listed group is the group of some key. -/
theorem exact_group_accepted (hM : UnitModel S mu T U) (hY : MateLists S U ys)
    (hmu : 1 ≤ mu) (big : ℕ × ℕ → Bool) (gs : List (ℕ × ℕ)) (hs : gs.Pairwise keyLt)
    (hgs : ∀ g ∈ gs, ∃ z ∈ S, grp ys z = g) {x : ℕ} (hx : x ∈ S)
    (hexact : cval ys x = T x + mu - 1) (hin : grp ys x ∈ gs) (hbig : big (grp ys x) = true) :
    grp ys x ∈ greedy big gs := by
  apply greedyGo_accepts big gs [] _ hs (by simp) (by simp) hin hbig
  intro h hh he
  simp only [List.nil_append] at hh
  obtain ⟨z, hz, rfl⟩ := hgs h hh
  exact exact_group_minimal hM hY hmu hx hz hexact he

end Main

/-! ## The counting behind `P[mate is exact-witness] = 2^(μ-1)/(2^μ-1)` -/

/-- Among the `2^μ` band values exactly `2^(μ-1)` have top bit different from a given one
(all of them differ from the given value, so they are among its `2^μ - 1` other values). -/
theorem card_top_bit_differs (m : ℕ) (b : Bool) :
    ((Finset.range (2 ^ (m + 1))).filter (fun v => v.testBit m ≠ b)).card = 2 ^ m := by
  have key : ∀ v, v < 2 ^ (m + 1) → (v.testBit m = decide (2 ^ m ≤ v)) := by
    intro v hv
    by_cases h : 2 ^ m ≤ v
    · have hv' : v = 2 ^ m + (v - 2 ^ m) := by omega
      have hlt : v - 2 ^ m < 2 ^ m := by rw [Nat.pow_succ] at hv; omega
      rw [hv', testBit_two_pow_add_eq, testBit_lt_two_pow hlt]
      simp
    · rw [testBit_lt_two_pow (by omega)]; simp [h]
  have hp : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; ring
  cases b
  · have : (Finset.range (2 ^ (m + 1))).filter (fun v => v.testBit m ≠ false) =
        Finset.Ico (2 ^ m) (2 ^ (m + 1)) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      constructor
      · rintro ⟨h1, h2⟩
        rw [key v h1] at h2
        simp at h2; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩
        rw [key v h2]; simp [h1, h2]
    rw [this, Nat.card_Ico, hp, Nat.add_sub_cancel]
  · have : (Finset.range (2 ^ (m + 1))).filter (fun v => v.testBit m ≠ true) =
        Finset.range (2 ^ m) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨h1, h2⟩
        rw [key v h1] at h2
        simp at h2; exact h2
      · intro h1
        have h1' : v < 2 ^ (m + 1) := by omega
        rw [key v h1']; simp; omega
    rw [this, Finset.card_range]

end V64.WildMATE

#print axioms V64.WildMATE.mate_correct
#print axioms V64.WildMATE.mate_output_sorted
#print axioms V64.WildMATE.lt_iff_algLt_of_nonnested
#print axioms V64.WildMATE.greedy_nonnested
#print axioms V64.WildMATE.c_bounds
#print axioms V64.WildMATE.group_in_unit
#print axioms V64.WildMATE.same_group_lt_iff
#print axioms V64.WildMATE.field_lt_iff
#print axioms V64.WildMATE.field_of_le
#print axioms V64.WildMATE.field_of_ge
#print axioms V64.WildMATE.exact_iff
#print axioms V64.WildMATE.unit_groups_extend_exact
#print axioms V64.WildMATE.exact_group_minimal
#print axioms V64.WildMATE.exact_group_accepted
#print axioms V64.WildMATE.card_top_bit_differs
