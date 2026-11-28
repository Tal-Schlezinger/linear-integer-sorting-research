import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Dedup
import Mathlib.Tactic.Ring

/-!
# Theorem MATE-1 (v64, `gap_batch_pack` section 1): deterministic correctness of algorithm MATE-1

Source: `theory_v64/explorer_notes/gap_batch_pack.md`, section 1.2 (algorithm) and 1.3 (a).

## What is formalized

* An **executable model of steps 1-7** (`steps16`, `mate1`) on a list of keys `keys : List ℕ`,
  a band width `mu` and an arbitrary candidate function `y : ℕ → ℕ`:
  1. `cval y x = msb (x ^^^ y x)`, cut `sval y x = c + 1`, group `grp y x = (c + 1, x >>> (c + 1))`;
  2. `groupList` : the distinct groups (hash grouping is modelled by `dedup`);
  3. sorted in the preorder of the prefix trie (`gle`: left-aligned prefix, ties by larger `c`
     first), modelled by `mergeSort`;
  4. `scan` : the stack scan.  The stack never holds more than one group (a group is pushed
     only when the stack is empty after popping), so the state is `cur : Option Grp`.
     `acceptor big gs g` is the group that `g` is attached to (`some g` itself if `g` is
     accepted, `none` if `g` goes to REST); `big g` = "the group has `≥ 2` keys" (`bigIn`);
  5. the accepted and attached keys are sorted by `(rank of acceptor, μ-bit field below c_α)`
     (`skey`, `kle`; the field is `field mu s x = ((x <<< mu) >>> s) % 2^mu`, the note's
     left-shift form); the radix sort is modelled by `mergeSort` on that key;
  6. REST is comparison-sorted and merged in (`List.merge`);
  7. `mate1` returns the result if it is strictly increasing and a fallback sort otherwise.
* **Any candidates** (`mate1_eq_sort`, `mate1_correct`, `steps16_perm`, `check_sound`): for every
  key list, every `mu` and every candidate function (valid or not, no hypothesis at all),
  steps 1-6 output a permutation of the input, and `mate1` returns exactly the sorted list.
  So whenever the final check passes, the order output by steps 1-6 is the sorted order.
* **Valid mates** (`steps16_sorted`, `mate1_eq_steps16`): under the unit hypotheses
  (`UnitModel`, an abstract form of (V1)-(V3) of the note) and `y x` a mate of `x` for every
  key, the output of steps 1-6 is already strictly increasing, so the check never fires.
* **Structure of the blocks** (`c_bounds`, `group_in_unit`, `mem_block_iff`,
  `block_characterization`, `exact_block_eq_unit`, `exact_unit_one_block`): `c(x)` lies in
  `band_1`; a group lies in one unit; the block of an accepted group `α = grp x0` (its own keys
  and the attached ones) is exactly the set of keys of the unit of `x0` that agree with `x0`
  on all positions `≥ c_α + 1` (these include all positions above `band_1`) and whose own cut
  is not higher; if `x0` is exact (`c = T + μ - 1`) and its group has `≥ 2` keys, then the
  group is accepted and its block is the whole unit (deterministic part of the REST bound).
* **The scan** (`gext_of_between`, `scan_sim`, `acceptor_eq_some_iff`, `greedy_nonnested`):
  subtrees are contiguous in preorder, hence the one-entry stack scan agrees with the greedy
  rule "accept a big group that extends no accepted group", and accepted groups are pairwise
  non-nested.

## What is not formalized

* Part (b) (expected number of groups, `E|REST|`, running time) and part (c).
* The hash table, the radix sort and the list concatenation are modelled by their
  input/output behaviour (`dedup`, `mergeSort`, `lookup`); no cost model.
* The derivation of `UnitModel` from the RS-type layouts (it is a hypothesis here).

## Unit hypotheses (`UnitModel`, as in `V64/L6_wild_MATE.lean`)

`T x` = bottom position of `band_1(x)`, `U x` = the scale-1 unit of `x`.
* `agree` (V1): keys of `U x` agree with `x` on every position `≥ T x + μ`;
* `band` (V1): distinct keys of `U x` differ at a position `≥ T x`;
* `propV` (V2): a key agreeing with `x` on every position `≥ T x + μ` lies in `U x`;
* `sameT`: keys of one unit have the same `T`;  `sub`: `U x ⊆ S`.
(V3) (inside a unit the order is the order of the band value) follows from `agree` for
natural numbers and is not a separate hypothesis.
-/

namespace V64B.Mate1

open Nat

/-! ## Bit lemmas (as in `V64/L6_wild_MATE.lean`) -/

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

theorem shr_mono_eq {x y a b : ℕ} (hab : a ≤ b) (h : x >>> a = y >>> a) :
    x >>> b = y >>> b :=
  (shr_eq_iff x y b).2 fun j hj => (shr_eq_iff x y a).1 h j (by omega)

/-! ## The field (left-shift form of step 5) -/

/-- The `μ`-bit field just below the cut `s = c + 1`: bits `[s - μ, s)` of `x`, with zeros at
negative positions.  This is the note's `((x << mu) >> (c + 1)) mod 2^mu`. -/
def field (mu s x : ℕ) : ℕ := (x <<< mu) >>> s % 2 ^ mu

theorem testBit_field (mu s x i : ℕ) : (field mu s x).testBit i =
    (decide (i < mu) && (decide (mu ≤ s + i) && x.testBit (s + i - mu))) := by
  simp only [field, testBit_mod_two_pow, testBit_shiftRight, testBit_shiftLeft]

/-- If `c - μ + 1 ≥ 0` the field is the note's `(x >> (c - μ + 1)) mod 2^μ`. -/
theorem field_of_le {mu s : ℕ} (h : mu ≤ s) (x : ℕ) :
    field mu s x = (x >>> (s - mu)) % 2 ^ mu := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_field, testBit_mod_two_pow, testBit_shiftRight]
  have h1 : s + i - mu = s - mu + i := by omega
  have h2 : mu ≤ s + i := by omega
  simp [h1, h2]

/-- Pairwise core: if the top differing bit of `x ≠ y` lies in `[s - μ, s)`, the field at `s`
decides the comparison. -/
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

/-- `(p <<< a) / 2^b = p >>> (b - a)` for `a ≤ b`. -/
theorem shl_div (p : ℕ) {a b : ℕ} (h : a ≤ b) : (p <<< a) / 2 ^ b = p >>> (b - a) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [shiftLeft_eq, shiftRight_eq_div_pow, Nat.add_sub_cancel_left, Nat.pow_add,
    Nat.mul_comm (2 ^ a) (2 ^ d)]
  exact Nat.mul_div_mul_right _ _ (Nat.two_pow_pos a)

/-! ## Groups, the extension relation and the preorder -/

/-- A group `(s, p)`: cut position `s = c + 1` and prefix `p = x >>> s`. -/
abbrev Grp := ℕ × ℕ

/-- Step 1: `c(x) = msb (x XOR y(x))`. -/
def cval (y : ℕ → ℕ) (x : ℕ) : ℕ := (x ^^^ y x).log2

/-- Cut position `s = c + 1`. -/
def sval (y : ℕ → ℕ) (x : ℕ) : ℕ := cval y x + 1

/-- Step 1: the group key `(c + 1, x >> (c + 1))` of a key. -/
def grp (y : ℕ → ℕ) (x : ℕ) : Grp := (sval y x, x >>> sval y x)

/-- `g` extends `h`: `g`'s prefix is `h`'s prefix followed by more bits (or equal). -/
def gext (g h : Grp) : Bool := decide (g.1 ≤ h.1) && (g.2 >>> (h.1 - g.1) == h.2)

theorem gext_iff (g h : Grp) :
    gext g h = true ↔ g.1 ≤ h.1 ∧ g.2 >>> (h.1 - g.1) = h.2 := by
  unfold gext; simp

theorem gext_refl (g : Grp) : gext g g = true := by
  rw [gext_iff]; simp

/-- The group of `x` extends `a` iff `x`'s cut is not above `a`'s and `x` carries `a`'s prefix. -/
theorem gext_grp_iff (y : ℕ → ℕ) (x : ℕ) (a : Grp) :
    gext (grp y x) a = true ↔ sval y x ≤ a.1 ∧ x >>> a.1 = a.2 := by
  rw [gext_iff]
  simp only [grp]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [← shiftRight_add, show sval y x + (a.1 - sval y x) = a.1 by omega] at h2
    exact h2
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [← shiftRight_add, show sval y x + (a.1 - sval y x) = a.1 by omega]
    exact h2

/-- Two prefixes of one group are nested. -/
theorem gext_nested {g a b : Grp} (ha : gext g a = true) (hb : gext g b = true) :
    gext a b = true ∨ gext b a = true := by
  rw [gext_iff] at ha hb
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  rcases le_total a.1 b.1 with h | h
  · left
    rw [gext_iff]
    refine ⟨h, ?_⟩
    rw [← ha2, ← shiftRight_add, ← hb2]
    congr 1; omega
  · right
    rw [gext_iff]
    refine ⟨h, ?_⟩
    rw [← hb2, ← shiftRight_add, ← ha2]
    congr 1; omega

/-- Step 3: preorder of the prefix trie: left-aligned prefix, ties by larger `c` first. -/
def keyLt (g h : Grp) : Prop :=
  g.2 <<< g.1 < h.2 <<< h.1 ∨ (g.2 <<< g.1 = h.2 <<< h.1 ∧ h.1 < g.1)

theorem keyLt_irrefl (g : Grp) : ¬ keyLt g g := by
  unfold keyLt; omega

theorem keyLt_asymm {g h : Grp} (h1 : keyLt g h) : ¬ keyLt h g := by
  unfold keyLt at *
  generalize g.2 <<< g.1 = a at *
  generalize h.2 <<< h.1 = b at *
  omega

/-- If `g` strictly extends `h`, then `h` comes first in preorder. -/
theorem keyLt_of_gext {g h : Grp} (he : gext g h = true) (hne : g ≠ h) : keyLt h g := by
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

/-- **Subtrees are contiguous in preorder**: if `g'` extends `h` and `g` lies between `h` and
`g'` in preorder, then `g` extends `h`. -/
theorem gext_of_between {h g g' : Grp} (h1 : keyLt h g) (h2 : keyLt g g')
    (he : gext g' h = true) : gext g h = true := by
  rw [gext_iff] at he ⊢
  obtain ⟨hle, hp⟩ := he
  unfold keyLt at h1 h2
  have hpos : 0 < 2 ^ h.1 := Nat.two_pow_pos _
  have e1 : (g'.2 <<< g'.1) / 2 ^ h.1 = h.2 := by rw [shl_div _ hle, hp]
  have hH : h.2 <<< h.1 = h.2 * 2 ^ h.1 := shiftLeft_eq _ _
  have lo : h.2 * 2 ^ h.1 ≤ g'.2 <<< g'.1 := by
    rw [← e1]; exact Nat.div_mul_le_self _ _
  have hi : g'.2 <<< g'.1 < h.2 * 2 ^ h.1 + 2 ^ h.1 := by
    rw [← e1]; exact Nat.lt_div_mul_add hpos
  rw [hH] at h1
  generalize hLg' : g'.2 <<< g'.1 = Lg' at *
  generalize hHH : h.2 * 2 ^ h.1 = H at *
  have glo : H ≤ g.2 <<< g.1 := by omega
  have ghi : g.2 <<< g.1 < H + 2 ^ h.1 := by omega
  have e2 : (g.2 <<< g.1) / 2 ^ h.1 = h.2 := by
    apply Nat.div_eq_of_lt_le
    · rw [hHH]; exact glo
    · rw [Nat.add_mul, Nat.one_mul, hHH]; exact ghi
  rcases le_or_gt g.1 h.1 with hgl | hgl
  · exact ⟨hgl, by rw [← shl_div _ hgl, e2]⟩
  · exfalso
    have e3 : g.2 <<< g.1 = (g.2 * 2 ^ (g.1 - h.1)) * 2 ^ h.1 := by
      rw [shiftLeft_eq, Nat.mul_assoc, ← Nat.pow_add]
      congr 2; omega
    have e4 : g.2 * 2 ^ (g.1 - h.1) = h.2 := by
      rw [e3, Nat.mul_div_cancel _ hpos] at e2; exact e2
    have e5 : g.2 <<< g.1 = H := by rw [e3, e4, hHH]
    omega

/-! ## Step 4: the stack scan and the greedy rule -/

/-- One step of the scan.  `cur` is the stack (it never holds more than one group): attach `g`
to `cur` if `g` extends it; otherwise pop, and accept `g` if it is big, else send it to REST. -/
def step (big : Grp → Bool) (cur : Option Grp) (g : Grp) : Option Grp :=
  match cur with
  | some a => if gext g a then some a else if big g then some g else none
  | none => if big g then some g else none

/-- Step 4: the scan over the groups in preorder.  It returns, for each group, the accepted
group it belongs to (`some g` itself when `g` is accepted, `none` when `g` goes to REST). -/
def scan (big : Grp → Bool) : Option Grp → List Grp → List (Grp × Option Grp)
  | _, [] => []
  | cur, g :: l => (g, step big cur g) :: scan big (step big cur g) l

/-- The accepted group that `g` belongs to after the scan of `gs` (`none`: REST). -/
def acceptor (big : Grp → Bool) (gs : List Grp) (g : Grp) : Option Grp :=
  match (scan big none gs).lookup g with
  | some ob => ob
  | none => none

/-- The greedy rule: a group is accepted iff it is big and extends no accepted group. -/
def greedyGo (big : Grp → Bool) : List Grp → List Grp → List Grp
  | acc, [] => acc
  | acc, g :: l =>
      greedyGo big (if big g && acc.all (fun h => !gext g h) then acc ++ [g] else acc) l

/-- The list of accepted groups. -/
def greedy (big : Grp → Bool) (gs : List Grp) : List Grp := greedyGo big [] gs

theorem step_attach (big : Grp → Bool) {a g : Grp} (h : gext g a = true) :
    step big (some a) g = some a := by
  simp [step, h]

theorem step_other (big : Grp → Bool) {cur : Option Grp} {g : Grp}
    (h : ∀ a, cur = some a → gext g a = false) :
    step big cur g = if big g then some g else none := by
  cases cur with
  | none => rfl
  | some a => simp [step, h a rfl]

/-- One step of the greedy rule preserves the invariant. -/
theorem step_inv {acc l : List Grp} {g : Grp}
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

theorem all_not_gext {acc : List Grp} {g : Grp}
    (hc : (acc.all fun h => !gext g h) = true) : ∀ h ∈ acc, gext g h = true → h = g := by
  intro h hh he
  rw [List.all_eq_true] at hc
  have := hc h hh
  rw [he] at this
  exact absurd this (by decide)

theorem greedyGo_spec (big : Grp → Bool) :
    ∀ (l acc : List Grp), l.Pairwise keyLt →
      (∀ a ∈ acc, ∀ g ∈ l, keyLt a g) →
      (∀ a ∈ acc, ∀ b ∈ acc, gext a b = true → a = b) →
      (∀ a ∈ greedyGo big acc l, ∀ b ∈ greedyGo big acc l, gext a b = true → a = b) ∧
      (∀ a ∈ acc, a ∈ greedyGo big acc l) ∧
      (∀ a ∈ greedyGo big acc l, a ∈ acc ∨ (a ∈ l ∧ big a = true)) := by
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
        · simp at h; subst h; exact Or.inr ⟨by simp, hc.1⟩
      · exact Or.inr ⟨by simp [h.1], h.2⟩
    · have hlt' : ∀ a ∈ acc, ∀ g' ∈ l, keyLt a g' :=
        fun a ha g' hg' => hlt a ha g' (by simp [hg'])
      obtain ⟨r1, r2, r3⟩ := ih acc hp.2 hlt' hn
      refine ⟨r1, r2, fun a ha => ?_⟩
      rcases r3 a ha with h | h
      · exact Or.inl h
      · exact Or.inr ⟨by simp [h.1], h.2⟩

/-- Accepted groups are pairwise non-nested. -/
theorem greedy_nonnested (big : Grp → Bool) (gs : List Grp) (hs : gs.Pairwise keyLt) :
    ∀ a ∈ greedy big gs, ∀ b ∈ greedy big gs, gext a b = true → a = b :=
  (greedyGo_spec big gs [] hs (by simp) (by simp)).1

/-- Accepted groups are listed groups and big. -/
theorem greedy_sub (big : Grp → Bool) (gs : List Grp) (hs : gs.Pairwise keyLt) :
    ∀ a ∈ greedy big gs, a ∈ gs ∧ big a = true := by
  intro a ha
  rcases (greedyGo_spec big gs [] hs (by simp) (by simp)).2.2 a ha with h | h
  · simp at h
  · exact h

/-- **The one-entry stack scan simulates the greedy rule.**  Invariant: `cur` is an accepted
group, and an accepted group other than `cur` has no extension among the remaining groups
(by contiguity of subtrees in preorder). -/
theorem scan_sim (big : Grp → Bool) :
    ∀ (l acc : List Grp) (cur : Option Grp), l.Pairwise keyLt →
      (∀ h ∈ acc, ∀ g ∈ l, keyLt h g) →
      (∀ a, cur = some a → a ∈ acc) →
      (∀ h ∈ acc, ∀ g ∈ l, gext g h = true → cur = some h) →
      (∀ a ∈ acc, ∀ b ∈ acc, gext a b = true → a = b) →
      ∀ g ob, (g, ob) ∈ scan big cur l →
        g ∈ l ∧ (∀ b, ob = some b → b ∈ greedyGo big acc l ∧ gext g b = true) ∧
        (ob = none → big g = false ∧ ∀ b ∈ greedyGo big acc l, gext g b = false) := by
  intro l
  induction l with
  | nil =>
    intro acc cur _ _ _ _ _ g ob hmem
    simp [scan] at hmem
  | cons g0 l ih =>
    intro acc cur hp hlt hcur hdead hn g ob hmem
    have hp' := List.pairwise_cons.1 hp
    have hg0 : g0 ∈ g0 :: l := List.mem_cons_self
    have hlt' : ∀ h ∈ acc, ∀ g' ∈ l, keyLt h g' :=
      fun h hh g' hg' => hlt h hh g' (List.mem_cons_of_mem _ hg')
    simp only [scan, List.mem_cons, Prod.mk.injEq] at hmem
    by_cases hatt : ∃ a, cur = some a ∧ gext g0 a = true
    · -- attach
      obtain ⟨a, rfl, hga⟩ := hatt
      have haacc : a ∈ acc := hcur a rfl
      rw [step_attach big hga] at hmem
      have hall : (acc.all fun h => !gext g0 h) = false := by
        rw [List.all_eq_false]
        exact ⟨a, haacc, by simp [hga]⟩
      have hgo : greedyGo big acc (g0 :: l) = greedyGo big acc l := by
        simp [greedyGo, hall]
      rw [hgo]
      rcases hmem with ⟨hg, hob⟩ | hmem
      · rw [hg, hob]
        refine ⟨hg0, ?_, ?_⟩
        · intro b hb
          cases hb
          exact ⟨(greedyGo_spec big l acc hp'.2 hlt' hn).2.1 a haacc, hga⟩
        · intro h; cases h
      · obtain ⟨r1, r2, r3⟩ := ih acc (some a) hp'.2 hlt' hcur
            (fun h hh g' hg' he => hdead h hh g' (List.mem_cons_of_mem _ hg') he) hn g ob hmem
        exact ⟨List.mem_cons_of_mem _ r1, r2, r3⟩
    · -- pop
      have hno : ∀ h ∈ acc, gext g0 h = false := by
        intro h hh
        cases he : gext g0 h with
        | false => rfl
        | true => exact absurd ⟨h, hdead h hh g0 hg0 he, he⟩ hatt
      have hstep : step big cur g0 = if big g0 then some g0 else none := by
        apply step_other
        intro a ha
        cases he : gext g0 a with
        | false => rfl
        | true => exact absurd ⟨a, ha, he⟩ hatt
      rw [hstep] at hmem
      have hdeadF : ∀ h ∈ acc, ∀ g' ∈ l, gext g' h = true → False := by
        intro h hh g' hg' he
        have := gext_of_between (hlt h hh g0 hg0) (hp'.1 g' hg') he
        rw [hno h hh] at this
        exact Bool.false_ne_true this
      cases hbig : big g0 with
      | true =>
        simp only [hbig, ↓reduceIte] at hmem
        have hall : (acc.all fun h => !gext g0 h) = true := by
          rw [List.all_eq_true]
          intro h hh
          simp [hno h hh]
        have hgo : greedyGo big acc (g0 :: l) = greedyGo big (acc ++ [g0]) l := by
          simp [greedyGo, hbig, hall]
        rw [hgo]
        obtain ⟨hlt2, hn2⟩ := step_inv hlt hp'.1 hn
          (fun h hh he => by rw [hno h hh] at he; exact absurd he Bool.false_ne_true)
        rcases hmem with ⟨hg, hob⟩ | hmem
        · rw [hg, hob]
          refine ⟨hg0, ?_, ?_⟩
          · intro b hb
            cases hb
            exact ⟨(greedyGo_spec big l (acc ++ [g0]) hp'.2 hlt2 hn2).2.1 g0 (by simp),
              gext_refl g0⟩
          · intro h; cases h
        · obtain ⟨r1, r2, r3⟩ := ih (acc ++ [g0]) (some g0) hp'.2 hlt2
              (fun a ha => by cases ha; simp)
              (fun h hh g' hg' he => by
                rcases List.mem_append.1 hh with hh | hh
                · exact (hdeadF h hh g' hg' he).elim
                · simp at hh; rw [hh])
              hn2 g ob hmem
          exact ⟨List.mem_cons_of_mem _ r1, r2, r3⟩
      | false =>
        simp only [hbig, Bool.false_eq_true, ↓reduceIte] at hmem
        have hgo : greedyGo big acc (g0 :: l) = greedyGo big acc l := by
          simp [greedyGo, hbig]
        rw [hgo]
        rcases hmem with ⟨hg, hob⟩ | hmem
        · rw [hg, hob]
          refine ⟨hg0, fun b hb => (by cases hb), fun _ => ⟨hbig, ?_⟩⟩
          intro b hb
          rcases (greedyGo_spec big l acc hp'.2 hlt' hn).2.2 b hb with hb' | ⟨hb', _⟩
          · exact hno b hb'
          · cases he : gext g0 b with
            | false => rfl
            | true =>
              have hk : keyLt g0 b := hp'.1 b hb'
              have hne : g0 ≠ b := by
                intro h
                rw [h] at hk
                exact keyLt_irrefl b hk
              exact absurd hk (keyLt_asymm (keyLt_of_gext he hne))
        · obtain ⟨r1, r2, r3⟩ := ih acc none hp'.2 hlt' (fun a ha => by cases ha)
              (fun h hh g' hg' he => (hdeadF h hh g' hg' he).elim) hn g ob hmem
          exact ⟨List.mem_cons_of_mem _ r1, r2, r3⟩

theorem scan_fst (big : Grp → Bool) :
    ∀ (l : List Grp) (cur : Option Grp), (scan big cur l).map Prod.fst = l
  | [], _ => rfl
  | g :: l, cur => by simp [scan, scan_fst big l]

theorem mem_of_lookup {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ (R : List (α × β)) (k : α) (v : β), R.lookup k = some v → (k, v) ∈ R := by
  intro R
  induction R with
  | nil => intro k v h; simp at h
  | cons ab R ih =>
    intro k v h
    obtain ⟨a, b⟩ := ab
    rw [List.lookup_cons] at h
    cases hk : k == a with
    | true =>
      simp only [hk] at h
      have hka : k = a := eq_of_beq hk
      have hbv : b = v := Option.some.inj h
      rw [hka, hbv]
      exact List.mem_cons_self
    | false =>
      simp only [hk] at h
      exact List.mem_cons_of_mem _ (ih k v h)

theorem lookup_of_mem {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ (R : List (α × β)) (k : α), k ∈ R.map Prod.fst → ∃ v, R.lookup k = some v := by
  intro R
  induction R with
  | nil => intro k h; simp at h
  | cons ab R ih =>
    intro k h
    obtain ⟨a, b⟩ := ab
    rw [List.lookup_cons]
    cases hk : k == a with
    | true => exact ⟨b, rfl⟩
    | false =>
      have hne : k ≠ a := by
        intro h'
        rw [h'] at hk
        simp at hk
      have h2 : k ∈ R.map Prod.fst := by
        rw [List.map_cons, List.mem_cons] at h
        rcases h with h | h
        · exact absurd h hne
        · exact h
      exact ih k h2

/-- If the scan assigns `b` to `g`, then `b` is accepted and `g` extends `b`. -/
theorem acceptor_some (big : Grp → Bool) {gs : List Grp} (hs : gs.Pairwise keyLt)
    {g b : Grp} (h : acceptor big gs g = some b) :
    g ∈ gs ∧ b ∈ greedy big gs ∧ gext g b = true := by
  unfold acceptor at h
  cases hl : (scan big none gs).lookup g with
  | none => simp [hl] at h
  | some ob =>
    simp only [hl] at h
    have hmem := mem_of_lookup _ _ _ hl
    obtain ⟨r1, r2, _⟩ :=
      scan_sim big gs [] none hs (by simp) (by simp) (by simp) (by simp) g ob hmem
    exact ⟨r1, r2 b h⟩

/-- A listed group either has an acceptor, or it is small and extends no accepted group. -/
theorem acceptor_cases (big : Grp → Bool) {gs : List Grp} (hs : gs.Pairwise keyLt)
    {g : Grp} (hg : g ∈ gs) :
    (∃ b, acceptor big gs g = some b ∧ b ∈ greedy big gs ∧ gext g b = true) ∨
    (acceptor big gs g = none ∧ big g = false ∧ ∀ b ∈ greedy big gs, gext g b = false) := by
  obtain ⟨ob, hob⟩ := lookup_of_mem (scan big none gs) g (by rw [scan_fst]; exact hg)
  have hmem := mem_of_lookup _ _ _ hob
  obtain ⟨_, r2, r3⟩ :=
    scan_sim big gs [] none hs (by simp) (by simp) (by simp) (by simp) g ob hmem
  have hacc : acceptor big gs g = ob := by simp [acceptor, hob]
  cases ob with
  | some b => exact Or.inl ⟨b, hacc, r2 b rfl⟩
  | none => exact Or.inr ⟨hacc, r3 rfl⟩

/-- **Specification of the scan**: `g` is assigned to `b` iff `b` is accepted by the greedy
rule and `g` extends `b`. -/
theorem acceptor_eq_some_iff (big : Grp → Bool) {gs : List Grp} (hs : gs.Pairwise keyLt)
    {g b : Grp} (hg : g ∈ gs) :
    acceptor big gs g = some b ↔ b ∈ greedy big gs ∧ gext g b = true := by
  constructor
  · intro h; exact (acceptor_some big hs h).2
  · rintro ⟨hb, he⟩
    rcases acceptor_cases big hs hg with ⟨b', h1, h2, h3⟩ | ⟨_, _, h3⟩
    · rw [h1]
      congr 1
      rcases gext_nested h3 he with h | h
      · exact greedy_nonnested big gs hs _ h2 _ hb h
      · exact (greedy_nonnested big gs hs _ hb _ h2 h).symm
    · rw [h3 b hb] at he
      exact absurd he Bool.false_ne_true

/-- A group is accepted iff the scan assigns it to itself. -/
theorem accepted_iff (big : Grp → Bool) {gs : List Grp} (hs : gs.Pairwise keyLt)
    {g : Grp} (hg : g ∈ gs) : acceptor big gs g = some g ↔ g ∈ greedy big gs := by
  rw [acceptor_eq_some_iff big hs hg]
  exact ⟨fun h => h.1, fun h => ⟨h, gext_refl g⟩⟩

/-- A group is accepted iff it is big and extends no other accepted group (the rule of
step 4 in closed form). -/
theorem accepted_iff_big (big : Grp → Bool) {gs : List Grp} (hs : gs.Pairwise keyLt)
    {g : Grp} (hg : g ∈ gs) :
    g ∈ greedy big gs ↔ big g = true ∧ ∀ b ∈ greedy big gs, gext g b = true → b = g := by
  constructor
  · intro h
    exact ⟨(greedy_sub big gs hs g h).2,
      fun b hb he => (greedy_nonnested big gs hs g h b hb he).symm⟩
  · rintro ⟨hbig, hmin⟩
    rcases acceptor_cases big hs hg with ⟨b, _, h2, h3⟩ | ⟨_, h2, _⟩
    · rw [← hmin b h2 h3]; exact h2
    · rw [hbig] at h2; exact absurd h2 (by decide)

/-! ## The order of two keys in different or equal blocks -/

/-- Keys of two non-nested blocks compare as the blocks do in preorder (no unit hypothesis). -/
theorem sep_blocks {y : ℕ → ℕ} {x z : ℕ} {a b : Grp} (hab : gext a b = false)
    (hba : gext b a = false) (hxa : gext (grp y x) a = true) (hzb : gext (grp y z) b = true) :
    (x < z ∧ keyLt a b) ∨ (z < x ∧ keyLt b a) := by
  obtain ⟨_, hpx⟩ := (gext_grp_iff y x a).1 hxa
  obtain ⟨_, hpz⟩ := (gext_grp_iff y z b).1 hzb
  have la : lalign a.1 x = a.2 <<< a.1 := by simp only [lalign]; rw [hpx]
  have lb : lalign b.1 z = b.2 <<< b.1 := by simp only [lalign]; rw [hpz]
  rcases le_total b.1 a.1 with hle | hle
  · have hne : x >>> a.1 ≠ z >>> a.1 := by
      intro h
      have : gext b a = true := by
        rw [gext_iff]
        refine ⟨hle, ?_⟩
        rw [← hpz, ← shiftRight_add, show b.1 + (a.1 - b.1) = a.1 by omega, ← h, hpx]
      rw [hba] at this
      exact Bool.false_ne_true this
    rcases sep hle hne with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [la, lb] at h2; exact Or.inl ⟨h1, Or.inl h2⟩
    · rw [la, lb] at h2; exact Or.inr ⟨h1, Or.inl h2⟩
  · have hne : z >>> b.1 ≠ x >>> b.1 := by
      intro h
      have : gext a b = true := by
        rw [gext_iff]
        refine ⟨hle, ?_⟩
        rw [← hpx, ← shiftRight_add, show a.1 + (b.1 - a.1) = b.1 by omega, ← h, hpz]
      rw [hab] at this
      exact Bool.false_ne_true this
    rcases sep hle hne with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [la, lb] at h2; exact Or.inr ⟨h1, Or.inl h2⟩
    · rw [la, lb] at h2; exact Or.inl ⟨h1, Or.inl h2⟩

/-! ## The unit model and valid mates -/

/-- Abstract form of (V1)-(V3) of the note (the same structure as in `V64/L6_wild_MATE.lean`). -/
structure UnitModel (S : Finset ℕ) (mu : ℕ) (T : ℕ → ℕ) (U : ℕ → Finset ℕ) : Prop where
  agree : ∀ x ∈ S, ∀ y ∈ U x, y >>> (T x + mu) = x >>> (T x + mu)
  band : ∀ x ∈ S, ∀ y ∈ U x, y ≠ x → T x ≤ (x ^^^ y).log2
  propV : ∀ x ∈ S, ∀ y ∈ S, y >>> (T x + mu) = x >>> (T x + mu) → y ∈ U x
  sameT : ∀ x ∈ S, ∀ y ∈ U x, T y = T x
  sub : ∀ x ∈ S, U x ⊆ S

/-- Every key's candidate is a mate: a key of its scale-1 unit other than itself. -/
def ValidMates (S : Finset ℕ) (U : ℕ → Finset ℕ) (y : ℕ → ℕ) : Prop :=
  ∀ x ∈ S, y x ∈ U x ∧ y x ≠ x

section Model

variable {S : Finset ℕ} {mu : ℕ} {T : ℕ → ℕ} {U : ℕ → Finset ℕ} {y : ℕ → ℕ}

/-- `c(x)` lies in `band_1(x)`: `T ≤ c ≤ T + μ - 1`. -/
theorem c_bounds (hM : UnitModel S mu T U) (hY : ValidMates S U y) {x : ℕ} (hx : x ∈ S) :
    T x ≤ cval y x ∧ cval y x < T x + mu := by
  obtain ⟨hyU, hyx⟩ := hY x hx
  exact ⟨hM.band x hx (y x) hyU hyx,
    log2_lt_of_shr_eq (Ne.symm hyx) (hM.agree x hx (y x) hyU).symm⟩

theorem s_bounds (hM : UnitModel S mu T U) (hY : ValidMates S U y) {x : ℕ} (hx : x ∈ S) :
    T x + 1 ≤ sval y x ∧ sval y x ≤ T x + mu := by
  have := c_bounds hM hY hx
  unfold sval; omega

/-- Keys whose group extends the group of `x0` lie in the unit of `x0` and share all its
positions above `band_1`. -/
theorem block_in_unit (hM : UnitModel S mu T U) (hY : ValidMates S U y) {x0 z : ℕ}
    (hx0 : x0 ∈ S) (hz : z ∈ S) (he : gext (grp y z) (grp y x0) = true) :
    z ∈ U x0 ∧ z >>> (T x0 + mu) = x0 >>> (T x0 + mu) := by
  obtain ⟨_, hp⟩ := (gext_grp_iff y z (grp y x0)).1 he
  simp only [grp] at hp
  have h2 := shr_mono_eq (s_bounds hM hY hx0).2 hp
  exact ⟨hM.propV x0 hx0 z hz h2, h2⟩

/-- A group lies inside one unit. -/
theorem group_in_unit (hM : UnitModel S mu T U) (hY : ValidMates S U y) {x z : ℕ}
    (hx : x ∈ S) (hz : z ∈ S) (hg : grp y z = grp y x) : z ∈ U x :=
  (block_in_unit hM hY hx hz (by rw [hg]; exact gext_refl _)).1

/-- **The block of a group, exactly**: the keys whose group extends `grp x0` are the keys of
the unit of `x0` that agree with `x0` on all positions `≥ c(x0) + 1` and whose own cut is not
higher.  By `s_bounds`, `T x0 < c(x0) + 1 ≤ T x0 + μ`, so the shared positions include every
position above `band_1`. -/
theorem mem_block_iff (hM : UnitModel S mu T U) (hY : ValidMates S U y) {x0 z : ℕ}
    (hx0 : x0 ∈ S) (hz : z ∈ S) :
    gext (grp y z) (grp y x0) = true ↔
      z ∈ U x0 ∧ sval y z ≤ sval y x0 ∧ z >>> sval y x0 = x0 >>> sval y x0 := by
  constructor
  · intro he
    have h := (gext_grp_iff y z (grp y x0)).1 he
    exact ⟨(block_in_unit hM hY hx0 hz he).1, h.1, h.2⟩
  · rintro ⟨_, h1, h2⟩
    exact (gext_grp_iff y z (grp y x0)).2 ⟨h1, h2⟩

/-- Inside a block the field below the acceptor's cut orders the keys (and is injective). -/
theorem same_block_lt_iff (hM : UnitModel S mu T U) (hY : ValidMates S U y) {x0 x z : ℕ}
    (hx0 : x0 ∈ S) (hx : x ∈ S) (hz : z ∈ S)
    (hxe : gext (grp y x) (grp y x0) = true) (hze : gext (grp y z) (grp y x0) = true) :
    x < z ↔ field mu (sval y x0) x < field mu (sval y x0) z := by
  by_cases hxz : x = z
  · subst hxz; simp
  obtain ⟨hxU, hxa⟩ := block_in_unit hM hY hx0 hx hxe
  obtain ⟨_, hza⟩ := block_in_unit hM hY hx0 hz hze
  have hT : T x = T x0 := hM.sameT x0 hx0 x hxU
  have hzU : z ∈ U x := by
    apply hM.propV x hx z hz
    rw [hT, hza, hxa]
  have hband := hM.band x hx z hzU (Ne.symm hxz)
  have hb := s_bounds hM hY hx0
  obtain ⟨_, hpx⟩ := (gext_grp_iff y x (grp y x0)).1 hxe
  obtain ⟨_, hpz⟩ := (gext_grp_iff y z (grp y x0)).1 hze
  simp only [grp] at hpx hpz
  have hp : x >>> sval y x0 = z >>> sval y x0 := by rw [hpx, hpz]
  exact field_lt_iff hxz (by omega) (log2_lt_of_shr_eq hxz hp)

/-- **Order of the accepted and attached keys.**  Let `A` be any non-nested family of groups
of keys.  For keys `x`, `z` in the blocks of `a, b ∈ A`: `x < z` iff `a` precedes `b` in
preorder, or `a = b` and the field below `c_a` of `x` is smaller than that of `z`. -/
theorem lt_iff_of_nonnested (hM : UnitModel S mu T U) (hY : ValidMates S U y)
    (A : Grp → Prop) (hA : ∀ a, A a → ∃ x0 ∈ S, grp y x0 = a)
    (hnn : ∀ a b, A a → A b → gext a b = true → a = b)
    {x z : ℕ} {a b : Grp} (hx : x ∈ S) (hz : z ∈ S) (ha : A a) (hb : A b)
    (hxa : gext (grp y x) a = true) (hzb : gext (grp y z) b = true) :
    x < z ↔ keyLt a b ∨ (a = b ∧ field mu a.1 x < field mu b.1 z) := by
  by_cases hab : a = b
  · subst hab
    obtain ⟨x0, hx0, rfl⟩ := hA a ha
    have h := same_block_lt_iff hM hY hx0 hx hz hxa hzb
    constructor
    · intro h'; exact Or.inr ⟨rfl, h.1 h'⟩
    · rintro (h' | ⟨_, h'⟩)
      · exact absurd h' (keyLt_irrefl _)
      · exact h.2 h'
  · have h1 : gext a b = false := by
      cases he : gext a b with
      | false => rfl
      | true => exact absurd (hnn a b ha hb he) hab
    have h2 : gext b a = false := by
      cases he : gext b a with
      | false => rfl
      | true => exact absurd (hnn b a hb ha he).symm hab
    rcases sep_blocks h1 h2 hxa hzb with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact ⟨fun _ => Or.inl h4, fun _ => h3⟩
    · constructor
      · intro h; omega
      · rintro (h | ⟨h, _⟩)
        · exact absurd h (keyLt_asymm h4)
        · exact absurd h hab

/-- Every group of the unit of an exact key `x` (`c(x) = T + μ - 1`) extends the group of `x`. -/
theorem unit_groups_extend_exact (hM : UnitModel S mu T U) (hY : ValidMates S U y)
    (hmu : 1 ≤ mu) {x z : ℕ} (hx : x ∈ S) (hexact : cval y x = T x + mu - 1)
    (hzU : z ∈ U x) : gext (grp y z) (grp y x) = true := by
  have hz : z ∈ S := hM.sub x hx hzU
  rw [gext_grp_iff]
  have hTz := hM.sameT x hx z hzU
  have hbz := s_bounds hM hY hz
  have hsx : sval y x = T x + mu := by unfold sval; omega
  simp only [grp]
  refine ⟨by omega, ?_⟩
  rw [hsx]
  exact hM.agree x hx z hzU

/-- **The block of an exact group is the whole unit**: the keys whose group extends the group
of an exact key `x` are exactly the keys of `U x`, i.e. (by `agree`, `propV`) exactly the keys
that agree with `x` on all positions above `band_1`. -/
theorem exact_block_eq_unit (hM : UnitModel S mu T U) (hY : ValidMates S U y)
    (hmu : 1 ≤ mu) {x z : ℕ} (hx : x ∈ S) (hz : z ∈ S) (hexact : cval y x = T x + mu - 1) :
    gext (grp y z) (grp y x) = true ↔ z ∈ U x :=
  ⟨fun he => (block_in_unit hM hY hx hz he).1,
    fun hzU => unit_groups_extend_exact hM hY hmu hx hexact hzU⟩

/-- The exact group of a unit extends no other group of keys. -/
theorem exact_group_minimal (hM : UnitModel S mu T U) (hY : ValidMates S U y)
    (hmu : 1 ≤ mu) {x z : ℕ} (hx : x ∈ S) (hz : z ∈ S) (hexact : cval y x = T x + mu - 1)
    (he : gext (grp y x) (grp y z) = true) : grp y z = grp y x := by
  obtain ⟨hle, hp⟩ := (gext_grp_iff y x (grp y z)).1 he
  simp only [grp] at hle hp
  have hsx : sval y x = T x + mu := by unfold sval; omega
  have hbz := s_bounds hM hY hz
  have hxU : x ∈ U z := hM.propV z hz x hx (shr_mono_eq hbz.2 hp)
  have hT := hM.sameT z hz x hxU
  have hs : sval y z = sval y x := by omega
  simp only [grp, Prod.mk.injEq]
  refine ⟨hs, ?_⟩
  rw [hs] at hp ⊢
  exact hp.symm

end Model

/-! ## The executable algorithm (steps 1-7) -/

/-- Non-strict preorder comparison of step 3. -/
def gle (g h : Grp) : Bool :=
  decide (g.2 <<< g.1 < h.2 <<< h.1) ||
    (decide (g.2 <<< g.1 = h.2 <<< h.1) && decide (h.1 ≤ g.1))

theorem gle_trans (a b c : Grp) : gle a b = true → gle b c = true → gle a c = true := by
  unfold gle
  generalize a.2 <<< a.1 = A
  generalize b.2 <<< b.1 = B
  generalize c.2 <<< c.1 = C
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  intro h1 h2
  omega

theorem gle_total (a b : Grp) : (gle a b || gle b a) = true := by
  unfold gle
  generalize a.2 <<< a.1 = A
  generalize b.2 <<< b.1 = B
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem keyLt_of_gle {g h : Grp} (hle : gle g h = true) (hne : g ≠ h) : keyLt g h := by
  unfold gle at hle
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hle
  unfold keyLt
  rcases hle with h1 | ⟨h1, h2⟩
  · exact Or.inl h1
  · right
    refine ⟨h1, ?_⟩
    rcases Nat.lt_or_eq_of_le h2 with h3 | h3
    · exact h3
    · exfalso
      apply hne
      rw [h3, shiftLeft_eq, shiftLeft_eq] at h1
      have h4 : g.2 = h.2 := Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) h1
      exact Prod.ext h3.symm h4

/-- Steps 2-3: the distinct groups, in preorder. -/
def groupList (y : ℕ → ℕ) (keys : List ℕ) : List Grp :=
  ((keys.map (grp y)).dedup).mergeSort gle

/-- "The group has at least two keys". -/
def bigIn (y : ℕ → ℕ) (keys : List ℕ) (g : Grp) : Bool :=
  decide (2 ≤ keys.countP (fun x => grp y x == g))

/-- Step 4 for a key: the accepted group whose block contains `x` (`none`: `x ∈ REST`). -/
def keyAcc (y : ℕ → ℕ) (keys : List ℕ) (x : ℕ) : Option Grp :=
  acceptor (bigIn y keys) (groupList y keys) (grp y x)

/-- Step 5: the radix-sort key `(rank of α, field below c_α)` of an accepted or attached key. -/
def skey (mu : ℕ) (y : ℕ → ℕ) (keys : List ℕ) (x : ℕ) : ℕ × ℕ :=
  match keyAcc y keys x with
  | some a => ((groupList y keys).idxOf a, field mu a.1 x)
  | none => (0, 0)

/-- Lexicographic comparison of radix-sort keys. -/
def kle (u v : ℕ × ℕ) : Bool :=
  decide (u.1 < v.1) || (decide (u.1 = v.1) && decide (u.2 ≤ v.2))

/-- Comparison of keys (steps 6, 7). -/
def natLe (a b : ℕ) : Bool := decide (a ≤ b)

/-- Step 5: the accepted and attached keys, sorted by `(rank of α, field)`. -/
def accSorted (mu : ℕ) (y : ℕ → ℕ) (keys : List ℕ) : List ℕ :=
  (keys.filter (fun x => (keyAcc y keys x).isSome)).mergeSort
    (fun x z => kle (skey mu y keys x) (skey mu y keys z))

/-- Step 6: REST, comparison-sorted. -/
def restSorted (y : ℕ → ℕ) (keys : List ℕ) : List ℕ :=
  (keys.filter (fun x => !(keyAcc y keys x).isSome)).mergeSort natLe

/-- Steps 1-6 of MATE-1. -/
def steps16 (mu : ℕ) (y : ℕ → ℕ) (keys : List ℕ) : List ℕ :=
  List.merge (accSorted mu y keys) (restSorted y keys) natLe

/-- Algorithm MATE-1 with the check of step 7 and a fallback sort. -/
def mate1 (mu : ℕ) (y : ℕ → ℕ) (keys : List ℕ) : List ℕ :=
  if (steps16 mu y keys).Pairwise (· < ·) then steps16 mu y keys else keys.mergeSort natLe

theorem natLe_trans (a b c : ℕ) : natLe a b = true → natLe b c = true → natLe a c = true := by
  unfold natLe
  simp only [decide_eq_true_eq]
  omega

theorem natLe_total (a b : ℕ) : (natLe a b || natLe b a) = true := by
  unfold natLe
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  omega

theorem kle_trans (a b c : ℕ × ℕ) : kle a b = true → kle b c = true → kle a c = true := by
  unfold kle
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem kle_total (a b : ℕ × ℕ) : (kle a b || kle b a) = true := by
  unfold kle
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  omega

/-! ### Any candidates: steps 1-6 permute the input and the check is sound -/

/-- Steps 1-6 output a permutation of the input, for every candidate function. -/
theorem steps16_perm (mu : ℕ) (y : ℕ → ℕ) (keys : List ℕ) :
    (steps16 mu y keys).Perm keys := by
  unfold steps16 accSorted restSorted
  refine (List.merge_perm_append natLe).trans ?_
  refine ((List.mergeSort_perm _ _).append (List.mergeSort_perm _ _)).trans ?_
  exact List.filter_append_perm _ _

theorem sort_pairwise (keys : List ℕ) : (keys.mergeSort natLe).Pairwise (· ≤ ·) := by
  have h := List.pairwise_mergeSort natLe_trans natLe_total keys
  exact h.imp (fun {a b} hab => by simpa [natLe] using hab)

/-- **Soundness of the check (step 7).**  A strictly increasing permutation of the input is the
sorted list.  Together with `steps16_perm`: whenever the check passes, the order produced by
steps 1-6 is the sorted order, whatever the candidates were. -/
theorem check_sound {out keys : List ℕ} (hperm : out.Perm keys)
    (hsorted : out.Pairwise (· < ·)) : out = keys.mergeSort natLe := by
  have h1 : out.Pairwise (· ≤ ·) := hsorted.imp (fun {a b} hab => Nat.le_of_lt hab)
  exact List.Perm.eq_of_pairwise (le := fun a b => a ≤ b)
    (fun a b _ _ h1 h2 => Nat.le_antisymm h1 h2) h1 (sort_pairwise keys)
    (hperm.trans (List.mergeSort_perm keys natLe).symm)

/-- **Theorem MATE-1 (a), second sentence: correct for every candidate assignment.**  For every
key list, every `mu` and every candidate function (no hypothesis), MATE-1 with the check of
step 7 returns the sorted list. -/
theorem mate1_eq_sort (mu : ℕ) (y : ℕ → ℕ) (keys : List ℕ) :
    mate1 mu y keys = keys.mergeSort natLe := by
  unfold mate1
  split
  · rename_i h
    exact check_sound (steps16_perm mu y keys) h
  · rfl

/-- The output of MATE-1 is a non-decreasing permutation of the input; it is strictly
increasing when the keys are distinct. -/
theorem mate1_correct (mu : ℕ) (y : ℕ → ℕ) (keys : List ℕ) :
    (mate1 mu y keys).Perm keys ∧ (mate1 mu y keys).Pairwise (· ≤ ·) ∧
      (keys.Nodup → (mate1 mu y keys).Pairwise (· < ·)) := by
  rw [mate1_eq_sort]
  have hperm := List.mergeSort_perm keys natLe
  refine ⟨hperm, sort_pairwise keys, fun hnd => ?_⟩
  have hnd' : (keys.mergeSort natLe).Nodup := hperm.nodup_iff.2 hnd
  exact ((sort_pairwise keys).and hnd').imp
    (fun {a b} h => Nat.lt_of_le_of_ne h.1 h.2)

/-! ### Valid mates: steps 1-6 already sort -/

theorem mem_groupList (y : ℕ → ℕ) (keys : List ℕ) (g : Grp) :
    g ∈ groupList y keys ↔ ∃ x ∈ keys, grp y x = g := by
  simp [groupList]

/-- The group list is strictly increasing in preorder. -/
theorem groupList_pairwise (y : ℕ → ℕ) (keys : List ℕ) :
    (groupList y keys).Pairwise keyLt := by
  have h1 : (groupList y keys).Pairwise (fun a b => gle a b = true) :=
    List.pairwise_mergeSort gle_trans gle_total _
  have h2 : (groupList y keys).Nodup :=
    (List.mergeSort_perm _ _).nodup_iff.2 (List.nodup_dedup _)
  exact (h1.and h2).imp (fun {a b} h => keyLt_of_gle h.1 h.2)

theorem idxOf_lt_imp {gs : List Grp} (hs : gs.Pairwise keyLt) {a b : Grp} (ha : a ∈ gs)
    (hb : b ∈ gs) (h : gs.idxOf a < gs.idxOf b) : keyLt a b := by
  have ha' := List.idxOf_lt_length_of_mem ha
  have hb' := List.idxOf_lt_length_of_mem hb
  have := List.pairwise_iff_getElem.1 hs _ _ ha' hb' h
  rwa [List.getElem_idxOf ha', List.getElem_idxOf hb'] at this

/-- The key of step 4 for a key of the list: its acceptor is accepted and its group extends
the acceptor. -/
theorem keyAcc_spec (y : ℕ → ℕ) (keys : List ℕ) {x : ℕ} {a : Grp}
    (h : keyAcc y keys x = some a) :
    a ∈ greedy (bigIn y keys) (groupList y keys) ∧ gext (grp y x) a = true :=
  (acceptor_some _ (groupList_pairwise y keys) h).2

section Concrete

variable {keys : List ℕ} {mu : ℕ} {T : ℕ → ℕ} {U : ℕ → Finset ℕ} {y : ℕ → ℕ}

/-- The order of the accepted and attached keys, for the concrete scan. -/
theorem covered_order (hM : UnitModel keys.toFinset mu T U)
    (hY : ValidMates keys.toFinset U y) {x z : ℕ} {a b : Grp} (hx : x ∈ keys) (hz : z ∈ keys)
    (hxa : keyAcc y keys x = some a) (hzb : keyAcc y keys z = some b) :
    x < z ↔ keyLt a b ∨ (a = b ∧ field mu a.1 x < field mu b.1 z) := by
  have hs := groupList_pairwise y keys
  obtain ⟨ha, hxe⟩ := keyAcc_spec y keys hxa
  obtain ⟨hb, hze⟩ := keyAcc_spec y keys hzb
  refine lt_iff_of_nonnested hM hY (fun g => g ∈ greedy (bigIn y keys) (groupList y keys))
    ?_ ?_ (List.mem_toFinset.2 hx) (List.mem_toFinset.2 hz) ha hb hxe hze
  · intro g hg
    obtain ⟨x0, hx0, hgx⟩ := (mem_groupList y keys g).1 (greedy_sub _ _ hs g hg).1
    exact ⟨x0, List.mem_toFinset.2 hx0, hgx⟩
  · intro g h hg hh he
    exact greedy_nonnested _ _ hs g hg h hh he

/-- Radix-sort keys in non-decreasing order force the keys into non-decreasing order. -/
theorem le_of_kle (hM : UnitModel keys.toFinset mu T U)
    (hY : ValidMates keys.toFinset U y) {x z : ℕ} (hx : x ∈ keys) (hz : z ∈ keys)
    (hxc : (keyAcc y keys x).isSome = true) (hzc : (keyAcc y keys z).isSome = true)
    (h : kle (skey mu y keys x) (skey mu y keys z) = true) : x ≤ z := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 hxc
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hzc
  have hs := groupList_pairwise y keys
  have hags := (greedy_sub _ _ hs a (keyAcc_spec y keys ha).1).1
  have hbgs := (greedy_sub _ _ hs b (keyAcc_spec y keys hb).1).1
  simp only [skey, ha, hb, kle, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨h1, h2⟩
  · exact Nat.le_of_lt ((covered_order hM hY hx hz ha hb).2 (Or.inl (idxOf_lt_imp hs hags hbgs h)))
  · have hab : a = b := (List.idxOf_inj hags).1 h1
    subst hab
    by_contra hlt
    have hzx : z < x := by omega
    rcases (covered_order hM hY hz hx hb ha).1 hzx with h3 | ⟨_, h3⟩
    · exact keyLt_irrefl _ h3
    · omega

/-- **Theorem MATE-1 (a), first sentence.**  On a set of distinct keys satisfying the unit
hypotheses, for every assignment of mates, steps 1-6 output the keys in strictly increasing
order (so, with `steps16_perm`, the sorted order). -/
theorem steps16_sorted (hnd : keys.Nodup) (hM : UnitModel keys.toFinset mu T U)
    (hY : ValidMates keys.toFinset U y) : (steps16 mu y keys).Pairwise (· < ·) := by
  have hacc : (accSorted mu y keys).Pairwise (fun a b => natLe a b = true) := by
    have h := List.pairwise_mergeSort
      (le := fun x z => kle (skey mu y keys x) (skey mu y keys z))
      (fun a b c => kle_trans _ _ _) (fun a b => kle_total _ _)
      (keys.filter (fun x => (keyAcc y keys x).isSome))
    refine List.Pairwise.imp_of_mem ?_ h
    intro a b ha hb hab
    have ha' := List.mem_filter.1 (List.mem_mergeSort.1 ha)
    have hb' := List.mem_filter.1 (List.mem_mergeSort.1 hb)
    have := le_of_kle hM hY ha'.1 hb'.1 ha'.2 hb'.2 hab
    simpa [natLe] using this
  have hrest : (restSorted y keys).Pairwise (fun a b => natLe a b = true) :=
    List.pairwise_mergeSort natLe_trans natLe_total _
  have hle : (steps16 mu y keys).Pairwise (fun a b => natLe a b = true) :=
    List.pairwise_merge natLe_trans natLe_total _ _ hacc hrest
  have hnd' : (steps16 mu y keys).Nodup := (steps16_perm mu y keys).nodup_iff.2 hnd
  refine (hle.and hnd').imp (fun {a b} h => ?_)
  have h1 : a ≤ b := by simpa [natLe] using h.1
  exact Nat.lt_of_le_of_ne h1 h.2

/-- With valid mates the check of step 7 never fires: MATE-1 returns the output of steps 1-6. -/
theorem mate1_eq_steps16 (hnd : keys.Nodup) (hM : UnitModel keys.toFinset mu T U)
    (hY : ValidMates keys.toFinset U y) : mate1 mu y keys = steps16 mu y keys := by
  simp only [mate1, steps16_sorted hnd hM hY, ite_true]

/-- **The accepted blocks, exactly.**  If the group of `x0` is accepted, a key `z` lies in its
block (its own group or an attached one) iff `z` is a key of the unit of `x0` that agrees with
`x0` on all positions `≥ c(x0) + 1` and whose own cut is not higher.  (`T x0 < c(x0) + 1 ≤
T x0 + μ` by `s_bounds`, so the shared positions include every position above `band_1`.) -/
theorem block_characterization (hM : UnitModel keys.toFinset mu T U)
    (hY : ValidMates keys.toFinset U y) {x0 z : ℕ} (hx0 : x0 ∈ keys) (hz : z ∈ keys)
    (hacc : keyAcc y keys x0 = some (grp y x0)) :
    keyAcc y keys z = some (grp y x0) ↔
      z ∈ U x0 ∧ sval y z ≤ sval y x0 ∧ z >>> sval y x0 = x0 >>> sval y x0 := by
  have hs := groupList_pairwise y keys
  have hzg : grp y z ∈ groupList y keys := (mem_groupList y keys _).2 ⟨z, hz, rfl⟩
  have hgr := (keyAcc_spec y keys hacc).1
  rw [← mem_block_iff hM hY (List.mem_toFinset.2 hx0) (List.mem_toFinset.2 hz)]
  unfold keyAcc
  rw [acceptor_eq_some_iff _ hs hzg]
  exact ⟨fun h => h.2, fun h => ⟨hgr, h⟩⟩

/-- **An exact group with two keys swallows its unit** (deterministic part of the REST bound in
(b)): if `x` is exact (`c(x) = T + μ - 1`) and its group has at least two keys, then the group
is accepted and every key of the unit of `x` lies in its block; no key of the unit is in REST. -/
theorem exact_unit_one_block (hM : UnitModel keys.toFinset mu T U)
    (hY : ValidMates keys.toFinset U y) (hmu : 1 ≤ mu) {x : ℕ} (hx : x ∈ keys)
    (hexact : cval y x = T x + mu - 1) (hbig : bigIn y keys (grp y x) = true) :
    ∀ z ∈ U x, keyAcc y keys z = some (grp y x) := by
  have hs := groupList_pairwise y keys
  have hxS := List.mem_toFinset.2 hx
  have hxg : grp y x ∈ groupList y keys := (mem_groupList y keys _).2 ⟨x, hx, rfl⟩
  have hgr : grp y x ∈ greedy (bigIn y keys) (groupList y keys) := by
    rw [accepted_iff_big _ hs hxg]
    refine ⟨hbig, fun b hb he => ?_⟩
    obtain ⟨z, hz, rfl⟩ := (mem_groupList y keys b).1 (greedy_sub _ _ hs b hb).1
    exact exact_group_minimal hM hY hmu hxS (List.mem_toFinset.2 hz) hexact he
  intro z hzU
  have hzS : z ∈ keys.toFinset := hM.sub x hxS hzU
  have hzg : grp y z ∈ groupList y keys :=
    (mem_groupList y keys _).2 ⟨z, List.mem_toFinset.1 hzS, rfl⟩
  unfold keyAcc
  rw [acceptor_eq_some_iff _ hs hzg]
  exact ⟨hgr, unit_groups_extend_exact hM hY hmu hxS hexact hzU⟩

end Concrete

/-! ### Sanity checks of the executable model (evaluated by `#guard`, not part of any proof) -/

-- Two units `{2,3}`, `{4,5}` with `mu = 1`, valid mates: steps 1-6 sort.
#guard steps16 1 (fun x => x ^^^ 1) [5, 2, 4, 3] == [2, 3, 4, 5]
-- Wrong candidates: steps 1-6 give a wrong order, the check of step 7 repairs it.
#guard steps16 1 (fun _ => 0) [5, 2, 4, 3] == [2, 3, 5, 4]
#guard mate1 1 (fun _ => 0) [5, 2, 4, 3] == [2, 3, 4, 5]

/-- One unit (`mu = 3`, `T = 0`) with valid mates `0 ↦ 2, 1 ↦ 2, 2 ↦ 6, 6 ↦ 7, 7 ↦ 6`. -/
def exY (x : ℕ) : ℕ := if x = 0 then 2 else if x = 1 then 2 else if x = 2 then 6
  else if x = 6 then 7 else 6

-- The group of `0, 1` (cut 2, prefix 0) is accepted.  Key `2` carries the same prefix but its own
-- cut is higher (3), so it is not in that block: it goes to REST.  This is why
-- `block_characterization` has the condition `sval y z ≤ sval y x0`.
#guard keyAcc exY [0, 1, 2, 6, 7] 0 == some (2, 0)
#guard keyAcc exY [0, 1, 2, 6, 7] 1 == some (2, 0)
#guard keyAcc exY [0, 1, 2, 6, 7] 2 == none
#guard keyAcc exY [0, 1, 2, 6, 7] 6 == some (1, 3)
#guard steps16 3 exY [7, 2, 0, 6, 1] == [0, 1, 2, 6, 7]

end V64B.Mate1

#print axioms V64B.Mate1.mate1_eq_sort
#print axioms V64B.Mate1.mate1_correct
#print axioms V64B.Mate1.check_sound
#print axioms V64B.Mate1.steps16_perm
#print axioms V64B.Mate1.steps16_sorted
#print axioms V64B.Mate1.mate1_eq_steps16
#print axioms V64B.Mate1.lt_iff_of_nonnested
#print axioms V64B.Mate1.block_characterization
#print axioms V64B.Mate1.mem_block_iff
#print axioms V64B.Mate1.exact_block_eq_unit
#print axioms V64B.Mate1.exact_unit_one_block
#print axioms V64B.Mate1.c_bounds
#print axioms V64B.Mate1.group_in_unit
#print axioms V64B.Mate1.scan_sim
#print axioms V64B.Mate1.acceptor_eq_some_iff
#print axioms V64B.Mate1.accepted_iff_big
#print axioms V64B.Mate1.greedy_nonnested
#print axioms V64B.Mate1.gext_of_between
