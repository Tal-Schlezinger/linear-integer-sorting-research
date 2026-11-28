import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Image
import Mathlib.Data.Nat.Log
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Lemma SEG and the halving recursion (invariant G)
(v64 `explorer_notes/wild.md` §5.1; skeptic correction in `v64_rsuh_t_report.md` §3.8 and §8)

Universe: `W`-bit words as natural numbers. `pfx W l x = x / 2 ^ (W - l)` is the `l`-prefix of
`x` (its top `l` bits). `Shared K W l x` says that another key of `K` has the same `l`-prefix as
`x`. `u K W x` is the least `l` with `¬ Shared K W l x` (the distinguishing-prefix length).
A segment is a pair `J = (a, b)` (depths `[a, b)`); the item `(J, x)` is `Alive` if the
`a`-prefix of `x` is shared and `Private` if the `b`-prefix of `x` is not shared.
`IsSegmentation W S`: every depth `d < W` lies in exactly one segment of `S` (this is weaker than
"partition of `[0, W)` into consecutive segments", so the theorems are stronger;
`isSegmentation_of_cuts` shows that every list of consecutive segments is a segmentation).

WHAT IS PROVED
* Lemma SEG: `lemma_SEG` (for `n ≥ 2` distinct `W`-bit keys and every segmentation, every key
  has exactly one segment whose item is alive and private), `card_items` (exactly `n` alive
  private items), `value_injOn` / `card_values` (their values, as (length, prefix) pairs, are
  `n` distinct values; this is the reading the skeptic asked for).
  Supporting facts: `shared_iff_lt_u` (monotonicity: alive iff `a < u(x)`, private iff
  `b ≥ u(x)`), `u_pos`, `u_le`.
* The halving recursion, corrected: `mat K b0 D t i` is the deduplicated set of values (as
  `b`-prefixes) that the plain halving recursion materialises in the `i`-th dyadic segment of
  depth `t` (`W = b0 * 2 ^ D`, segment length `b0 * 2 ^ (D - t)`): the root holds the keys, a
  high half holds the deduplicated truncations of its parent's values, a low half holds the
  parent's values whose group (same high-half value) is not a singleton.
  - `invariant_G`: the skeptic's invariant G.
  - `private_alive_materialised`: every private alive item of every dyadic depth is materialised.
  - `card_le_level`: every depth `t ≤ D` holds at least `n` items (no hypothesis on `K`).
  - `SEG_rec`, `SEG_rec_log`, `SEG_rec_with_root`: at least `n * D = n * log2(W / b0)` items are
    created over the depths `1..D` (`n * (D + 1)` with the root).
  - `mat_subset_alive`: materialised items are alive items (the recursion materialises a SUBSET
    of the alive items), and `alive_not_materialised`: the skeptic's counterexample
    `K = {0000, 0001}` showing that the subset is proper, i.e. the note's claim "materialises
    exactly the alive items" is false.

NOT FORMALIZED: the cost model (items only, not word-RAM time), the RSUH-T instantiation
(`b0 = lambda`, `Theta(n L)`), iterative tail-trimming with DSC or MASKHASH and the
Kirkpatrick-Reisch min-removal variant (both are only sketches in the note).
-/

namespace V64B.Seg

open Finset

/-! ## Prefixes -/

/-- The `l`-prefix (top `l` bits) of the `W`-bit word `x`. -/
def pfx (W l x : ℕ) : ℕ := x / 2 ^ (W - l)

theorem pfx_full (W x : ℕ) : pfx W W x = x := by simp [pfx]

theorem pfx_zero {W x : ℕ} (hx : x < 2 ^ W) : pfx W 0 x = 0 := by
  simp [pfx, Nat.div_eq_of_lt hx]

/-- Truncating the `m`-prefix by `m - l` bits gives the `l`-prefix. -/
theorem pfx_div {W l m : ℕ} (x : ℕ) (hlm : l ≤ m) (hm : m ≤ W) :
    pfx W m x / 2 ^ (m - l) = pfx W l x := by
  unfold pfx
  rw [Nat.div_div_eq_div_mul, ← pow_add]
  congr 2
  omega

/-- Sharing a longer prefix implies sharing every shorter one. -/
theorem pfx_mono {W l m x z : ℕ} (hlm : l ≤ m) (h : pfx W m z = pfx W m x) :
    pfx W l z = pfx W l x := by
  have key : ∀ y, pfx W l y = pfx W m y / 2 ^ ((W - l) - (W - m)) := by
    intro y
    unfold pfx
    rw [Nat.div_div_eq_div_mul, ← pow_add]
    congr 2
    omega
  rw [key, key, h]

/-! ## Shared prefixes and the distinguishing length `u` -/

/-- Another key of `K` has the same `l`-prefix as `x`. -/
def Shared (K : Finset ℕ) (W l x : ℕ) : Prop := ∃ z ∈ K, z ≠ x ∧ pfx W l z = pfx W l x

instance (K : Finset ℕ) (W l x : ℕ) : Decidable (Shared K W l x) := by
  unfold Shared; infer_instance

theorem Shared.mono {K : Finset ℕ} {W l m x : ℕ} (hlm : l ≤ m) (h : Shared K W m x) :
    Shared K W l x := by
  obtain ⟨z, hz, hne, he⟩ := h
  exact ⟨z, hz, hne, pfx_mono hlm he⟩

theorem not_shared_full (K : Finset ℕ) (W x : ℕ) : ¬ Shared K W W x := by
  rintro ⟨z, -, hne, he⟩
  rw [pfx_full, pfx_full] at he
  exact hne he

theorem shared_zero {K : Finset ℕ} {W x : ℕ} (hK : ∀ y ∈ K, y < 2 ^ W) (h2 : 2 ≤ K.card)
    (hx : x ∈ K) : Shared K W 0 x := by
  have h1 : 1 < K.card := h2
  obtain ⟨z, hz, hne⟩ := Finset.exists_mem_ne h1 x
  exact ⟨z, hz, hne, by rw [pfx_zero (hK z hz), pfx_zero (hK x hx)]⟩

/-- `u(x)`: the least `l` such that no other key of `K` has the same `l`-prefix as `x`. -/
def u (K : Finset ℕ) (W x : ℕ) : ℕ :=
  Nat.find (⟨W, not_shared_full K W x⟩ : ∃ l, ¬ Shared K W l x)

theorem u_le {K : Finset ℕ} {W x : ℕ} : u K W x ≤ W :=
  Nat.find_min' _ (not_shared_full K W x)

theorem not_shared_u {K : Finset ℕ} {W x : ℕ} : ¬ Shared K W (u K W x) x :=
  Nat.find_spec (⟨W, not_shared_full K W x⟩ : ∃ l, ¬ Shared K W l x)

/-- Monotonicity in the form used by the note: the `l`-prefix is shared iff `l < u(x)`. -/
theorem shared_iff_lt_u {K : Finset ℕ} {W l x : ℕ} : Shared K W l x ↔ l < u K W x := by
  constructor
  · intro h
    by_contra hc
    exact not_shared_u (h.mono (not_lt.mp hc))
  · intro h
    by_contra hc
    exact Nat.find_min (⟨W, not_shared_full K W x⟩ : ∃ l, ¬ Shared K W l x) h hc

theorem u_pos {K : Finset ℕ} {W x : ℕ} (hK : ∀ y ∈ K, y < 2 ^ W) (h2 : 2 ≤ K.card)
    (hx : x ∈ K) : 1 ≤ u K W x :=
  shared_iff_lt_u.mp (shared_zero hK h2 hx)

/-! ## Segmentations and Lemma SEG -/

/-- Every depth `d < W` lies in exactly one segment `[J.1, J.2)` of `S`. -/
def IsSegmentation (W : ℕ) (S : Finset (ℕ × ℕ)) : Prop :=
  ∀ d, d < W → ∃! J, J ∈ S ∧ J.1 ≤ d ∧ d < J.2

/-- The item `(J, x)` is alive: the `a`-prefix of `x` is shared (`J = [a, b)`). -/
def Alive (K : Finset ℕ) (W : ℕ) (J : ℕ × ℕ) (x : ℕ) : Prop := Shared K W J.1 x

/-- The item `(J, x)` is private: the `b`-prefix of `x` is not shared (`J = [a, b)`). -/
def Private (K : Finset ℕ) (W : ℕ) (J : ℕ × ℕ) (x : ℕ) : Prop := ¬ Shared K W J.2 x

instance (K : Finset ℕ) (W : ℕ) (J : ℕ × ℕ) (x : ℕ) : Decidable (Alive K W J x) := by
  unfold Alive; infer_instance

instance (K : Finset ℕ) (W : ℕ) (J : ℕ × ℕ) (x : ℕ) : Decidable (Private K W J x) := by
  unfold Private; infer_instance

theorem alive_private_iff {K : Finset ℕ} {W x : ℕ} {J : ℕ × ℕ} (h1 : 1 ≤ u K W x) :
    Alive K W J x ∧ Private K W J x ↔ J.1 ≤ u K W x - 1 ∧ u K W x - 1 < J.2 := by
  unfold Alive Private
  rw [shared_iff_lt_u, shared_iff_lt_u]
  omega

/-- **Lemma SEG.** For `n ≥ 2` distinct `W`-bit keys, every segmentation and every key `x`,
exactly one segment `J` has `(J, x)` alive and private. -/
theorem lemma_SEG {K : Finset ℕ} {W x : ℕ} {S : Finset (ℕ × ℕ)} (hK : ∀ y ∈ K, y < 2 ^ W)
    (h2 : 2 ≤ K.card) (hS : IsSegmentation W S) (hx : x ∈ K) :
    ∃! J, J ∈ S ∧ Alive K W J x ∧ Private K W J x := by
  have h1 := u_pos hK h2 hx
  have hd : u K W x - 1 < W := by
    have := u_le (K := K) (W := W) (x := x)
    omega
  obtain ⟨J, hJ, huniq⟩ := hS _ hd
  refine ⟨J, ⟨hJ.1, (alive_private_iff h1).mpr hJ.2⟩, ?_⟩
  rintro J' ⟨hJ', hap⟩
  exact huniq J' ⟨hJ', (alive_private_iff h1).mp hap⟩

/-- The alive private items `(J, x)` of a segmentation. -/
def items (K : Finset ℕ) (W : ℕ) (S : Finset (ℕ × ℕ)) : Finset ((ℕ × ℕ) × ℕ) :=
  (S ×ˢ K).filter (fun p => Alive K W p.1 p.2 ∧ Private K W p.1 p.2)

theorem mem_items {K : Finset ℕ} {W : ℕ} {S : Finset (ℕ × ℕ)} {p : (ℕ × ℕ) × ℕ} :
    p ∈ items K W S ↔ (p.1 ∈ S ∧ p.2 ∈ K) ∧ Alive K W p.1 p.2 ∧ Private K W p.1 p.2 := by
  simp only [items, mem_filter, mem_product]

theorem items_ext {K : Finset ℕ} {W : ℕ} {S : Finset (ℕ × ℕ)} (hK : ∀ y ∈ K, y < 2 ^ W)
    (h2 : 2 ≤ K.card) (hS : IsSegmentation W S) {p q : (ℕ × ℕ) × ℕ} (hp : p ∈ items K W S)
    (hq : q ∈ items K W S) (hpq : p.2 = q.2) : p = q := by
  rw [mem_items] at hp hq
  obtain ⟨J, -, huniq⟩ := lemma_SEG hK h2 hS hp.1.2
  have e1 := huniq p.1 ⟨hp.1.1, hp.2⟩
  have e2 := huniq q.1 ⟨hq.1.1, by rw [hpq]; exact hq.2⟩
  exact Prod.ext (e1.trans e2.symm) hpq

/-- **Lemma SEG, count.** Every segmentation has exactly `n` alive private items. -/
theorem card_items {K : Finset ℕ} {W : ℕ} {S : Finset (ℕ × ℕ)} (hK : ∀ y ∈ K, y < 2 ^ W)
    (h2 : 2 ≤ K.card) (hS : IsSegmentation W S) : (items K W S).card = K.card := by
  apply Finset.card_bij (fun p _ => p.2)
  · intro p hp
    exact (mem_items.mp hp).1.2
  · intro p hp q hq hpq
    exact items_ext hK h2 hS hp hq hpq
  · intro x hx
    obtain ⟨J, ⟨hJ, hap⟩, -⟩ := lemma_SEG hK h2 hS hx
    exact ⟨(J, x), mem_items.mpr ⟨⟨hJ, hx⟩, hap⟩, rfl⟩

/-- The value of an item: the `b`-prefix of `x` as a bit string, i.e. (length, prefix). -/
def value (W : ℕ) (p : (ℕ × ℕ) × ℕ) : ℕ × ℕ := (p.1.2, pfx W p.1.2 p.2)

/-- **Lemma SEG, values.** Alive private items of different keys have different values. -/
theorem value_injOn {K : Finset ℕ} {W : ℕ} {S : Finset (ℕ × ℕ)} (hK : ∀ y ∈ K, y < 2 ^ W)
    (h2 : 2 ≤ K.card) (hS : IsSegmentation W S) :
    Set.InjOn (value W) (items K W S : Set ((ℕ × ℕ) × ℕ)) := by
  intro p hp q hq hv
  have hp' := mem_items.mp (mem_coe.mp hp)
  have hq' := mem_items.mp (mem_coe.mp hq)
  simp only [value, Prod.mk.injEq] at hv
  obtain ⟨hb, hv⟩ := hv
  have hx : p.2 = q.2 := by
    by_contra hne
    apply hp'.2.2
    exact ⟨q.2, hq'.1.2, fun h => hne h.symm, by rw [hv, hb]⟩
  exact items_ext hK h2 hS (mem_coe.mp hp) (mem_coe.mp hq) hx

/-- The alive private items of a segmentation have exactly `n` distinct values. -/
theorem card_values {K : Finset ℕ} {W : ℕ} {S : Finset (ℕ × ℕ)} (hK : ∀ y ∈ K, y < 2 ^ W)
    (h2 : 2 ≤ K.card) (hS : IsSegmentation W S) :
    ((items K W S).image (value W)).card = K.card := by
  rw [Finset.card_image_of_injOn (value_injOn hK h2 hS), card_items hK h2 hS]

/-- Consecutive segments `[c j, c (j+1))`, `j < m`, with `0 = c 0 < c 1 < ... < c m = W`, form a
segmentation. -/
theorem isSegmentation_of_cuts {W m : ℕ} {c : ℕ → ℕ} (h0 : c 0 = 0) (hm : c m = W)
    (hc : ∀ j, j < m → c j < c (j + 1)) :
    IsSegmentation W ((range m).image (fun j => (c j, c (j + 1)))) := by
  have mono : ∀ j k, j ≤ k → k ≤ m → c j ≤ c k := by
    intro j k hjk
    induction k, hjk using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ k hjk ih =>
      intro hk
      exact (ih (by omega)).trans (hc k (by omega)).le
  intro d hd
  have hm0 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h, h0] at hm; omega
    · exact h
  have hlast : d < c (m - 1 + 1) := by
    rw [Nat.sub_add_cancel hm0, hm]; exact hd
  have hex : ∃ j, d < c (j + 1) := ⟨m - 1, hlast⟩
  obtain ⟨j, hj, hmin⟩ : ∃ j, d < c (j + 1) ∧ ∀ k < j, ¬ d < c (k + 1) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩
  have hjm : j < m := by
    by_contra hcon
    exact hmin (m - 1) (by omega) hlast
  have hjl : c j ≤ d := by
    rcases Nat.eq_zero_or_pos j with h | h
    · rw [h, h0]; exact Nat.zero_le _
    · have := hmin (j - 1) (by omega)
      rw [Nat.sub_add_cancel h] at this
      omega
  refine ⟨(c j, c (j + 1)), ⟨mem_image.mpr ⟨j, mem_range.mpr hjm, rfl⟩, hjl, hj⟩, ?_⟩
  rintro J ⟨hJ, hJ1, hJ2⟩
  obtain ⟨k, hk, rfl⟩ := mem_image.mp hJ
  have hk := mem_range.mp hk
  have hJ1 : c k ≤ d := hJ1
  have hJ2 : d < c (k + 1) := hJ2
  have hkj : k = j := by
    rcases Nat.lt_trichotomy k j with h | h | h
    · exfalso
      have := mono (k + 1) j (by omega) (by omega)
      omega
    · exact h
    · exfalso
      have := mono (j + 1) k (by omega) (by omega)
      omega
  rw [hkj]

/-! ## Dyadic segments -/

/-- Segment length at depth `t` of the halving recursion (`W = b0 * 2 ^ D`). -/
def len (b0 D t : ℕ) : ℕ := b0 * 2 ^ (D - t)

/-- Left end `a` of the `i`-th dyadic segment of depth `t`. -/
def segLo (b0 D t i : ℕ) : ℕ := i * len b0 D t

/-- Right end `b` of the `i`-th dyadic segment of depth `t`. -/
def segHi (b0 D t i : ℕ) : ℕ := (i + 1) * len b0 D t

/-- The dyadic segmentation of depth `t`. -/
def dyadic (b0 D t : ℕ) : Finset (ℕ × ℕ) :=
  (range (2 ^ t)).image (fun i => (segLo b0 D t i, segHi b0 D t i))

theorem len_pos {b0 D t : ℕ} (hb : 1 ≤ b0) : 0 < len b0 D t :=
  Nat.mul_pos hb (by positivity)

theorem len_mul {b0 D t : ℕ} (ht : t ≤ D) : 2 ^ t * len b0 D t = b0 * 2 ^ D := by
  unfold len
  have h : 2 ^ D = 2 ^ t * 2 ^ (D - t) := by
    rw [← pow_add]; congr 1; omega
  rw [h]; ring

theorem len_succ {b0 D t : ℕ} (ht : t < D) : len b0 D t = 2 * len b0 D (t + 1) := by
  unfold len
  have h : D - t = (D - (t + 1)) + 1 := by omega
  rw [h, pow_succ]; ring

theorem segLo_even {b0 D t p : ℕ} (ht : t < D) :
    segLo b0 D (t + 1) (2 * p) = segLo b0 D t p := by
  unfold segLo; rw [len_succ ht]; ring

theorem segHi_even {b0 D t p : ℕ} (ht : t < D) :
    segHi b0 D (t + 1) (2 * p) + len b0 D (t + 1) = segHi b0 D t p := by
  unfold segHi; rw [len_succ ht]; ring

theorem segLo_odd (b0 D t p : ℕ) :
    segLo b0 D (t + 1) (2 * p + 1) = segHi b0 D (t + 1) (2 * p) := rfl

theorem segHi_odd {b0 D t p : ℕ} (ht : t < D) :
    segHi b0 D (t + 1) (2 * p + 1) = segHi b0 D t p := by
  unfold segHi; rw [len_succ ht]; ring

theorem segLo_le_mid {b0 D t p : ℕ} (ht : t < D) :
    segLo b0 D t p ≤ segHi b0 D (t + 1) (2 * p) := by
  unfold segLo segHi; rw [len_succ ht]
  have : (2 * p + 1) * len b0 D (t + 1) = p * (2 * len b0 D (t + 1)) + len b0 D (t + 1) := by
    ring
  omega

theorem segHi_le {b0 D t i : ℕ} (ht : t ≤ D) (hi : i < 2 ^ t) :
    segHi b0 D t i ≤ b0 * 2 ^ D := by
  rw [← len_mul ht]
  exact Nat.mul_le_mul_right _ hi

/-- Truncating the value of the parent segment by the child length gives the mid-point prefix. -/
theorem pfx_half {b0 D t p : ℕ} (ht : t < D) (hp : p < 2 ^ t) (y : ℕ) :
    pfx (b0 * 2 ^ D) (segHi b0 D t p) y / 2 ^ len b0 D (t + 1) =
      pfx (b0 * 2 ^ D) (segHi b0 D (t + 1) (2 * p)) y := by
  have h1 := segHi_even (b0 := b0) (D := D) (t := t) (p := p) ht
  have h2 := segHi_le (b0 := b0) (D := D) ht.le hp
  have := pfx_div (W := b0 * 2 ^ D) (l := segHi b0 D (t + 1) (2 * p)) (m := segHi b0 D t p) y
    (by omega) h2
  rw [← this]
  congr 2
  omega

/-- The dyadic segments of depth `t ≤ D` form a segmentation of `[0, W)`, `W = b0 * 2 ^ D`. -/
theorem isSegmentation_dyadic {b0 D t : ℕ} (hb : 1 ≤ b0) (ht : t ≤ D) :
    IsSegmentation (b0 * 2 ^ D) (dyadic b0 D t) := by
  have h := isSegmentation_of_cuts (W := b0 * 2 ^ D) (m := 2 ^ t)
    (c := fun j => j * len b0 D t) (by simp) (len_mul ht)
    (fun j _ => by
      have := len_pos (b0 := b0) (D := D) (t := t) hb
      show j * len b0 D t < (j + 1) * len b0 D t
      nlinarith)
  exact h

/-- Lemma SEG at every depth of the recursion: exactly `n` alive private items. -/
theorem card_items_dyadic {K : Finset ℕ} {b0 D t : ℕ} (hb : 1 ≤ b0) (ht : t ≤ D)
    (hK : ∀ y ∈ K, y < 2 ^ (b0 * 2 ^ D)) (h2 : 2 ≤ K.card) :
    (items K (b0 * 2 ^ D) (dyadic b0 D t)).card = K.card :=
  card_items hK h2 (isSegmentation_dyadic hb ht)

/-! ## The plain halving recursion -/

/-- High half of a subproblem: the values truncated by `l` bits, deduplicated. -/
def highHalf (M : Finset ℕ) (l : ℕ) : Finset ℕ := M.image (fun v => v / 2 ^ l)

/-- Low half of a subproblem: the values whose group (the values with the same truncation by `l`
bits) is not a singleton. -/
def lowHalf (M : Finset ℕ) (l : ℕ) : Finset ℕ :=
  M.filter (fun v => ∃ v' ∈ M, v' ≠ v ∧ v' / 2 ^ l = v / 2 ^ l)

/-- `mat K b0 D t i`: the deduplicated values (as `b`-prefixes, `b = segHi b0 D t i`) that the
plain halving recursion materialises in the `i`-th dyadic segment of depth `t`.
* depth `0`: the keys;
* high half `2p` of segment `p`: the parent's values truncated to the mid-point, deduplicated;
* low half `2p + 1` of segment `p`: the parent's values whose group (the parent's values with the
  same high-half value) is not a singleton. -/
def mat (K : Finset ℕ) (b0 D : ℕ) : ℕ → ℕ → Finset ℕ
  | 0, _ => K
  | t + 1, i =>
    if i % 2 = 0 then highHalf (mat K b0 D t (i / 2)) (len b0 D (t + 1))
    else lowHalf (mat K b0 D t (i / 2)) (len b0 D (t + 1))

theorem mat_even (K : Finset ℕ) (b0 D t p : ℕ) :
    mat K b0 D (t + 1) (2 * p) = (mat K b0 D t p).image (fun v => v / 2 ^ len b0 D (t + 1)) := by
  have h1 : (2 * p) % 2 = 0 := by omega
  have h2 : (2 * p) / 2 = p := by omega
  rw [mat]
  simp only [h1, h2, ite_true, highHalf]

theorem mat_odd (K : Finset ℕ) (b0 D t p : ℕ) :
    mat K b0 D (t + 1) (2 * p + 1) = (mat K b0 D t p).filter (fun v => ∃ v' ∈ mat K b0 D t p,
        v' ≠ v ∧ v' / 2 ^ len b0 D (t + 1) = v / 2 ^ len b0 D (t + 1)) := by
  have h1 : (2 * p + 1) % 2 = 1 := by omega
  have h2 : (2 * p + 1) / 2 = p := by omega
  rw [mat]
  simp only [h1, h2, one_ne_zero, ite_false, lowHalf]

/-- The hypothesis of invariant G for the segment `[a, b)` and the key `x`: `a = 0`, or some key
`z` has the same `a`-prefix as `x` and a different `b`-prefix. -/
def G (K : Finset ℕ) (W a b x : ℕ) : Prop :=
  a = 0 ∨ ∃ z ∈ K, pfx W a z = pfx W a x ∧ pfx W b z ≠ pfx W b x

/-- A private alive item satisfies the hypothesis of invariant G. -/
theorem G_of_alive_private {K : Finset ℕ} {W a b x : ℕ} (ha : Shared K W a x)
    (hp : ¬ Shared K W b x) : G K W a b x := by
  obtain ⟨z, hz, hne, he⟩ := ha
  exact Or.inr ⟨z, hz, he, fun h => hp ⟨z, hz, hne, h⟩⟩

/-- **Invariant G** (skeptic correction of Corollary SEG-rec). In the halving recursion on
`W = b0 * 2 ^ D` bits, the `b`-prefix of `x` is materialised in the dyadic segment `[a, b)`
whenever `a = 0` or some key `z` shares the `a`-prefix of `x` but not its `b`-prefix. -/
theorem invariant_G {K : Finset ℕ} {b0 D : ℕ} (hb : 1 ≤ b0) :
    ∀ t, t ≤ D → ∀ i, i < 2 ^ t → ∀ x ∈ K,
      G K (b0 * 2 ^ D) (segLo b0 D t i) (segHi b0 D t i) x →
        pfx (b0 * 2 ^ D) (segHi b0 D t i) x ∈ mat K b0 D t i := by
  intro t
  induction t with
  | zero =>
    intro _ i hi x hx _
    have h0 : i = 0 := by simpa using hi
    subst h0
    have h1 : segHi b0 D 0 0 = b0 * 2 ^ D := by simp [segHi, len]
    rw [h1, pfx_full]
    exact hx
  | succ t ih =>
    intro ht i hi x hx hG
    have ht' : t < D := ht
    obtain ⟨p, hip⟩ : ∃ p, i = 2 * p ∨ i = 2 * p + 1 := ⟨i / 2, by omega⟩
    have hp : p < 2 ^ t := by
      rw [pow_succ] at hi
      rcases hip with h | h <;> omega
    have hmid := segLo_le_mid (b0 := b0) (D := D) (t := t) (p := p) ht'
    have hev := segHi_even (b0 := b0) (D := D) (t := t) (p := p) ht'
    rcases hip with rfl | rfl
    · -- high half
      rw [segLo_even ht'] at hG
      have hparent : G K (b0 * 2 ^ D) (segLo b0 D t p) (segHi b0 D t p) x := by
        rcases hG with h0 | ⟨z, hz, h1, h2⟩
        · exact Or.inl h0
        · exact Or.inr ⟨z, hz, h1, fun h => h2 (pfx_mono (by omega) h)⟩
      have hmem := ih ht'.le p hp x hx hparent
      rw [mat_even]
      exact mem_image.mpr ⟨_, hmem, pfx_half ht' hp x⟩
    · -- low half
      rw [segLo_odd, segHi_odd ht'] at hG
      rw [segHi_odd ht']
      rcases hG with h0 | ⟨z, hz, h1, h2⟩
      · exfalso
        have hl := len_pos (b0 := b0) (D := D) (t := t + 1) hb
        have : len b0 D (t + 1) ≤ segHi b0 D (t + 1) (2 * p) := by
          unfold segHi
          exact Nat.le_mul_of_pos_left _ (by omega)
        omega
      · have hx' : G K (b0 * 2 ^ D) (segLo b0 D t p) (segHi b0 D t p) x :=
          Or.inr ⟨z, hz, pfx_mono hmid h1, h2⟩
        have hz' : G K (b0 * 2 ^ D) (segLo b0 D t p) (segHi b0 D t p) z :=
          Or.inr ⟨x, hx, (pfx_mono hmid h1).symm, fun h => h2 h.symm⟩
        have mx := ih ht'.le p hp x hx hx'
        have mz := ih ht'.le p hp z hz hz'
        rw [mat_odd]
        refine mem_filter.mpr ⟨mx, _, mz, h2, ?_⟩
        rw [pfx_half ht' hp, pfx_half ht' hp]
        exact h1

/-- Every private alive item of every dyadic depth is materialised by the recursion. -/
theorem private_alive_materialised {K : Finset ℕ} {b0 D t i x : ℕ} (hb : 1 ≤ b0) (ht : t ≤ D)
    (hi : i < 2 ^ t) (hx : x ∈ K)
    (ha : Alive K (b0 * 2 ^ D) (segLo b0 D t i, segHi b0 D t i) x)
    (hp : Private K (b0 * 2 ^ D) (segLo b0 D t i, segHi b0 D t i) x) :
    pfx (b0 * 2 ^ D) (segHi b0 D t i) x ∈ mat K b0 D t i :=
  invariant_G hb t ht i hi x hx (G_of_alive_private ha hp)

/-- **At least `n` items per depth.** For every finite set `K` of keys (no further hypothesis),
every depth `t ≤ D` of the halving recursion holds at least `|K|` materialised items. -/
theorem card_le_level {K : Finset ℕ} {b0 D t : ℕ} (hb : 1 ≤ b0) (ht : t ≤ D) :
    K.card ≤ ∑ i ∈ range (2 ^ t), (mat K b0 D t i).card := by
  have hlen := len_pos (b0 := b0) (D := D) (t := t) hb
  have hWpos : 0 < b0 * 2 ^ D := Nat.mul_pos hb (by positivity)
  -- the segment of depth `u(x) - 1`
  have hidx : ∀ x ∈ K, (u K (b0 * 2 ^ D) x - 1) / len b0 D t ∈ range (2 ^ t) := by
    intro x _
    rw [mem_range]
    apply Nat.div_lt_of_lt_mul
    rw [Nat.mul_comm (len b0 D t) (2 ^ t), len_mul ht]
    have := u_le (K := K) (W := b0 * 2 ^ D) (x := x)
    omega
  have hseg : ∀ x, segLo b0 D t ((u K (b0 * 2 ^ D) x - 1) / len b0 D t) ≤ u K (b0 * 2 ^ D) x - 1
      ∧ u K (b0 * 2 ^ D) x - 1 < segHi b0 D t ((u K (b0 * 2 ^ D) x - 1) / len b0 D t) := by
    intro x
    unfold segLo segHi
    constructor
    · exact Nat.div_mul_le_self _ _
    · have h := Nat.lt_mul_div_succ (u K (b0 * 2 ^ D) x - 1) hlen
      rw [Nat.mul_comm (len b0 D t)] at h
      exact h
  rw [Finset.card_eq_sum_card_fiberwise hidx]
  apply Finset.sum_le_sum
  intro i hi
  have hi' := mem_range.mp hi
  apply Finset.card_le_card_of_injOn (fun x => pfx (b0 * 2 ^ D) (segHi b0 D t i) x)
  · intro x hx
    have hx' := mem_filter.mp (mem_coe.mp hx)
    obtain ⟨hxK, rfl⟩ := hx'
    obtain ⟨h1, h2⟩ := hseg x
    apply mem_coe.mpr
    apply invariant_G hb t ht _ hi' x hxK
    by_cases h0 : segLo b0 D t ((u K (b0 * 2 ^ D) x - 1) / len b0 D t) = 0
    · exact Or.inl h0
    · apply G_of_alive_private
      · rw [shared_iff_lt_u]; omega
      · rw [shared_iff_lt_u]; omega
  · intro x hx y hy hxy
    have hx' := mem_filter.mp (mem_coe.mp hx)
    have hy' := mem_filter.mp (mem_coe.mp hy)
    obtain ⟨hxK, hxi⟩ := hx'
    obtain ⟨hyK, -⟩ := hy'
    have hxy : pfx (b0 * 2 ^ D) (segHi b0 D t i) x = pfx (b0 * 2 ^ D) (segHi b0 D t i) y := hxy
    obtain ⟨-, h2⟩ := hseg x
    rw [hxi] at h2
    have hpriv : ¬ Shared K (b0 * 2 ^ D) (segHi b0 D t i) x := by
      rw [shared_iff_lt_u]; omega
    by_contra hne
    exact hpriv ⟨y, hyK, fun h => hne h.symm, hxy.symm⟩

/-- **Corollary SEG-rec (corrected).** The halving recursion from length `W = b0 * 2 ^ D` down to
length `b0` creates at least `n * D` items over the depths `1, ..., D`. -/
theorem SEG_rec {K : Finset ℕ} {b0 D : ℕ} (hb : 1 ≤ b0) :
    K.card * D ≤ ∑ t ∈ Ico 1 (D + 1), ∑ i ∈ range (2 ^ t), (mat K b0 D t i).card := by
  calc K.card * D = ∑ _t ∈ Ico 1 (D + 1), K.card := by simp [mul_comm]
    _ ≤ _ := Finset.sum_le_sum (fun t ht => card_le_level hb (by
        have := mem_Ico.mp ht
        omega))

/-- Counting the root as well: at least `n * (D + 1)` items over the depths `0, ..., D`. -/
theorem SEG_rec_with_root {K : Finset ℕ} {b0 D : ℕ} (hb : 1 ≤ b0) :
    K.card * (D + 1) ≤ ∑ t ∈ range (D + 1), ∑ i ∈ range (2 ^ t), (mat K b0 D t i).card := by
  calc K.card * (D + 1) = ∑ _t ∈ range (D + 1), K.card := by simp [mul_comm]
    _ ≤ _ := Finset.sum_le_sum (fun t ht => card_le_level hb (by
        have := mem_range.mp ht
        omega))

/-- **Corollary SEG-rec in the note's form**: at least `n * log2(W / b0)` items, for
`W = b0 * 2 ^ D`, `b0 ≥ 1`. -/
theorem SEG_rec_log {K : Finset ℕ} {b0 D W : ℕ} (hb : 1 ≤ b0) (hW : W = b0 * 2 ^ D) :
    K.card * Nat.log 2 (W / b0) ≤
      ∑ t ∈ Ico 1 (D + 1), ∑ i ∈ range (2 ^ t), (mat K b0 D t i).card := by
  have hlog : Nat.log 2 (W / b0) = D := by
    rw [hW, Nat.mul_div_cancel_left _ hb, Nat.log_pow (by norm_num)]
  rw [hlog]
  exact SEG_rec hb

/-! ## The recursion materialises a subset of the alive items, in general a proper one -/

/-- Every materialised value is the value of an alive item: it is the `b`-prefix of a key whose
`a`-prefix is shared (or `a = 0`, where every item is alive as soon as `n ≥ 2`). -/
theorem mat_subset_alive {K : Finset ℕ} {b0 D : ℕ} :
    ∀ t, t ≤ D → ∀ i, i < 2 ^ t → ∀ v ∈ mat K b0 D t i,
      ∃ x ∈ K, v = pfx (b0 * 2 ^ D) (segHi b0 D t i) x ∧
        (segLo b0 D t i = 0 ∨ Shared K (b0 * 2 ^ D) (segLo b0 D t i) x) := by
  intro t
  induction t with
  | zero =>
    intro _ i hi v hv
    have h0 : i = 0 := by simpa using hi
    subst h0
    have h1 : segHi b0 D 0 0 = b0 * 2 ^ D := by simp [segHi, len]
    exact ⟨v, hv, by rw [h1, pfx_full], Or.inl (by simp [segLo])⟩
  | succ t ih =>
    intro ht i hi v hv
    have ht' : t < D := ht
    obtain ⟨p, hip⟩ : ∃ p, i = 2 * p ∨ i = 2 * p + 1 := ⟨i / 2, by omega⟩
    have hp : p < 2 ^ t := by
      rw [pow_succ] at hi
      rcases hip with h | h <;> omega
    rcases hip with rfl | rfl
    · rw [mat_even] at hv
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
      obtain ⟨x, hx, rfl, hal⟩ := ih ht'.le p hp w hw
      refine ⟨x, hx, pfx_half ht' hp x, ?_⟩
      rw [segLo_even ht']
      exact hal
    · rw [mat_odd] at hv
      obtain ⟨hv1, v', hv', hne, he⟩ := mem_filter.mp hv
      obtain ⟨x, hx, rfl, -⟩ := ih ht'.le p hp v hv1
      obtain ⟨z, hz, rfl, -⟩ := ih ht'.le p hp v' hv'
      rw [pfx_half ht' hp, pfx_half ht' hp] at he
      refine ⟨x, hx, by rw [segHi_odd ht'], Or.inr ?_⟩
      rw [segLo_odd]
      exact ⟨z, hz, fun h => hne (by rw [h]), he⟩

/-- **The note's claim "materialises exactly the alive items" is false** (skeptic's
counterexample). `K = {0000, 0001}`, `W = 4`, `b0 = 1`, `D = 2`: the item of the key `0000` in
the segment `[1, 2)` (depth `2`, index `1`) is alive, since the `1`-prefix `0` is shared, but its
value is not materialised (the segment gets no item at all). -/
theorem alive_not_materialised :
    segLo 1 2 2 1 = 1 ∧ segHi 1 2 2 1 = 2 ∧
    Alive {0, 1} (1 * 2 ^ 2) (segLo 1 2 2 1, segHi 1 2 2 1) 0 ∧
    mat {0, 1} 1 2 2 1 = ∅ := by
  refine ⟨by decide, by decide, by decide, Finset.card_eq_zero.mp (by decide)⟩

end V64B.Seg

#print axioms V64B.Seg.lemma_SEG
#print axioms V64B.Seg.card_items
#print axioms V64B.Seg.value_injOn
#print axioms V64B.Seg.card_values
#print axioms V64B.Seg.isSegmentation_of_cuts
#print axioms V64B.Seg.card_items_dyadic
#print axioms V64B.Seg.invariant_G
#print axioms V64B.Seg.private_alive_materialised
#print axioms V64B.Seg.card_le_level
#print axioms V64B.Seg.SEG_rec
#print axioms V64B.Seg.SEG_rec_with_root
#print axioms V64B.Seg.SEG_rec_log
#print axioms V64B.Seg.mat_subset_alive
#print axioms V64B.Seg.alive_not_materialised
