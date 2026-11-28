import Mathlib.Data.Nat.Bitwise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Lemma DS and Lemma CP: the two multiplication lemmas of the packed chase
(v64 `explorer_notes/chase_arith.md`, section 2; Theorem PC rests on them)

All numbers are natural numbers. A "packed word with fields `a 0, ..., a (m-1)` at pitch `p`"
is `pack p m a = ∑ i < m, a i * 2 ^ (i * p)`. A product "taken mod `2 ^ w`" is written
`X * Y % 2 ^ w`.

WHAT IS PROVED
* `lemma_DS` (Lemma DS as stated in the note): `R i < 2 ^ b`, `o i ≤ D`, `2 D ≤ b`,
  `P = b + D`, `Q = D + (m-1) P + b`, `Pi = P + Q`, `X = ∑ R i 2^(i P)`,
  `Y = ∑ 2^(o j + j Q)`, `m^2 P ≤ w`. Then for every `i < m`
  `(X Y mod 2^w) / 2^(i Pi + D) mod 2^D = (R i 2^(o i)) / 2^D mod 2^D`.
* `lane_shift`: the same identity under the weaker hypothesis `D ≤ b` (the identity itself does
  not need `2 D ≤ b`; that hypothesis only makes the right-hand side read bits of `R i`).
* `lane_shift_window`: the right-hand side written as in Lemma W of the note,
  `R i / 2^(D - o i) mod 2^D`.
* `lemma_CP` (Lemma CP as stated in the note): `v i < 2 ^ k`, `k ≤ q ≤ p`, `A = (m-1)(p-q)`,
  `C = ∑ j < m, 2^(A - j (p-q))`, `p ≥ m q`, `(m-1) p + q ≤ w`. Then
  `(V C mod 2^w) / 2^A mod 2^(m q) = ∑ i < m, v i 2^(i q)`.
* `compress_spread`: the same identity without the hypothesis `q ≤ p` (it follows from
  `m q ≤ p` when `m ≥ 1`, and the case `m = 0` is trivial).
* `lemma_CP_lane`: lane `i` of the repacked word is `v i`.
* Side facts: `ds_X_lt`, `cp_V_lt` (the packed operands fit in a `w`-bit word).

METHOD
No bit-level no-carry lemma is needed. Both proofs split the product into
`low + 2^s * (window part + multiple of a higher power of two)` with `low < 2^s`, and the
bounds `low < 2^s` come from the single fact `pack_lt`: a packed word of `m` fields below
`2^p` at pitch `p` is below `2^(m p)`.
* DS: `X Y = pack Q m (j ↦ X 2^(o j))` (group of `j`), each field is below `2^Q`, so lane `i`
  at pitch `Q` is `X 2^(o i)`; then `X` is split at lane `i`.
* CP: with `r = p - q`, `C = ∑ e < m, 2^(e r)`, and
  `V C = pack r (m-1) U + 2^A * (∑ v i 2^(i q)) + 2^(A+p) * H`, where
  `U l = ∑ i ≤ l, v i 2^(i q) < 2^r` (terms grouped by `l = i + e`; this is the note's grouping
  by `d = i - j`).
-/

namespace V64B.PackedShift

open Finset

/-! ### Packed words -/

/-- The packed word with fields `a 0, ..., a (m-1)` at pitch `p`. -/
def pack (p m : ℕ) (a : ℕ → ℕ) : ℕ := ∑ i ∈ range m, a i * 2 ^ (i * p)

@[simp] theorem pack_zero (p : ℕ) (a : ℕ → ℕ) : pack p 0 a = 0 := by simp [pack]

theorem pack_succ (p m : ℕ) (a : ℕ → ℕ) :
    pack p (m + 1) a = pack p m a + a m * 2 ^ (m * p) := by
  simp [pack, sum_range_succ]

theorem pack_add (p n m : ℕ) (a : ℕ → ℕ) :
    pack p (n + m) a = pack p n a + 2 ^ (n * p) * pack p m (fun j => a (n + j)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc, pack_succ, ih, pack_succ]
    ring

/-- A packed word of `m + 1` fields below `2 ^ b` at pitch `p ≥ b` is below `2 ^ (m p + b)`. -/
theorem pack_succ_lt {p b m : ℕ} {a : ℕ → ℕ} (hbp : b ≤ p) (ha : ∀ i < m + 1, a i < 2 ^ b) :
    pack p (m + 1) a < 2 ^ (m * p + b) := by
  induction m with
  | zero =>
    rw [pack_succ, pack_zero]
    simpa using ha 0 (by omega)
  | succ m ih =>
    have h1 : pack p (m + 1) a < 2 ^ (m * p + b) := ih (fun i hi => ha i (by omega))
    have h1' : pack p (m + 1) a < 2 ^ ((m + 1) * p) :=
      lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num)
        (by have : (m + 1) * p = m * p + p := by ring
            omega))
    have h2 : a (m + 1) + 1 ≤ 2 ^ b := ha (m + 1) (by omega)
    have h3 : (a (m + 1) + 1) * 2 ^ ((m + 1) * p) ≤ 2 ^ b * 2 ^ ((m + 1) * p) :=
      Nat.mul_le_mul_right _ h2
    have h4 : 2 ^ ((m + 1) * p + b) = 2 ^ b * 2 ^ ((m + 1) * p) := by ring
    have h5 : (a (m + 1) + 1) * 2 ^ ((m + 1) * p) =
        a (m + 1) * 2 ^ ((m + 1) * p) + 2 ^ ((m + 1) * p) := by ring
    rw [pack_succ, h4]
    linarith

/-- A packed word of `m` fields below `2 ^ p` at pitch `p` is below `2 ^ (m p)`. -/
theorem pack_lt {p m : ℕ} {a : ℕ → ℕ} (ha : ∀ i < m, a i < 2 ^ p) :
    pack p m a < 2 ^ (m * p) := by
  rcases m with _ | m
  · simp
  · have h := pack_succ_lt (le_refl p) ha
    have e : (m + 1) * p = m * p + p := by ring
    rwa [e]

/-- Splitting a packed word at lane `i`. -/
theorem pack_split (p : ℕ) {i m : ℕ} (hi : i < m) (a : ℕ → ℕ) :
    pack p m a = pack p i a +
      2 ^ (i * p) * (a i + 2 ^ p * pack p (m - i - 1) (fun j => a (i + 1 + j))) := by
  obtain ⟨c, rfl⟩ : ∃ c, m = i + (1 + c) := ⟨m - i - 1, by omega⟩
  have hc : i + (1 + c) - i - 1 = c := by omega
  have e1 : pack p 1 (fun j => a (i + j)) = a i := by simp [pack]
  have e2 : (fun j => (fun j => a (i + j)) (1 + j)) = (fun j => a (i + 1 + j)) := by
    funext j
    simp only [Nat.add_assoc]
  rw [hc, pack_add p i (1 + c), pack_add p 1 c, e1, e2, Nat.one_mul]

/-- Lane `i` of a packed word. -/
theorem pack_lane {p i m : ℕ} {a : ℕ → ℕ} (hi : i < m) (ha : ∀ j < m, a j < 2 ^ p) :
    pack p m a / 2 ^ (i * p) % 2 ^ p = a i := by
  rw [pack_split p hi a, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt (pack_lt fun j hj => ha j (by omega)), Nat.zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ha i hi)]

/-- A packed word of `i` fields below `2 ^ b` at pitch `P ≥ b + D`, shifted up by `s ≤ D`,
stays below `2 ^ (i P)`. -/
theorem pack_mul_lt {P b D i s : ℕ} {a : ℕ → ℕ} (hP : b + D ≤ P) (ha : ∀ j < i, a j < 2 ^ b)
    (hs : s ≤ D) : pack P i a * 2 ^ s < 2 ^ (i * P) := by
  rcases i with _ | i
  · simp
  · have h1 : pack P (i + 1) a < 2 ^ (i * P + b) := pack_succ_lt (by omega) ha
    have h2 : pack P (i + 1) a * 2 ^ s < 2 ^ (i * P + b) * 2 ^ s :=
      Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos _)
    have h3 : 2 ^ (i * P + b) * 2 ^ s ≤ 2 ^ ((i + 1) * P) := by
      rw [← pow_add]
      refine Nat.pow_le_pow_right (by norm_num) ?_
      have : (i + 1) * P = i * P + P := by ring
      omega
    exact lt_of_lt_of_le h2 h3

/-! ### Two window facts -/

/-- Reduction mod `2 ^ w` does not change a window that lies below `w`. -/
theorem mod_div_mod {N w A D : ℕ} (h : A + D ≤ w) :
    N % 2 ^ w / 2 ^ A % 2 ^ D = N / 2 ^ A % 2 ^ D := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases hj : j < D
  · have h2 : j + A < w := by omega
    simp [hj, h2]
  · simp [hj]

/-- If `low < 2 ^ s`, the window `[s + D, s + 2 D)` of `low + 2^s (c + 2^(2D) h)` is the window
`[D, 2 D)` of `c`. -/
theorem window_of_split {low s D : ℕ} (hlow : low < 2 ^ s) (c h : ℕ) :
    (low + 2 ^ s * (c + 2 ^ D * (2 ^ D * h))) / 2 ^ (s + D) % 2 ^ D = c / 2 ^ D % 2 ^ D := by
  rw [pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos s),
    Nat.div_eq_of_lt hlow, Nat.zero_add, Nat.add_mul_div_left _ _ (Nat.two_pow_pos D),
    Nat.add_mul_mod_self_left]

/-! ### Lemma DS -/

/-- **Lemma DS, general form** (hypothesis `D ≤ b` instead of `2 D ≤ b`). One multiplication of
the packed word `X` by `Y = ∑ j, 2^(o j + j Q)` shifts lane `i` by its own offset `o i`: the
window `[i Pi + D, i Pi + 2 D)` of `X Y mod 2^w` is the window `[D, 2 D)` of `R i * 2^(o i)`. -/
theorem lane_shift (b D m w P Q Pi : ℕ) (R o : ℕ → ℕ)
    (hP : P = b + D) (hQ : Q = D + (m - 1) * P + b) (hPi : Pi = P + Q)
    (hR : ∀ i < m, R i < 2 ^ b) (ho : ∀ i < m, o i ≤ D) (hDb : D ≤ b)
    (hw : m ^ 2 * P ≤ w) (i : ℕ) (hi : i < m) :
    ((∑ l ∈ range m, R l * 2 ^ (l * P)) * (∑ j ∈ range m, 2 ^ (o j + j * Q)) % 2 ^ w)
        / 2 ^ (i * Pi + D) % 2 ^ D
      = R i * 2 ^ (o i) / 2 ^ D % 2 ^ D := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hQ
  have hQ' : Q = n * P + P := by rw [hQ, hP]; ring
  have hbP : b ≤ P := by omega
  have hXlt : pack P (n + 1) R < 2 ^ (n * P + b) := pack_succ_lt hbP hR
  -- the product is a packed word at pitch `Q` with fields `X * 2 ^ (o j)`
  have hXY : (∑ l ∈ range (n + 1), R l * 2 ^ (l * P)) * (∑ j ∈ range (n + 1), 2 ^ (o j + j * Q))
      = pack Q (n + 1) (fun j => pack P (n + 1) R * 2 ^ (o j)) := by
    rw [pack, pack, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [pow_add, mul_assoc]
  have hF : ∀ j < n + 1, pack P (n + 1) R * 2 ^ (o j) < 2 ^ Q := by
    intro j hj
    have h1 : pack P (n + 1) R * 2 ^ (o j) < 2 ^ (n * P + b) * 2 ^ (o j) :=
      Nat.mul_lt_mul_of_pos_right hXlt (Nat.two_pow_pos _)
    have h2 : 2 ^ (n * P + b) * 2 ^ (o j) ≤ 2 ^ Q := by
      rw [← pow_add]
      refine Nat.pow_le_pow_right (by norm_num) ?_
      have := ho j hj
      omega
    exact lt_of_lt_of_le h1 h2
  have hi' : i ≤ n := by omega
  have hiP : i * P ≤ n * P := Nat.mul_le_mul_right P hi'
  have hw1 : i * Pi + D + D ≤ w := by
    have e1 : i * Pi = i * P + i * Q := by rw [hPi]; ring
    have e2 : i * Q ≤ n * Q := Nat.mul_le_mul_right Q hi'
    have e3 : (n + 1) ^ 2 * P = n * P + n * Q + P := by rw [hQ']; ring
    omega
  have hw2 : i * P + D + D ≤ Q := by omega
  have e : i * Pi + D = i * Q + (i * P + D) := by rw [hPi]; ring
  rw [hXY, mod_div_mod hw1, e, pow_add, ← Nat.div_div_eq_div_mul, ← mod_div_mod hw2,
    pack_lane hi hF]
  -- now split `X` at lane `i`
  obtain ⟨H, hsplit⟩ : ∃ H, pack P (n + 1) R =
      pack P i R + 2 ^ (i * P) * (R i + 2 ^ P * H) := ⟨_, pack_split P hi R⟩
  have hlow : pack P i R * 2 ^ (o i) < 2 ^ (i * P) :=
    pack_mul_lt (b := b) (D := D) (by omega) (fun j hj => hR j (by omega)) (ho i hi)
  obtain ⟨t, ht⟩ : ∃ t, P + o i = D + (D + t) := ⟨P + o i - (D + D), by omega⟩
  have hpow : 2 ^ P * 2 ^ (o i) = 2 ^ D * (2 ^ D * 2 ^ t) := by
    rw [← pow_add, ← pow_add, ← pow_add, ht]
  have hXo : pack P (n + 1) R * 2 ^ (o i) = pack P i R * 2 ^ (o i) +
      2 ^ (i * P) * (R i * 2 ^ (o i) + 2 ^ D * (2 ^ D * (2 ^ t * H))) := by
    calc pack P (n + 1) R * 2 ^ (o i)
        = (pack P i R + 2 ^ (i * P) * (R i + 2 ^ P * H)) * 2 ^ (o i) := by rw [← hsplit]
      _ = pack P i R * 2 ^ (o i) +
            2 ^ (i * P) * (R i * 2 ^ (o i) + (2 ^ P * 2 ^ (o i)) * H) := by ring
      _ = _ := by rw [hpow]; ring
  rw [hXo, window_of_split hlow]

/-- **Lemma DS** exactly as stated in `chase_arith.md` (with `2 D ≤ b`). -/
theorem lemma_DS (b D m w P Q Pi : ℕ) (R o : ℕ → ℕ)
    (hP : P = b + D) (hQ : Q = D + (m - 1) * P + b) (hPi : Pi = P + Q)
    (hR : ∀ i < m, R i < 2 ^ b) (ho : ∀ i < m, o i ≤ D) (h2Db : 2 * D ≤ b)
    (hw : m ^ 2 * P ≤ w) (i : ℕ) (hi : i < m) :
    ((∑ l ∈ range m, R l * 2 ^ (l * P)) * (∑ j ∈ range m, 2 ^ (o j + j * Q)) % 2 ^ w)
        / 2 ^ (i * Pi + D) % 2 ^ D
      = R i * 2 ^ (o i) / 2 ^ D % 2 ^ D :=
  lane_shift b D m w P Q Pi R o hP hQ hPi hR ho (by omega) hw i hi

/-- `R * 2^o / 2^D = R / 2^(D - o)` for `o ≤ D`. -/
theorem shl_shr {o D : ℕ} (R : ℕ) (h : o ≤ D) : R * 2 ^ o / 2 ^ D = R / 2 ^ (D - o) := by
  obtain ⟨c, rfl⟩ : ∃ c, D = c + o := ⟨D - o, by omega⟩
  rw [Nat.add_sub_cancel, pow_add, Nat.mul_div_mul_right _ _ (Nat.two_pow_pos o)]

/-- Lemma DS with the right-hand side in the form used by Lemma W of the note: lane `i` of the
product holds `(R i >> (D - o i)) mod 2^D`, the next chase window. -/
theorem lane_shift_window (b D m w P Q Pi : ℕ) (R o : ℕ → ℕ)
    (hP : P = b + D) (hQ : Q = D + (m - 1) * P + b) (hPi : Pi = P + Q)
    (hR : ∀ i < m, R i < 2 ^ b) (ho : ∀ i < m, o i ≤ D) (hDb : D ≤ b)
    (hw : m ^ 2 * P ≤ w) (i : ℕ) (hi : i < m) :
    ((∑ l ∈ range m, R l * 2 ^ (l * P)) * (∑ j ∈ range m, 2 ^ (o j + j * Q)) % 2 ^ w)
        / 2 ^ (i * Pi + D) % 2 ^ D
      = R i / 2 ^ (D - o i) % 2 ^ D := by
  rw [lane_shift b D m w P Q Pi R o hP hQ hPi hR ho hDb hw i hi, shl_shr _ (ho i hi)]

/-- The packed operand `X` of Lemma DS fits in a `w`-bit word. -/
theorem ds_X_lt (b D m w P : ℕ) (R : ℕ → ℕ) (hP : P = b + D)
    (hR : ∀ i < m, R i < 2 ^ b) (hw : m ^ 2 * P ≤ w) :
    ∑ l ∈ range m, R l * 2 ^ (l * P) < 2 ^ w := by
  rcases m with _ | n
  · simp
  have h1 : pack P (n + 1) R < 2 ^ ((n + 1) * P) :=
    pack_lt fun i hi => lt_of_lt_of_le (hR i hi) (Nat.pow_le_pow_right (by norm_num) (by omega))
  refine lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) (le_trans ?_ hw))
  rw [pow_two, Nat.mul_assoc]
  exact Nat.le_mul_of_pos_left _ (Nat.succ_pos n)

/-! ### Lemma CP -/

/-- `geo r n = ∑ e < n, 2 ^ (e r)`. -/
def geo (r n : ℕ) : ℕ := ∑ e ∈ range n, 2 ^ (e * r)

theorem geo_add (r n m : ℕ) : geo r (n + m) = geo r n + 2 ^ (n * r) * geo r m := by
  rw [geo, sum_range_add, geo, geo, mul_sum]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  ring

theorem geo_split (r : ℕ) {i n : ℕ} (hi : i ≤ n) :
    geo r (n + 1) = geo r (n - i) + 2 ^ ((n - i) * r) + 2 ^ ((n - i) * r + r) * geo r i := by
  obtain ⟨c, rfl⟩ : ∃ c, n = c + i := ⟨n - i, by omega⟩
  have e1 : geo r 1 = 1 := by simp [geo]
  rw [Nat.add_sub_cancel, show c + i + 1 = c + (1 + i) by ring, geo_add, geo_add r 1 i, e1]
  ring

/-- Regrouping a triangular double sum by `l = i + e`. -/
theorem tri_sum (n : ℕ) (g : ℕ → ℕ → ℕ) :
    ∑ i ∈ range (n + 1), ∑ e ∈ range (n - i), g i (i + e) =
      ∑ l ∈ range n, ∑ i ∈ range (l + 1), g i l := by
  rw [sum_range_succ, Nat.sub_self, sum_range_zero, add_zero]
  have h1 : ∑ i ∈ range n, ∑ e ∈ range (n - i), g i (i + e) =
      ∑ i ∈ Ico 0 n, ∑ l ∈ Ico i n, g i l := by
    rw [range_eq_Ico]
    exact sum_congr rfl fun i _ => (sum_Ico_eq_sum_range (g i) i n).symm
  rw [h1, sum_Ico_Ico_comm 0 n g, range_eq_Ico]
  exact sum_congr rfl fun l _ => by rw [range_eq_Ico]

/-- **Lemma CP, general form** (without the redundant hypothesis `q ≤ p`). One multiplication
by `C = ∑ j < m, 2^(A - j (p - q))` repacks the fields `v i` from pitch `p` to pitch `q`. -/
theorem compress_spread (k q p m w A : ℕ) (v : ℕ → ℕ)
    (hA : A = (m - 1) * (p - q))
    (hv : ∀ i < m, v i < 2 ^ k) (hkq : k ≤ q) (hpm : m * q ≤ p) (hw : (m - 1) * p + q ≤ w) :
    ((∑ i ∈ range m, v i * 2 ^ (i * p)) * (∑ j ∈ range m, 2 ^ (A - j * (p - q))) % 2 ^ w)
        / 2 ^ A % 2 ^ (m * q)
      = ∑ i ∈ range m, v i * 2 ^ (i * q) := by
  rcases m with _ | n
  · simp
  have hqp : q ≤ p := le_trans (Nat.le_mul_of_pos_left q (Nat.succ_pos n)) hpm
  obtain ⟨r, rfl⟩ : ∃ r, p = q + r := ⟨p - q, by omega⟩
  simp only [Nat.add_sub_cancel, Nat.add_sub_cancel_left] at hA hw ⊢
  subst hA
  have hnq : n * q ≤ r := by
    have : (n + 1) * q = n * q + q := by ring
    omega
  have hvq : ∀ i < n + 1, v i < 2 ^ q := fun i hi =>
    lt_of_lt_of_le (hv i hi) (Nat.pow_le_pow_right (by norm_num) hkq)
  -- the multiplier is a geometric sum
  have hC : ∑ j ∈ range (n + 1), 2 ^ (n * r - j * r) = geo r (n + 1) := by
    rw [geo, ← sum_range_reflect (fun e => 2 ^ (e * r)) (n + 1)]
    refine sum_congr rfl fun j _ => ?_
    show 2 ^ (n * r - j * r) = 2 ^ ((n + 1 - 1 - j) * r)
    rw [Nat.add_sub_cancel, Nat.sub_mul]
  -- one lane times the multiplier
  have hlane : ∀ i ∈ range (n + 1), v i * 2 ^ (i * (q + r)) * geo r (n + 1) =
      (∑ e ∈ range (n - i), v i * 2 ^ (i * q) * 2 ^ ((i + e) * r))
        + 2 ^ (n * r) * (v i * 2 ^ (i * q))
        + v i * 2 ^ (i * q) * 2 ^ (n * r + r) * geo r i := by
    intro i hi
    have hi' : i ≤ n := by
      have := mem_range.1 hi
      omega
    rw [geo_split r hi']
    have hs : ∑ e ∈ range (n - i), v i * 2 ^ (i * q) * 2 ^ ((i + e) * r) =
        v i * 2 ^ (i * q) * 2 ^ (i * r) * geo r (n - i) := by
      rw [geo, mul_sum]
      refine sum_congr rfl fun e _ => ?_
      ring
    rw [hs]
    obtain ⟨c, hc⟩ : ∃ c, n = c + i := ⟨n - i, by omega⟩
    rw [hc, Nat.add_sub_cancel]
    ring
  -- the three parts
  have hLow : ∑ i ∈ range (n + 1), ∑ e ∈ range (n - i), v i * 2 ^ (i * q) * 2 ^ ((i + e) * r) =
      pack r n (fun l => pack q (l + 1) v) := by
    rw [tri_sum n (fun i l => v i * 2 ^ (i * q) * 2 ^ (l * r)), pack]
    refine sum_congr rfl fun l _ => ?_
    rw [pack, sum_mul]
  have hLowlt : pack r n (fun l => pack q (l + 1) v) < 2 ^ (n * r) := by
    refine pack_lt fun l hl => ?_
    have h1 : pack q (l + 1) v < 2 ^ ((l + 1) * q) := pack_lt fun i hi => hvq i (by omega)
    refine lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) ?_)
    exact le_trans (Nat.mul_le_mul_right q (by omega)) hnq
  have hDiag : ∑ i ∈ range (n + 1), 2 ^ (n * r) * (v i * 2 ^ (i * q)) =
      2 ^ (n * r) * pack q (n + 1) v := by
    rw [pack, mul_sum]
  have hDiaglt : pack q (n + 1) v < 2 ^ ((n + 1) * q) := pack_lt hvq
  obtain ⟨H, hH⟩ : 2 ^ (n * r + (q + r)) ∣
      ∑ i ∈ range (n + 1), v i * 2 ^ (i * q) * 2 ^ (n * r + r) * geo r i := by
    refine dvd_sum fun i _ => ?_
    rcases i with _ | i
    · simp [geo]
    · exact Dvd.intro (v (i + 1) * 2 ^ (i * q) * geo r (i + 1)) (by ring)
  obtain ⟨t, ht⟩ : ∃ t, q + r = (n + 1) * q + t := ⟨q + r - (n + 1) * q, by omega⟩
  have hN : (∑ i ∈ range (n + 1), v i * 2 ^ (i * (q + r))) * geo r (n + 1) =
      pack r n (fun l => pack q (l + 1) v) +
        2 ^ (n * r) * (pack q (n + 1) v + 2 ^ ((n + 1) * q) * (2 ^ t * H)) := by
    rw [sum_mul, sum_congr rfl hlane, sum_add_distrib, sum_add_distrib, hLow, hDiag, hH, ht]
    ring
  have hw1 : n * r + (n + 1) * q ≤ w := by
    have : n * (q + r) + q = n * r + (n + 1) * q := by ring
    omega
  rw [hC, hN, mod_div_mod hw1, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt hLowlt, Nat.zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hDiaglt,
    pack]

/-- **Lemma CP** exactly as stated in `chase_arith.md` (with `k ≤ q ≤ p`). -/
theorem lemma_CP (k q p m w A : ℕ) (v : ℕ → ℕ)
    (hA : A = (m - 1) * (p - q))
    (hv : ∀ i < m, v i < 2 ^ k) (hkq : k ≤ q) (_hqp : q ≤ p) (hpm : m * q ≤ p)
    (hw : (m - 1) * p + q ≤ w) :
    ((∑ i ∈ range m, v i * 2 ^ (i * p)) * (∑ j ∈ range m, 2 ^ (A - j * (p - q))) % 2 ^ w)
        / 2 ^ A % 2 ^ (m * q)
      = ∑ i ∈ range m, v i * 2 ^ (i * q) :=
  compress_spread k q p m w A v hA hv hkq hpm hw

/-- Lemma CP, lane form: lane `i` (pitch `q`) of the repacked word is `v i`. -/
theorem lemma_CP_lane (k q p m w A : ℕ) (v : ℕ → ℕ)
    (hA : A = (m - 1) * (p - q))
    (hv : ∀ i < m, v i < 2 ^ k) (hkq : k ≤ q) (hpm : m * q ≤ p) (hw : (m - 1) * p + q ≤ w)
    (i : ℕ) (hi : i < m) :
    (((∑ i ∈ range m, v i * 2 ^ (i * p)) * (∑ j ∈ range m, 2 ^ (A - j * (p - q))) % 2 ^ w)
        / 2 ^ A % 2 ^ (m * q)) / 2 ^ (i * q) % 2 ^ q = v i := by
  rw [compress_spread k q p m w A v hA hv hkq hpm hw]
  exact pack_lane hi fun j hj =>
    lt_of_lt_of_le (hv j hj) (Nat.pow_le_pow_right (by norm_num) hkq)

/-- The packed operand `V` of Lemma CP fits in a `w`-bit word. -/
theorem cp_V_lt (k q p m w : ℕ) (v : ℕ → ℕ)
    (hv : ∀ i < m, v i < 2 ^ k) (hkq : k ≤ q) (hpm : m * q ≤ p) (hw : (m - 1) * p + q ≤ w) :
    ∑ i ∈ range m, v i * 2 ^ (i * p) < 2 ^ w := by
  rcases m with _ | n
  · simp
  have hqp : q ≤ p := le_trans (Nat.le_mul_of_pos_left q (Nat.succ_pos n)) hpm
  rw [Nat.add_sub_cancel] at hw
  have h1 : pack p (n + 1) v < 2 ^ (n * p + k) := pack_succ_lt (by omega) hv
  exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) (by omega))

end V64B.PackedShift

#print axioms V64B.PackedShift.lane_shift
#print axioms V64B.PackedShift.lemma_DS
#print axioms V64B.PackedShift.lane_shift_window
#print axioms V64B.PackedShift.compress_spread
#print axioms V64B.PackedShift.lemma_CP
#print axioms V64B.PackedShift.lemma_CP_lane
#print axioms V64B.PackedShift.ds_X_lt
#print axioms V64B.PackedShift.cp_V_lt
