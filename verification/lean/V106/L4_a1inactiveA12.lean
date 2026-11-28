import Mathlib

/-!
# V106, auditor `a1_inactive`, item A1.2: the active-mask rule (Lemma S, partial masks)

Setting.  `K` lanes at pitch `b`.  A packed vector with fields `c 0, …, c (K-1)` is the natural
number `pack K b c = ∑_{i<K} c i * 2^(i*b)`.  The active mask is a Boolean lane predicate
`act : ℕ → Bool` (for a clean `K`-bit mask word `a` take `act i = a.testBit i`, see
`lemmaS_field_testBit`).

* `U K b act = ∑_{i active} 2^(i*b)`            the ACTIVE repunit `U_b(a)`,
* `F K b act = (2^b - 1) * U K b act`            the active field mask `F_b(a)`
  (`F_eq_shift`: it equals `(U <<< b) - U`).

Hypotheses, all explicit:
* field hypotheses: `delta i < 2^b` and `o i < 2^b` for EVERY lane `i < K`, active or not
  (both words are genuine packed vectors; inactive lanes may hold arbitrary `b`-bit garbage);
* (H): `o i + mu ≤ delta i` for every ACTIVE lane `i < K`; nothing is assumed on inactive lanes;
* crop form: `c ≤ delta i` for every active lane `i < K`.

Main statements (`&&&` is bitwise AND on `ℕ`, `-` on `ℕ` is truncated subtraction, and the
no-underflow statements show that truncation never happens):

* `and_F`               : `pack c &&& F = pack (c on active lanes, 0 elsewhere)`.
* `lemmaS_no_underflow` : `(pack o &&& F) + mu * U ≤ pack delta &&& F`.
* `lemmaS_nat`          : `(pack delta &&& F) - (pack o &&& F) - mu * U
                           = pack (delta i - o i - mu on active lanes, 0 elsewhere)`.
* `lemmaS_int`          : the same as an identity in `ℤ` with integer coefficients.
* `lemmaS_field`        : field `j` of the result is `delta j - o j - mu` if lane `j` is active
                          and `0` otherwise (digit uniqueness).
* `lemmaS_lt`           : the result is below `2^(K*b)` (nothing leaves the vector).
* `crop_nat`, `crop_field`, `crop_no_underflow` : the crop form `(pack delta &&& F) - c * U`.
* `unmasked_delta_nat`, `unmasked_delta_field` : masking `delta` is NOT needed for the
  subtraction: `pack delta - (pack o &&& F) - mu * U` has the correct value in active fields
  and leaves inactive fields equal to `delta i`.
* `gap_mask_needed`, `active_repunit_needed`, `active_rule_on_example` : concrete instances
  (b = 4, mu = 2, two lanes, mask 10) showing that dropping the gap mask or using the full
  repunit gives a wrong ACTIVE field, while the rule gives the right one.

Not in this file: the exhaustive counts of the note (they are Python experiments), the
position-template index (the reason `delta` is nevertheless masked), Lemma C (context/label
append), tables, costs, and any running-time statement.  This is a component identity only.
-/

open Finset

namespace V106
namespace A12

/-- Packed vector of `K` fields at pitch `b`. -/
def pack (K b : ℕ) (c : ℕ → ℕ) : ℕ := ∑ i ∈ range K, c i * 2 ^ (i * b)

/-- Active repunit `U_b(a)`: a one in the low bit of each ACTIVE field. -/
def U (K b : ℕ) (act : ℕ → Bool) : ℕ := pack K b (fun i => if act i then 1 else 0)

/-- Active field mask `F_b(a) = (2^b - 1) U_b(a)`. -/
def F (K b : ℕ) (act : ℕ → Bool) : ℕ := (2 ^ b - 1) * U K b act

/-! ### Generic facts about packed vectors -/

theorem pack_congr (K b : ℕ) (c d : ℕ → ℕ) (h : ∀ i < K, c i = d i) :
    pack K b c = pack K b d := by
  unfold pack
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i (Finset.mem_range.mp hi)]

theorem pack_mul_left (K b m : ℕ) (c : ℕ → ℕ) :
    pack K b (fun i => m * c i) = m * pack K b c := by
  unfold pack
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Peel the lowest field. -/
theorem pack_succ_low (K b : ℕ) (c : ℕ → ℕ) :
    pack (K + 1) b c = c 0 + 2 ^ b * pack K b (fun i => c (i + 1)) := by
  unfold pack
  rw [Finset.sum_range_succ', Finset.mul_sum]
  have h : ∀ i, c (i + 1) * 2 ^ ((i + 1) * b) = 2 ^ b * (c (i + 1) * 2 ^ (i * b)) := by
    intro i; ring
  simp only [h]
  rw [zero_mul, pow_zero, mul_one]
  exact add_comm _ _

/-- Digit uniqueness: field `j` of a packed vector of `b`-bit fields is `c j`. -/
theorem pack_field (b : ℕ) : ∀ (K : ℕ) (c : ℕ → ℕ), (∀ i < K, c i < 2 ^ b) →
    ∀ j < K, pack K b c / 2 ^ (j * b) % 2 ^ b = c j := by
  intro K
  induction K with
  | zero => intro c _ j hj; exact absurd hj (Nat.not_lt_zero _)
  | succ K ih =>
    intro c hc j hj
    have h0 : c 0 < 2 ^ b := hc 0 (Nat.succ_pos _)
    rw [pack_succ_low]
    cases j with
    | zero =>
      rw [zero_mul, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt h0
    | succ j =>
      have hp : 2 ^ ((j + 1) * b) = 2 ^ b * 2 ^ (j * b) := by ring
      have hpos : 0 < 2 ^ b := Nat.pos_of_ne_zero (by positivity)
      rw [hp, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hpos,
        Nat.div_eq_of_lt h0, zero_add]
      exact ih (fun i => c (i + 1)) (fun i hi => hc (i + 1) (by omega)) j (by omega)

/-- A packed vector of `K` fields of `b` bits is below `2^(K*b)`. -/
theorem pack_lt (b : ℕ) (c : ℕ → ℕ) : ∀ K : ℕ, (∀ i < K, c i < 2 ^ b) →
    pack K b c < 2 ^ (K * b) := by
  intro K
  induction K with
  | zero => intro _; simp [pack]
  | succ K ih =>
    intro hc
    have hS : pack K b c < 2 ^ (K * b) := ih (fun i hi => hc i (by omega))
    have hK : c K + 1 ≤ 2 ^ b := hc K (by omega)
    have hp : 2 ^ ((K + 1) * b) = 2 ^ b * 2 ^ (K * b) := by ring
    have hstep : pack (K + 1) b c = pack K b c + c K * 2 ^ (K * b) := by
      unfold pack; rw [Finset.sum_range_succ]
    rw [hstep, hp]
    calc pack K b c + c K * 2 ^ (K * b)
        < 2 ^ (K * b) + c K * 2 ^ (K * b) := by omega
      _ = (c K + 1) * 2 ^ (K * b) := by ring
      _ ≤ 2 ^ b * 2 ^ (K * b) := Nat.mul_le_mul_right _ hK

/-- Linear splitting of a packed vector: if `c i = r i + s i + m * u i` in every lane, the
packed words satisfy the same identity.  No truncation anywhere. -/
theorem pack_split (K b m : ℕ) (c r s u : ℕ → ℕ)
    (h : ∀ i < K, c i = r i + s i + m * u i) :
    pack K b c = pack K b r + pack K b s + m * pack K b u := by
  unfold pack
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i (Finset.mem_range.mp hi)]
  ring

/-! ### Bitwise AND acts field by field -/

/-- AND splits across a low `m`-bit part and the part above it. -/
theorem land_split (m x y x' y' : ℕ) (hx : x < 2 ^ m) (hx' : x' < 2 ^ m) :
    (2 ^ m * y + x) &&& (2 ^ m * y' + x') = 2 ^ m * (y &&& y') + (x &&& x') := by
  have hxx : x &&& x' < 2 ^ m := lt_of_le_of_lt Nat.and_le_left hx
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add y hx, Nat.testBit_two_pow_mul_add y' hx',
    Nat.testBit_two_pow_mul_add (y &&& y') hxx]
  split_ifs <;> simp [Nat.testBit_and]

/-- AND of two packed vectors of `b`-bit fields is the packed vector of the field-wise ANDs. -/
theorem pack_land (b : ℕ) : ∀ (K : ℕ) (c d : ℕ → ℕ), (∀ i < K, c i < 2 ^ b) →
    (∀ i < K, d i < 2 ^ b) →
    pack K b c &&& pack K b d = pack K b (fun i => c i &&& d i) := by
  intro K
  induction K with
  | zero => intro c d _ _; simp [pack]
  | succ K ih =>
    intro c d hc hd
    have e1 := pack_succ_low K b c
    have e2 := pack_succ_low K b d
    have e3 := pack_succ_low K b (fun i => c i &&& d i)
    have ihh := ih (fun i => c (i + 1)) (fun i => d (i + 1))
      (fun i hi => hc (i + 1) (by omega)) (fun i hi => hd (i + 1) (by omega))
    have ls := land_split b (c 0) (pack K b (fun i => c (i + 1))) (d 0)
      (pack K b (fun i => d (i + 1))) (hc 0 (Nat.succ_pos _)) (hd 0 (Nat.succ_pos _))
    calc pack (K + 1) b c &&& pack (K + 1) b d
        = (2 ^ b * pack K b (fun i => c (i + 1)) + c 0)
            &&& (2 ^ b * pack K b (fun i => d (i + 1)) + d 0) := by
          rw [e1, e2, add_comm (c 0), add_comm (d 0)]
      _ = 2 ^ b * pack K b (fun i => c (i + 1) &&& d (i + 1)) + (c 0 &&& d 0) := by
          rw [ls, ihh]
      _ = pack (K + 1) b (fun i => c i &&& d i) := by
          rw [e3]; exact add_comm _ _

/-- One field ANDed with an all-ones or all-zeros field. -/
theorem field_and (b x : ℕ) (hx : x < 2 ^ b) (t : Bool) :
    x &&& (if t then 2 ^ b - 1 else 0) = if t then x else 0 := by
  cases t
  · simp
  · have h : x &&& (2 ^ b - 1) = x := by
      rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_eq_of_lt hx
    simpa using h

/-- The active field mask as a packed vector: all ones in active fields, zero elsewhere. -/
theorem F_eq_pack (K b : ℕ) (act : ℕ → Bool) :
    F K b act = pack K b (fun i => if act i then 2 ^ b - 1 else 0) := by
  unfold F U
  rw [← pack_mul_left]
  apply pack_congr
  intro i _
  cases act i <;> simp

/-- `F_b(a) = (U_b(a) << b) - U_b(a)`, as computed in the note. -/
theorem F_eq_shift (K b : ℕ) (act : ℕ → Bool) :
    F K b act = (U K b act <<< b) - U K b act := by
  unfold F
  rw [Nat.shiftLeft_eq, Nat.sub_mul, one_mul, mul_comm]

/-- ANDing a vector of `b`-bit fields with the active field mask keeps active fields and
zeroes inactive ones. -/
theorem and_F (K b : ℕ) (act : ℕ → Bool) (c : ℕ → ℕ) (hc : ∀ i < K, c i < 2 ^ b) :
    pack K b c &&& F K b act = pack K b (fun i => if act i then c i else 0) := by
  have hm : ∀ i < K, (if act i then 2 ^ b - 1 else 0) < 2 ^ b := by
    intro i _
    have hpos : 0 < 2 ^ b := Nat.pos_of_ne_zero (by positivity)
    split <;> omega
  rw [F_eq_pack, pack_land b K _ _ hc hm]
  apply pack_congr
  intro i hi
  exact field_and b (c i) (hc i hi) (act i)

/-! ### Lemma S with an arbitrary active mask -/

/-- The linear identity behind Lemma S on the masked words. -/
theorem masked_split (K b mu : ℕ) (act : ℕ → Bool) (delta o : ℕ → ℕ)
    (hH : ∀ i < K, act i = true → o i + mu ≤ delta i) :
    pack K b (fun i => if act i then delta i else 0)
      = pack K b (fun i => if act i then delta i - o i - mu else 0)
        + pack K b (fun i => if act i then o i else 0) + mu * U K b act := by
  unfold U
  apply pack_split
  intro i hi
  have h := hH i hi
  cases hact : act i
  · simp
  · have hle := h hact
    simp only [↓reduceIte]
    omega

/-- Each coefficient of the result is a `b`-bit field. -/
theorem coeff_lt (K b mu : ℕ) (act : ℕ → Bool) (delta o : ℕ → ℕ)
    (hD : ∀ i < K, delta i < 2 ^ b) :
    ∀ i < K, (if act i then delta i - o i - mu else 0) < 2 ^ b := by
  intro i hi
  have := hD i hi
  split <;> omega

/-- No underflow: the subtrahends never exceed the masked delta word. -/
theorem lemmaS_no_underflow (K b mu : ℕ) (act : ℕ → Bool) (delta o : ℕ → ℕ)
    (hD : ∀ i < K, delta i < 2 ^ b) (hO : ∀ i < K, o i < 2 ^ b)
    (hH : ∀ i < K, act i = true → o i + mu ≤ delta i) :
    (pack K b o &&& F K b act) + mu * U K b act ≤ pack K b delta &&& F K b act := by
  rw [and_F K b act delta hD, and_F K b act o hO]
  have h := masked_split K b mu act delta o hH
  omega

/-- Lemma S (active-mask rule) in `ℕ`. -/
theorem lemmaS_nat (K b mu : ℕ) (act : ℕ → Bool) (delta o : ℕ → ℕ)
    (hD : ∀ i < K, delta i < 2 ^ b) (hO : ∀ i < K, o i < 2 ^ b)
    (hH : ∀ i < K, act i = true → o i + mu ≤ delta i) :
    (pack K b delta &&& F K b act) - (pack K b o &&& F K b act) - mu * U K b act
      = pack K b (fun i => if act i then delta i - o i - mu else 0) := by
  rw [and_F K b act delta hD, and_F K b act o hO]
  have h := masked_split K b mu act delta o hH
  omega

/-- Lemma S as an integer identity: the right side is `∑_{i active} (delta_i - o_i - mu) 2^(ib)`
with integer coefficients. -/
theorem lemmaS_int (K b mu : ℕ) (act : ℕ → Bool) (delta o : ℕ → ℕ)
    (hD : ∀ i < K, delta i < 2 ^ b) (hO : ∀ i < K, o i < 2 ^ b)
    (hH : ∀ i < K, act i = true → o i + mu ≤ delta i) :
    ((pack K b delta &&& F K b act : ℕ) : ℤ) - ((pack K b o &&& F K b act : ℕ) : ℤ)
        - (mu : ℤ) * (U K b act : ℤ)
      = ∑ i ∈ range K,
          (if act i then (delta i : ℤ) - (o i : ℤ) - (mu : ℤ) else 0) * 2 ^ (i * b) := by
  have h := masked_split K b mu act delta o hH
  have hz : (pack K b (fun i => if act i then delta i else 0) : ℤ)
      = (pack K b (fun i => if act i then delta i - o i - mu else 0) : ℤ)
        + (pack K b (fun i => if act i then o i else 0) : ℤ)
        + (mu : ℤ) * (U K b act : ℤ) := by exact_mod_cast h
  have hr : (pack K b (fun i => if act i then delta i - o i - mu else 0) : ℤ)
      = ∑ i ∈ range K,
          (if act i then (delta i : ℤ) - (o i : ℤ) - (mu : ℤ) else 0) * 2 ^ (i * b) := by
    unfold pack
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hle := hH i (Finset.mem_range.mp hi)
    have hc : (((if act i then delta i - o i - mu else 0 : ℕ)) : ℤ)
        = if act i then (delta i : ℤ) - (o i : ℤ) - (mu : ℤ) else 0 := by
      cases hact : act i
      · simp
      · have hle' := hle hact
        simp only [↓reduceIte]
        omega
    have hp : ((2 ^ (i * b) : ℕ) : ℤ) = 2 ^ (i * b) := by norm_cast
    rw [Nat.cast_mul, hc, hp]
  rw [and_F K b act delta hD, and_F K b act o hO, hz, hr]
  ring

/-- Field `j` of the result: the scalar difference in an active lane, `0` in an inactive one. -/
theorem lemmaS_field (K b mu : ℕ) (act : ℕ → Bool) (delta o : ℕ → ℕ)
    (hD : ∀ i < K, delta i < 2 ^ b) (hO : ∀ i < K, o i < 2 ^ b)
    (hH : ∀ i < K, act i = true → o i + mu ≤ delta i) :
    ∀ j < K,
      ((pack K b delta &&& F K b act) - (pack K b o &&& F K b act) - mu * U K b act)
          / 2 ^ (j * b) % 2 ^ b
        = if act j then delta j - o j - mu else 0 := by
  intro j hj
  rw [lemmaS_nat K b mu act delta o hD hO hH]
  exact pack_field b K _ (coeff_lt K b mu act delta o hD) j hj

/-- The result stays inside the `K`-field vector. -/
theorem lemmaS_lt (K b mu : ℕ) (act : ℕ → Bool) (delta o : ℕ → ℕ)
    (hD : ∀ i < K, delta i < 2 ^ b) (hO : ∀ i < K, o i < 2 ^ b)
    (hH : ∀ i < K, act i = true → o i + mu ≤ delta i) :
    (pack K b delta &&& F K b act) - (pack K b o &&& F K b act) - mu * U K b act
      < 2 ^ (K * b) := by
  rw [lemmaS_nat K b mu act delta o hD hO hH]
  exact pack_lt b _ K (coeff_lt K b mu act delta o hD)

/-- The field statement with the active mask given as a mask word `a` (lane `i` is active iff
bit `i` of `a` is set). -/
theorem lemmaS_field_testBit (K b mu a : ℕ) (delta o : ℕ → ℕ)
    (hD : ∀ i < K, delta i < 2 ^ b) (hO : ∀ i < K, o i < 2 ^ b)
    (hH : ∀ i < K, a.testBit i = true → o i + mu ≤ delta i) :
    ∀ j < K,
      ((pack K b delta &&& F K b (fun i => a.testBit i))
          - (pack K b o &&& F K b (fun i => a.testBit i))
          - mu * U K b (fun i => a.testBit i)) / 2 ^ (j * b) % 2 ^ b
        = if a.testBit j then delta j - o j - mu else 0 :=
  lemmaS_field K b mu (fun i => a.testBit i) delta o hD hO hH

/-! ### Crop form -/

theorem crop_split (K b c : ℕ) (act : ℕ → Bool) (delta : ℕ → ℕ)
    (hC : ∀ i < K, act i = true → c ≤ delta i) :
    pack K b (fun i => if act i then delta i else 0)
      = pack K b (fun i => if act i then delta i - c else 0) + c * U K b act := by
  have h := pack_split K b c (fun i => if act i then delta i else 0)
    (fun i => if act i then delta i - c else 0) (fun _ => 0) (fun i => if act i then 1 else 0)
    (by
      intro i hi
      have h := hC i hi
      cases hact : act i
      · simp
      · have hle := h hact
        simp only [↓reduceIte]
        omega)
  have hz : pack K b (fun _ => 0) = 0 := by simp [pack]
  rw [hz, add_zero] at h
  exact h

theorem crop_no_underflow (K b c : ℕ) (act : ℕ → Bool) (delta : ℕ → ℕ)
    (hD : ∀ i < K, delta i < 2 ^ b) (hC : ∀ i < K, act i = true → c ≤ delta i) :
    c * U K b act ≤ pack K b delta &&& F K b act := by
  rw [and_F K b act delta hD]
  have h := crop_split K b c act delta hC
  omega

/-- Crop form of the active-mask rule. -/
theorem crop_nat (K b c : ℕ) (act : ℕ → Bool) (delta : ℕ → ℕ)
    (hD : ∀ i < K, delta i < 2 ^ b) (hC : ∀ i < K, act i = true → c ≤ delta i) :
    (pack K b delta &&& F K b act) - c * U K b act
      = pack K b (fun i => if act i then delta i - c else 0) := by
  rw [and_F K b act delta hD]
  have h := crop_split K b c act delta hC
  omega

theorem crop_field (K b c : ℕ) (act : ℕ → Bool) (delta : ℕ → ℕ)
    (hD : ∀ i < K, delta i < 2 ^ b) (hC : ∀ i < K, act i = true → c ≤ delta i) :
    ∀ j < K, ((pack K b delta &&& F K b act) - c * U K b act) / 2 ^ (j * b) % 2 ^ b
      = if act j then delta j - c else 0 := by
  intro j hj
  rw [crop_nat K b c act delta hD hC]
  refine pack_field b K _ ?_ j hj
  intro i hi
  have := hD i hi
  split <;> omega

/-! ### Masking `delta` is not needed for the subtraction itself -/

/-- With `delta` left unmasked (gap masked, active repunit) the subtraction is still exact:
active fields get the scalar difference, inactive fields keep `delta i`. -/
theorem unmasked_delta_nat (K b mu : ℕ) (act : ℕ → Bool) (delta o : ℕ → ℕ)
    (hO : ∀ i < K, o i < 2 ^ b)
    (hH : ∀ i < K, act i = true → o i + mu ≤ delta i) :
    pack K b delta - (pack K b o &&& F K b act) - mu * U K b act
      = pack K b (fun i => if act i then delta i - o i - mu else delta i) := by
  rw [and_F K b act o hO]
  have h := pack_split K b mu delta (fun i => if act i then delta i - o i - mu else delta i)
    (fun i => if act i then o i else 0) (fun i => if act i then 1 else 0)
    (by
      intro i hi
      have h := hH i hi
      cases hact : act i
      · simp
      · have hle := h hact
        simp only [↓reduceIte]
        omega)
  unfold U
  omega

theorem unmasked_delta_field (K b mu : ℕ) (act : ℕ → Bool) (delta o : ℕ → ℕ)
    (hD : ∀ i < K, delta i < 2 ^ b) (hO : ∀ i < K, o i < 2 ^ b)
    (hH : ∀ i < K, act i = true → o i + mu ≤ delta i) :
    ∀ j < K,
      (pack K b delta - (pack K b o &&& F K b act) - mu * U K b act) / 2 ^ (j * b) % 2 ^ b
        = if act j then delta j - o j - mu else delta j := by
  intro j hj
  rw [unmasked_delta_nat K b mu act delta o hO hH]
  refine pack_field b K _ ?_ j hj
  intro i hi
  have := hD i hi
  split <;> omega

/-! ### Concrete instances: the gap mask and the active repunit are needed

Two lanes, `b = 4`, `mu = 2`, mask `10` (lane 1 active, lane 0 inactive). -/

/-- Lane 1 is the only active lane. -/
def act10 : ℕ → Bool := fun i => decide (i = 1)

/-- delta fields `[0, 5]` (lane 0 first). -/
def dEx : ℕ → ℕ := fun i => if i = 0 then 0 else 5

/-- gap fields `[3, 1]`: lane 0 is inactive garbage, lane 1 satisfies (H): `1 + 2 ≤ 5`. -/
def oEx : ℕ → ℕ := fun i => if i = 0 then 3 else 1

/-- The rule gives the correct active field: `5 - 1 - 2 = 2`. -/
theorem active_rule_on_example :
    ((pack 2 4 dEx &&& F 2 4 act10) - (pack 2 4 oEx &&& F 2 4 act10) - 2 * U 2 4 act10)
      / 2 ^ (1 * 4) % 2 ^ 4 = 2 := by
  decide

/-- Dropping the gap mask: the inactive gap `3` borrows from the active lane, which reads `1`
instead of `2`. -/
theorem gap_mask_needed :
    ((pack 2 4 dEx &&& F 2 4 act10) - pack 2 4 oEx - 2 * U 2 4 act10)
      / 2 ^ (1 * 4) % 2 ^ 4 = 1 := by
  decide

/-- Using the full repunit (all lanes) for `mu`, with both words masked: the active lane reads
`1` instead of `2`.  (With gap `0` this is the note's example `[0,5]`, wrong `2`, right `3`;
see `active_repunit_needed_note`.) -/
theorem active_repunit_needed :
    ((pack 2 4 dEx &&& F 2 4 act10) - (pack 2 4 oEx &&& F 2 4 act10)
        - 2 * U 2 4 (fun _ => true)) / 2 ^ (1 * 4) % 2 ^ 4 = 1 := by
  decide

/-- The note's example: `b = 4`, `mu = 2`, fields `[0, 5]`, mask `10`, zero gaps.  The full
repunit gives `2` in the active lane; the active repunit gives the right value `3`. -/
theorem active_repunit_needed_note :
    (pack 2 4 dEx - 2 * U 2 4 (fun _ => true)) / 2 ^ (1 * 4) % 2 ^ 4 = 2
      ∧ ((pack 2 4 dEx &&& F 2 4 act10) - 2 * U 2 4 act10) / 2 ^ (1 * 4) % 2 ^ 4 = 3 := by
  decide

end A12
end V106

#print axioms V106.A12.and_F
#print axioms V106.A12.F_eq_shift
#print axioms V106.A12.lemmaS_no_underflow
#print axioms V106.A12.lemmaS_nat
#print axioms V106.A12.lemmaS_int
#print axioms V106.A12.lemmaS_field
#print axioms V106.A12.lemmaS_lt
#print axioms V106.A12.lemmaS_field_testBit
#print axioms V106.A12.crop_no_underflow
#print axioms V106.A12.crop_nat
#print axioms V106.A12.crop_field
#print axioms V106.A12.unmasked_delta_nat
#print axioms V106.A12.unmasked_delta_field
#print axioms V106.A12.active_rule_on_example
#print axioms V106.A12.gap_mask_needed
#print axioms V106.A12.active_repunit_needed
#print axioms V106.A12.active_repunit_needed_note
