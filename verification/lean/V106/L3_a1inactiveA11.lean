import Mathlib

/-!
# V106, auditor `a1_inactive`, item A1.1: (P6) all-active packed subtraction has no cross-field borrow

Lemma S of the audit note with the FULL active mask (all `K` lanes active).

Setting.  `K` lanes at pitch `b`.  A packed vector with fields `c 0, …, c (K-1)` is the natural
number `pack K b c = ∑_{i<K} c i * 2^(i*b)`.  `repunit K b = ∑_{i<K} 2^(i*b)` is `U_b` for the
full mask and `(2^b - 1) * repunit K b = 2^(K*b) - 1` is the full field mask `F_b`.

Hypothesis (H), all lanes: `o i + mu ≤ delta i` for every `i < K`.
Field hypothesis: `delta i < 2^b` for every `i < K` (the delta vector is a genuine packed vector).
No bound on `o i` or `mu` is assumed separately; (H) and the field hypothesis imply them.

Main statements.

* `packed_sub_no_underflow` : `pack o + mu * repunit ≤ pack delta` (the subtraction never goes
  below zero, so nothing is borrowed from above the vector).
* `packed_sub_nat` : in `ℕ` (truncated subtraction),
  `pack delta - pack o - mu * repunit = pack (fun i => delta i - o i - mu)`.
* `packed_sub_int` : the same identity in `ℤ` with ordinary subtraction, the right side being
  `∑ (delta i - o i - mu) 2^(ib)` with integer coefficients.
* `packed_sub_coeff_lt` : each coefficient `delta i - o i - mu` is in `[0, 2^b)`.
* `packed_sub_field` : field `j` of the result, `(result / 2^(j*b)) % 2^b`, equals the scalar
  `delta j - o j - mu`, for every `j < K`  (digit uniqueness: the right side is its own
  base-`2^b` expansion).
* `packed_sub_lt` : the result is below `2^(K*b)`, i.e. it stays inside the `K`-field vector.
* `packed_sub_word` : the same field statement for a machine word of any width `w ≥ K*b`,
  where the subtraction is performed modulo `2^w` on integers.
* `full_mask_eq`, `and_full_mask` : `(2^b - 1) * repunit K b = 2^(K*b) - 1`, and ANDing a packed
  vector of `b`-bit fields with it changes nothing (so "`delta AND F_b`" is `delta` when all
  lanes are active).

Not in this file: partial active masks, the crop form, the context/label append (Lemma C),
any table, cost or running-time statement.  This is a component identity only.
-/

open Finset

namespace V106

/-- Packed vector of `K` fields at pitch `b`. -/
def pack (K b : ℕ) (c : ℕ → ℕ) : ℕ := ∑ i ∈ range K, c i * 2 ^ (i * b)

/-- Full repunit `U_b`: a one in the low bit of each of the `K` fields. -/
def repunit (K b : ℕ) : ℕ := ∑ i ∈ range K, 2 ^ (i * b)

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

/-- The linear identity behind Lemma S (no truncation anywhere). -/
theorem pack_split (K b mu : ℕ) (delta o : ℕ → ℕ) (hH : ∀ i < K, o i + mu ≤ delta i) :
    pack K b delta
      = pack K b (fun i => delta i - o i - mu) + pack K b o + mu * repunit K b := by
  unfold pack repunit
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have hle := hH i (Finset.mem_range.mp hi)
  obtain ⟨d, hd⟩ : ∃ d, delta i = d + o i + mu := ⟨delta i - o i - mu, by omega⟩
  have hd' : delta i - o i - mu = d := by omega
  show delta i * 2 ^ (i * b)
      = (delta i - o i - mu) * 2 ^ (i * b) + o i * 2 ^ (i * b) + mu * 2 ^ (i * b)
  rw [hd', hd]
  ring

/-- No underflow: the subtrahend never exceeds the minuend. -/
theorem packed_sub_no_underflow (K b mu : ℕ) (delta o : ℕ → ℕ)
    (hH : ∀ i < K, o i + mu ≤ delta i) :
    pack K b o + mu * repunit K b ≤ pack K b delta := by
  have h := pack_split K b mu delta o hH
  omega

/-- Lemma S, full mask, in `ℕ` (truncated subtraction). -/
theorem packed_sub_nat (K b mu : ℕ) (delta o : ℕ → ℕ)
    (hH : ∀ i < K, o i + mu ≤ delta i) :
    pack K b delta - pack K b o - mu * repunit K b
      = pack K b (fun i => delta i - o i - mu) := by
  have h := pack_split K b mu delta o hH
  omega

/-- Lemma S, full mask, as an integer identity with integer coefficients. -/
theorem packed_sub_int (K b mu : ℕ) (delta o : ℕ → ℕ)
    (hH : ∀ i < K, o i + mu ≤ delta i) :
    (pack K b delta : ℤ) - (pack K b o : ℤ) - (mu : ℤ) * (repunit K b : ℤ)
      = ∑ i ∈ range K, ((delta i : ℤ) - (o i : ℤ) - (mu : ℤ)) * 2 ^ (i * b) := by
  have h := pack_split K b mu delta o hH
  have hz : (pack K b delta : ℤ)
      = (pack K b (fun i => delta i - o i - mu) : ℤ) + (pack K b o : ℤ)
        + (mu : ℤ) * (repunit K b : ℤ) := by exact_mod_cast h
  have hr : (pack K b (fun i => delta i - o i - mu) : ℤ)
      = ∑ i ∈ range K, ((delta i : ℤ) - (o i : ℤ) - (mu : ℤ)) * 2 ^ (i * b) := by
    unfold pack
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hle := hH i (Finset.mem_range.mp hi)
    have hc : ((delta i - o i - mu : ℕ) : ℤ) = (delta i : ℤ) - (o i : ℤ) - (mu : ℤ) := by
      omega
    rw [Nat.cast_mul, hc]
    push_cast
    ring
  rw [hz, hr]
  ring

/-- Each coefficient of the result lies in `[0, 2^b)` (nonnegativity is `ℕ`-typing plus (H)). -/
theorem packed_sub_coeff_lt (K b mu : ℕ) (delta o : ℕ → ℕ)
    (hF : ∀ i < K, delta i < 2 ^ b) :
    ∀ i < K, delta i - o i - mu < 2 ^ b := by
  intro i hi
  have := hF i hi
  omega

/-- Field `j` of the packed difference is the scalar difference. -/
theorem packed_sub_field (K b mu : ℕ) (delta o : ℕ → ℕ)
    (hH : ∀ i < K, o i + mu ≤ delta i) (hF : ∀ i < K, delta i < 2 ^ b) :
    ∀ j < K, (pack K b delta - pack K b o - mu * repunit K b) / 2 ^ (j * b) % 2 ^ b
      = delta j - o j - mu := by
  intro j hj
  rw [packed_sub_nat K b mu delta o hH]
  exact pack_field b K _ (packed_sub_coeff_lt K b mu delta o hF) j hj

/-- The packed difference stays inside the `K`-field vector. -/
theorem packed_sub_lt (K b mu : ℕ) (delta o : ℕ → ℕ)
    (hH : ∀ i < K, o i + mu ≤ delta i) (hF : ∀ i < K, delta i < 2 ^ b) :
    pack K b delta - pack K b o - mu * repunit K b < 2 ^ (K * b) := by
  rw [packed_sub_nat K b mu delta o hH]
  exact pack_lt b _ K (packed_sub_coeff_lt K b mu delta o hF)

/-- Machine-word form: for any word width `w ≥ K*b`, the wrap-around (mod `2^w`) integer
subtraction returns exactly the vector of scalar differences. -/
theorem packed_sub_word (K b mu w : ℕ) (delta o : ℕ → ℕ)
    (hH : ∀ i < K, o i + mu ≤ delta i) (hF : ∀ i < K, delta i < 2 ^ b) (hw : K * b ≤ w) :
    ((pack K b delta : ℤ) - (pack K b o : ℤ) - (mu : ℤ) * (repunit K b : ℤ)) % (2 : ℤ) ^ w
      = (pack K b (fun i => delta i - o i - mu) : ℤ) := by
  have h := pack_split K b mu delta o hH
  have hz : (pack K b delta : ℤ)
      = (pack K b (fun i => delta i - o i - mu) : ℤ) + (pack K b o : ℤ)
        + (mu : ℤ) * (repunit K b : ℤ) := by exact_mod_cast h
  have hlt : pack K b (fun i => delta i - o i - mu) < 2 ^ w :=
    lt_of_lt_of_le (pack_lt b _ K (packed_sub_coeff_lt K b mu delta o hF))
      (Nat.pow_le_pow_right (by norm_num) hw)
  have hlt' : (pack K b (fun i => delta i - o i - mu) : ℤ) < (2 : ℤ) ^ w := by
    exact_mod_cast hlt
  have he : (pack K b delta : ℤ) - (pack K b o : ℤ) - (mu : ℤ) * (repunit K b : ℤ)
      = (pack K b (fun i => delta i - o i - mu) : ℤ) := by rw [hz]; ring
  rw [he]
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) hlt'

/-- The full field mask: `(2^b - 1) * U_b = 2^(K*b) - 1`. -/
theorem full_mask_eq (K b : ℕ) : (2 ^ b - 1) * repunit K b = 2 ^ (K * b) - 1 := by
  obtain ⟨m, hm⟩ : ∃ m, 2 ^ b = m + 1 :=
    ⟨2 ^ b - 1, by have : 0 < 2 ^ b := Nat.pos_of_ne_zero (by positivity); omega⟩
  have key : ∀ K : ℕ, m * repunit K b + 1 = 2 ^ (K * b) := by
    intro K
    induction K with
    | zero => simp [repunit]
    | succ K ih =>
      have hstep : repunit (K + 1) b = repunit K b + 2 ^ (K * b) := by
        unfold repunit; rw [Finset.sum_range_succ]
      have hp : 2 ^ ((K + 1) * b) = 2 ^ b * 2 ^ (K * b) := by ring
      rw [hstep, hp, hm, ← ih]
      ring
  have h := key K
  have hm' : 2 ^ b - 1 = m := by omega
  rw [hm']
  omega

/-- With all lanes active, ANDing a vector of `b`-bit fields with the full mask is the
identity. -/
theorem and_full_mask (K b : ℕ) (c : ℕ → ℕ) (hc : ∀ i < K, c i < 2 ^ b) :
    pack K b c &&& ((2 ^ b - 1) * repunit K b) = pack K b c := by
  rw [full_mask_eq, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_eq_of_lt (pack_lt b c K hc)

/-- (P6) as written in the note: `(delta AND F_b) - (o AND F_b) - mu U_b` with the full mask
has field `j` equal to `delta j - o j - mu`.  Here the gap fields are also assumed to be
`b`-bit fields, which (H) and `hF` already imply. -/
theorem P6_all_active (K b mu : ℕ) (delta o : ℕ → ℕ)
    (hH : ∀ i < K, o i + mu ≤ delta i) (hF : ∀ i < K, delta i < 2 ^ b) :
    ∀ j < K,
      ((pack K b delta &&& ((2 ^ b - 1) * repunit K b))
        - (pack K b o &&& ((2 ^ b - 1) * repunit K b))
        - mu * repunit K b) / 2 ^ (j * b) % 2 ^ b = delta j - o j - mu := by
  have hO : ∀ i < K, o i < 2 ^ b := by
    intro i hi
    have h1 := hH i hi
    have h2 := hF i hi
    omega
  rw [and_full_mask K b delta hF, and_full_mask K b o hO]
  exact packed_sub_field K b mu delta o hH hF

end V106

#print axioms V106.packed_sub_no_underflow
#print axioms V106.packed_sub_nat
#print axioms V106.packed_sub_int
#print axioms V106.packed_sub_coeff_lt
#print axioms V106.packed_sub_field
#print axioms V106.packed_sub_lt
#print axioms V106.packed_sub_word
#print axioms V106.full_mask_eq
#print axioms V106.and_full_mask
#print axioms V106.P6_all_active
