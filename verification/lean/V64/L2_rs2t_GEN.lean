import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Lemma GEN (v64 / rs2t): the generous shape game has value (d+1)/2

Generous shape game: a uniform `d`-bit string; a query of length `r` (`1 ≤ r ≤ d`) reveals
`R = min(lcp+1, r)` bits, so `P(R = k) = 2^-k` for `1 ≤ k < r` and `P(R = r) = 2^-(r-1)`.
The remaining unknown bits are again uniform, so the optimal expected number of queries `V`
satisfies the Bellman equation

  `V 0 = 0`,   `V d = min_{1 ≤ r ≤ d} Q V d r`  (d ≥ 1), where
  `Q V d r = 1 + ∑_{k=1}^{r-1} 2^-k V(d-k) + 2^-(r-1) V(d-r)`.

We formalize the deterministic core: the law of `R` sums to one, and every solution of the
Bellman equation equals `(d+1)/2` for `d ≥ 1`; moreover `r = d` is the unique minimizer and
`Q V d r = (d+1)/2 + 2^-r` for every `1 ≤ r < d`.  The probabilistic modelling (that the game
state is Markov in the number of unknown bits, and the law of `R`) is not formalized.

Indexing: the sum over `k = 1, …, r-1` is written as `∑ j ∈ range (r-1)` with `k = j+1`.
-/

open Finset

namespace RS2TGen

/-- Probability `P_r(R = k)` of revealing exactly `k` bits with a query of length `r`. -/
def prob (r k : ℕ) : ℚ :=
  if k < r then (1/2 : ℚ) ^ k else (1/2 : ℚ) ^ (r - 1)

/-- The law of `R` is a probability distribution on `{1, …, r}` (for `r ≥ 1`):
`∑_{k=1}^{r-1} 2^-k + 2^-(r-1) = 1`. -/
theorem prob_sum (r : ℕ) (hr : 1 ≤ r) :
    ∑ j ∈ range (r - 1), prob r (j + 1) + prob r r = 1 := by
  have key : ∀ m : ℕ, ∑ j ∈ range m, (1/2 : ℚ) ^ (j + 1) + (1/2 : ℚ) ^ m = 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ]
      linear_combination ih
  have h1 : ∑ j ∈ range (r - 1), prob r (j + 1) = ∑ j ∈ range (r - 1), (1/2 : ℚ) ^ (j + 1) := by
    apply sum_congr rfl
    intro j hj
    rw [mem_range] at hj
    simp only [prob]
    rw [if_pos (by omega)]
  rw [h1]
  simp only [prob, lt_irrefl, if_false]
  exact key (r - 1)

/-- Expected cost (one query plus continuation) of using query length `r` with `d` unknown
bits, given continuation values `W`. -/
def Q (W : ℕ → ℚ) (d r : ℕ) : ℚ :=
  1 + ∑ j ∈ range (r - 1), (1/2 : ℚ) ^ (j + 1) * W (d - (j + 1)) + (1/2 : ℚ) ^ (r - 1) * W (d - r)

/-- Telescoping identity: `∑_{k=1}^{m} 2^-k (x-k) + 2^-m (x-(m+1)) = x - 2 + 2^-m`. -/
lemma tele (x : ℚ) (m : ℕ) :
    ∑ j ∈ range m, (1/2 : ℚ) ^ (j + 1) * (x - (j + 1)) + (1/2 : ℚ) ^ m * (x - (m + 1))
      = x - 2 + (1/2 : ℚ) ^ m := by
  induction m with
  | zero => simp; ring
  | succ m ih =>
    rw [sum_range_succ]
    push_cast
    linear_combination ih

/-- Evaluation of `Q` when the continuation values below `d` are `(j+1)/2` (and `W 0 = 0`). -/
lemma Q_eval (W : ℕ → ℚ) (d r : ℕ) (hr1 : 1 ≤ r) (hrd : r ≤ d) (h0 : W 0 = 0)
    (hW : ∀ j, 1 ≤ j → j < d → W j = ((j : ℚ) + 1) / 2) :
    Q W d r = ((d : ℚ) + 1) / 2 + if r < d then (1/2 : ℚ) ^ r else 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  simp only [Q, Nat.add_sub_cancel]
  have hs : ∑ j ∈ range m, (1/2 : ℚ) ^ (j + 1) * W (d - (j + 1))
      = (1/2 : ℚ) * ∑ j ∈ range m, (1/2 : ℚ) ^ (j + 1) * (((d : ℚ) + 1) - (j + 1)) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    rw [mem_range] at hj
    rw [hW (d - (j + 1)) (by omega) (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [hs]
  have ht := tele ((d : ℚ) + 1) m
  by_cases hlt : m + 1 < d
  · rw [if_pos hlt, hW (d - (m + 1)) (by omega) (by omega), Nat.cast_sub (by omega)]
    push_cast
    rw [pow_succ]
    linear_combination (1/2 : ℚ) * ht
  · have hd : d = m + 1 := by omega
    rw [if_neg hlt, hd, Nat.sub_self, h0]
    subst hd
    push_cast at ht ⊢
    linear_combination (1/2 : ℚ) * ht

/-- The closed form `V 0 = 0`, `V d = (d+1)/2` for `d ≥ 1`. -/
def V (d : ℕ) : ℚ := if d = 0 then 0 else ((d : ℚ) + 1) / 2

lemma V_pos_eq (j : ℕ) (hj : 1 ≤ j) : V j = ((j : ℚ) + 1) / 2 := by
  simp [V, show j ≠ 0 by omega]

/-- `r = d` achieves `(d+1)/2`. -/
theorem Q_V_full (d : ℕ) (hd : 1 ≤ d) : Q V d d = V d := by
  rw [Q_eval V d d hd le_rfl (by simp [V]) (fun j hj _ => V_pos_eq j hj), if_neg (lt_irrefl _),
    V_pos_eq d hd]
  ring

/-- Every shorter query length `r < d` costs exactly `2^-r` more. -/
theorem Q_V_short (d r : ℕ) (hr1 : 1 ≤ r) (hrd : r < d) :
    Q V d r = V d + (1/2 : ℚ) ^ r := by
  rw [Q_eval V d r hr1 hrd.le (by simp [V]) (fun j hj _ => V_pos_eq j hj), if_pos hrd,
    V_pos_eq d (by omega)]

/-- `V` solves the Bellman equation, and `r = d` is the unique optimal query length. -/
theorem V_bellman (d : ℕ) (hd : 1 ≤ d) :
    (∀ r, 1 ≤ r → r ≤ d → V d ≤ Q V d r) ∧ Q V d d = V d ∧
      (∀ r, 1 ≤ r → r ≤ d → Q V d r = V d → r = d) := by
  refine ⟨fun r hr1 hrd => ?_, Q_V_full d hd, fun r hr1 hrd heq => ?_⟩
  · rcases lt_or_eq_of_le hrd with h | h
    · rw [Q_V_short d r hr1 h]
      have : (0 : ℚ) < (1/2) ^ r := by positivity
      linarith
    · rw [h, Q_V_full d hd]
  · by_contra hne
    have h := Q_V_short d r hr1 (lt_of_le_of_ne hrd hne)
    have : (0 : ℚ) < (1/2) ^ r := by positivity
    linarith

/-- **Lemma GEN.** Any solution `W` of the Bellman equation of the generous game
(`W 0 = 0`; for `d ≥ 1`, `W d ≤ Q W d r` for all `1 ≤ r ≤ d` and equality for some such `r`)
satisfies `W d = (d+1)/2` for `d ≥ 1`, and the only optimal query length is `r = d`; every
`1 ≤ r < d` costs exactly `(d+1)/2 + 2^-r`. -/
theorem gen_value (W : ℕ → ℚ) (h0 : W 0 = 0)
    (hle : ∀ d r, 1 ≤ d → 1 ≤ r → r ≤ d → W d ≤ Q W d r)
    (hex : ∀ d, 1 ≤ d → ∃ r, 1 ≤ r ∧ r ≤ d ∧ W d = Q W d r) :
    ∀ d, 1 ≤ d →
      W d = ((d : ℚ) + 1) / 2 ∧
      Q W d d = W d ∧
      (∀ r, 1 ≤ r → r < d → Q W d r = W d + (1/2 : ℚ) ^ r) ∧
      (∀ r, 1 ≤ r → r ≤ d → Q W d r = W d → r = d) := by
  have hval : ∀ d, 1 ≤ d → W d = ((d : ℚ) + 1) / 2 := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro hd
      have hW : ∀ j, 1 ≤ j → j < d → W j = ((j : ℚ) + 1) / 2 := fun j hj hjd => ih j hjd hj
      obtain ⟨r, hr1, hrd, heq⟩ := hex d hd
      have hfull := hle d d hd hd le_rfl
      rw [Q_eval W d d hd le_rfl h0 hW, if_neg (lt_irrefl _)] at hfull
      rw [heq, Q_eval W d r hr1 hrd h0 hW] at hfull ⊢
      split_ifs at hfull ⊢ with h
      · have : (0 : ℚ) < (1/2) ^ r := by positivity
        linarith
      · ring
  intro d hd
  have hW : ∀ j, 1 ≤ j → j < d → W j = ((j : ℚ) + 1) / 2 := fun j hj _ => hval j hj
  have hWd := hval d hd
  refine ⟨hWd, ?_, ?_, ?_⟩
  · rw [Q_eval W d d hd le_rfl h0 hW, if_neg (lt_irrefl _), hWd]
    ring
  · intro r hr1 hrd
    rw [Q_eval W d r hr1 hrd.le h0 hW, if_pos hrd, hWd]
  · intro r hr1 hrd heq
    by_contra hne
    have hlt : r < d := lt_of_le_of_ne hrd hne
    rw [Q_eval W d r hr1 hrd h0 hW, if_pos hlt, hWd] at heq
    have : (0 : ℚ) < (1/2) ^ r := by positivity
    linarith

/-- The closed form `V` is such a solution, so the hypotheses of `gen_value` are consistent. -/
theorem V_is_solution :
    V 0 = 0 ∧ (∀ d r, 1 ≤ d → 1 ≤ r → r ≤ d → V d ≤ Q V d r) ∧
      (∀ d, 1 ≤ d → ∃ r, 1 ≤ r ∧ r ≤ d ∧ V d = Q V d r) :=
  ⟨by simp [V], fun d r hd hr1 hrd => (V_bellman d hd).1 r hr1 hrd,
    fun d hd => ⟨d, hd, le_rfl, (Q_V_full d hd).symm⟩⟩

end RS2TGen

#print axioms RS2TGen.prob_sum
#print axioms RS2TGen.gen_value
#print axioms RS2TGen.V_bellman
#print axioms RS2TGen.V_is_solution
