import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Finset.Card

/-!
# Claim TW (top-window lemma), explorer `bb1_rsuht`

Let `G` be a finite set of naturals, `msb n = Nat.log2 n` (the index of the top set bit),
`p` an upper bound for `msb (x ^^^ y)` over distinct pairs of `G` (e.g. the maximum),
`b ≥ 1` with `msb (x ^^^ y) ≥ p - b + 1` (as integers) for all distinct pairs.
Put `q = max 0 (p - b + 1)` (in `ℕ` this is the truncated `p + 1 - b`) and
`τ x = (x / 2^q) % 2^b`. Then `x < y ↔ τ x < τ y` for all `x, y ∈ G`, and `τ` is injective
on `G`.

The hypotheses `|G| ≥ 2`, `b ≥ 1` and "p is the maximum" are not needed: an upper bound
suffices, `b ≥ 1` follows from `p - b + 1 ≤ msb ≤ p` whenever a distinct pair exists, and for
`|G| ≤ 1` the claim is trivial. The core is the pairwise lemma `tau_lt_iff`:
whenever `q ≤ msb (x ^^^ y) < q + b` and `x ≠ y`, the window `τ` decides the comparison.
-/

namespace V64.Bb1RsuhtTW

open Nat

/-- The top window: bits `q .. q+b-1` of `x`. -/
def tau (q b x : ℕ) : ℕ := x / 2 ^ q % 2 ^ b

theorem testBit_tau (q b x i : ℕ) :
    (tau q b x).testBit i = (decide (i < b) && x.testBit (i + q)) := by
  simp [tau, testBit_mod_two_pow, testBit_div_two_pow]

/-- Pairwise core: if `x ≠ y` and the top differing bit `m = log2 (x ^^^ y)` lies in the
window `[q, q + b)`, then `x < y ↔ τ x < τ y`. -/
theorem tau_lt_iff {x y q b : ℕ} (hxy : x ≠ y) (hq : q ≤ (x ^^^ y).log2)
    (hb : (x ^^^ y).log2 < q + b) : x < y ↔ tau q b x < tau q b y := by
  set m := (x ^^^ y).log2 with hmdef
  have hz : x ^^^ y ≠ 0 := by
    intro h
    apply hxy
    apply Nat.eq_of_testBit_eq
    intro i
    have := congrArg (fun n => n.testBit i) h
    simp only [testBit_xor, zero_testBit] at this
    cases hx : x.testBit i <;> cases hy : y.testBit i <;> simp_all
  have htop : (x.testBit m ^^ y.testBit m) = true := by
    have := testBit_log2 hz
    rw [testBit_xor] at this
    exact this
  have habove : ∀ j, m < j → x.testBit j = y.testBit j := by
    intro j hj
    have hlt : x ^^^ y < 2 ^ j :=
      lt_of_lt_of_le lt_log2_self (Nat.pow_le_pow_right (by decide) hj)
    have := testBit_lt_two_pow hlt
    rw [testBit_xor] at this
    cases hx : x.testBit j <;> cases hy : y.testBit j <;> simp_all
  have tabove : ∀ j, m - q < j → (tau q b x).testBit j = (tau q b y).testBit j := by
    intro j hj
    rw [testBit_tau, testBit_tau, habove (j + q) (by omega)]
  have tx : (tau q b x).testBit (m - q) = x.testBit m := by
    rw [testBit_tau]
    have h1 : m - q < b := by omega
    have h2 : m - q + q = m := by omega
    simp [h1, h2]
  have ty : (tau q b y).testBit (m - q) = y.testBit m := by
    rw [testBit_tau]
    have h1 : m - q < b := by omega
    have h2 : m - q + q = m := by omega
    simp [h1, h2]
  cases hx : x.testBit m <;> cases hy : y.testBit m <;> rw [hx, hy] at htop <;>
    simp at htop
  · -- x has 0, y has 1 at bit m
    have h1 : x < y := lt_of_testBit m hx hy habove
    have h2 : tau q b x < tau q b y :=
      lt_of_testBit (m - q) (tx.trans hx) (ty.trans hy) tabove
    exact ⟨fun _ => h2, fun _ => h1⟩
  · -- x has 1, y has 0 at bit m
    have h1 : y < x := lt_of_testBit m hy hx (fun j hj => (habove j hj).symm)
    have h2 : tau q b y < tau q b x :=
      lt_of_testBit (m - q) (ty.trans hy) (tx.trans hx) (fun j hj => (tabove j hj).symm)
    exact ⟨fun h => absurd h1 (Nat.lt_asymm h), fun h => absurd h2 (Nat.lt_asymm h)⟩

/-- Claim TW. `q = p + 1 - b` in `ℕ` equals `max 0 (p - b + 1)`. -/
theorem top_window (G : Finset ℕ) (p b : ℕ)
    (hmax : ∀ x ∈ G, ∀ y ∈ G, x ≠ y → (x ^^^ y).log2 ≤ p)
    (hmin : ∀ x ∈ G, ∀ y ∈ G, x ≠ y → (p : ℤ) - b + 1 ≤ ((x ^^^ y).log2 : ℤ)) :
    ∀ x ∈ G, ∀ y ∈ G, x < y ↔ tau (p + 1 - b) b x < tau (p + 1 - b) b y := by
  intro x hx y hy
  by_cases hxy : x = y
  · subst hxy; simp
  have h1 := hmax x hx y hy hxy
  have h2 := hmin x hx y hy hxy
  exact tau_lt_iff hxy (by omega) (by omega)

/-- `q` is literally `max 0 (p - b + 1)` computed in `ℤ`. -/
theorem q_eq_max (p b : ℕ) : ((p + 1 - b : ℕ) : ℤ) = max 0 ((p : ℤ) - b + 1) := by
  omega

/-- In particular `τ` is injective on `G`. -/
theorem top_window_injOn (G : Finset ℕ) (p b : ℕ)
    (hmax : ∀ x ∈ G, ∀ y ∈ G, x ≠ y → (x ^^^ y).log2 ≤ p)
    (hmin : ∀ x ∈ G, ∀ y ∈ G, x ≠ y → (p : ℤ) - b + 1 ≤ ((x ^^^ y).log2 : ℤ)) :
    Set.InjOn (tau (p + 1 - b) b) (G : Set ℕ) := by
  intro x hx y hy hxy
  have h := top_window G p b hmax hmin
  rcases lt_trichotomy x y with hlt | heq | hgt
  · have := (h x hx y hy).mp hlt; omega
  · exact heq
  · have := (h y hy x hx).mp hgt; omega

end V64.Bb1RsuhtTW

#print axioms V64.Bb1RsuhtTW.tau_lt_iff
#print axioms V64.Bb1RsuhtTW.top_window
#print axioms V64.Bb1RsuhtTW.top_window_injOn
#print axioms V64.Bb1RsuhtTW.q_eq_max
