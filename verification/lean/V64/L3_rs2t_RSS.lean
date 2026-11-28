import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.Interval.Finset.SuccPred

/-!
# Claim R+SS (v64 / rs2t): superincreasing leaf positions, and the a_1 reduction

Part SS (abstract).  A shape is `c : ℕ → Bool` (only `c 2, …, c L` matter, `true` = slot 1).
* `aDown c L k` is the P2 recursion `a_L = 0`, `a_(s-1) = a_s + 1 + c_s (2^(s-1) - 1)`, written
  with `k = L - s`; `aDown_unroll` shows it unrolls to
  `a1 L c = (L-1) + ∑_{s=2}^{L} c_s (2^(s-1)-1)`.
* `a1_lt_iff_lex`: `a1` is strictly increasing for the lexicographic order of `(c_L, …, c_2)`
  (and only then is it smaller); `a1_eq_iff`: it is injective on shapes.
* `a1_add_tail`, `T_eq`: `T = mu ∑_s (1-c_s)(2^(s-1)-1) = mu (B - 1 - a1)` with `B = 2^L - 1`.

Part R (concrete deterministic model of an RS2T key layout).  `blk I n q p` is the block string
(blocks = band values in `V`) of the key with path `p` (band values from the root, length `n+1`,
so `L = n+1`) inside the unit named by the path prefix `q`.  A unit of scale `s ≥ 2` is its band
block followed either by sub-unit ++ tail (slot 0) or fill ++ sub-unit (slot 1); slot choices
`I.c`, fills `I.fill` (per unit and leaf) and tails `I.tail` (per key) are arbitrary.
We prove:
* `band_lemma`/`key_band1`: the key with path `U ++ [e]` is `pre U ++ e :: r`, where the prefix
  `pre U` depends only on the scale-1 unit `U`; `a1Of_eq_a1`: `|pre U|` is the SS formula of the
  key's shape; `tail_length`: the number of blocks after band_1 is `∑ (1-c_s)(2^(s-1)-1)`.
* `diff_unit_first_diff` (Lemma CP / Prop. V): keys of different scale-1 units first differ at a
  block strictly before band_1 of either key.
* `group_iff` : the hash group `(a_1(x), top_{a_1(x)}(x))` of two keys coincides iff they lie in
  the same scale-1 unit (groups = units).
* `key_order_iff` : key order (lexicographic on blocks = numeric order) is: unit order (order of
  the unit paths, i.e. of any representatives), then order of the band_1 block `e = g_1`.
  This is exactly the correctness of "sort one representative per group, bucket each group by
  block a_1, concatenate".
* `same_unit_first_diff`: two distinct keys of one unit first differ exactly at block `a_1`
  (the converse direction: sorted neighbours in one unit reveal `a_1` by the first difference).

Not formalized: hashing, the expected running time `O(n)` (which, per the skeptic correction,
needs `2^mu = Ω(log n)`/`Ω(lambda)` for the representative comparison sort to be `O(n)`),
the `O(n)` verification pass, and the Las Vegas fallback.  These are standard algorithmic
costs resting on the combinatorial facts proved here.
-/

open Finset

namespace RS2TSS

/-! ## Part SS -/

/-- weight of the slot bit `c_s`: `2^(s-1) - 1` blocks. -/
def wt (s : ℕ) : ℕ := 2 ^ (s - 1) - 1

/-- `∑_{s=2}^{m} c_s wt s`. -/
def S (m : ℕ) (c : ℕ → Bool) : ℕ := ∑ s ∈ Icc 2 m, (if c s then wt s else 0)

/-- block index of band_1: `(L-1) + ∑_{s=2}^{L} c_s (2^(s-1)-1)`. -/
def a1 (L : ℕ) (c : ℕ → Bool) : ℕ := (L - 1) + S L c

/-- number of tail blocks `∑_{s=2}^{L} (1-c_s)(2^(s-1)-1)`. -/
def tailBlocks (L : ℕ) (c : ℕ → Bool) : ℕ := ∑ s ∈ Icc 2 L, (if c s then 0 else wt s)

/-- tail length in bits. -/
def T (mu L : ℕ) (c : ℕ → Bool) : ℕ := mu * tailBlocks L c

/-- Lemma P2 recursion with `k = L - s`: `aDown c L k = a_(L-k)`. -/
def aDown (c : ℕ → Bool) (L : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => aDown c L k + 1 + (if c (L - k) then wt (L - k) else 0)

/-- Lexicographic order on `(c_L, …, c_2)`: first difference (from the top) at `t`, `c_t = 0 < 1 = c'_t`. -/
def LexLt (L : ℕ) (c c' : ℕ → Bool) : Prop :=
  ∃ t, 2 ≤ t ∧ t ≤ L ∧ (∀ s, t < s → s ≤ L → c s = c' s) ∧ c t = false ∧ c' t = true

/-- Shapes agree on all relevant scales. -/
def Agree (L : ℕ) (c c' : ℕ → Bool) : Prop := ∀ s, 2 ≤ s → s ≤ L → c s = c' s

theorem sum_wt (t : ℕ) : ∑ s ∈ Icc 2 t, wt s + t + 1 = 2 ^ t := by
  induction t with
  | zero => rw [Finset.Icc_eq_empty (by omega)]; simp
  | succ t ih =>
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · rw [Finset.Icc_eq_empty (by omega)]; simp
    · rw [Finset.sum_Icc_succ_top (by omega)]
      have hw : wt (t + 1) = 2 ^ t - 1 := by simp [wt]
      have h1 : 1 ≤ 2 ^ t := Nat.one_le_two_pow
      rw [hw, pow_succ]
      omega

theorem S_succ (m : ℕ) (hm : 1 ≤ m) (c : ℕ → Bool) :
    S (m + 1) c = S m c + (if c (m + 1) then wt (m + 1) else 0) := by
  unfold S
  rw [Finset.sum_Icc_succ_top (by omega)]

theorem S_le (m : ℕ) (c : ℕ → Bool) : S m c ≤ ∑ s ∈ Icc 2 m, wt s := by
  unfold S
  apply Finset.sum_le_sum
  intro s _
  split_ifs <;> simp

/-- Superincreasing: the weight of `c_(m+1)` exceeds the total weight of all lower bits. -/
theorem S_lt_wt (m : ℕ) (hm : 1 ≤ m) (c : ℕ → Bool) : S m c < wt (m + 1) := by
  have h1 := S_le m c
  have h2 := sum_wt m
  have hw : wt (m + 1) = 2 ^ m - 1 := by simp [wt]
  rw [hw]
  omega

theorem S_congr (L : ℕ) (c c' : ℕ → Bool) (h : Agree L c c') : S L c = S L c' := by
  unfold S
  apply Finset.sum_congr rfl
  intro s hs
  rw [Finset.mem_Icc] at hs
  rw [h s hs.1 hs.2]

theorem S_lt_of_lex (L : ℕ) (c c' : ℕ → Bool) (h : LexLt L c c') : S L c < S L c' := by
  obtain ⟨t, h2, htL, hag, hc, hc'⟩ := h
  have key : ∀ k, t + k ≤ L → S (t + k) c < S (t + k) c' := by
    intro k
    induction k with
    | zero =>
      intro _
      have e1 := S_succ (t - 1) (by omega) c
      have e2 := S_succ (t - 1) (by omega) c'
      have ht : t - 1 + 1 = t := by omega
      rw [ht, hc] at e1
      rw [ht, hc'] at e2
      have := S_lt_wt (t - 1) (by omega) c
      rw [ht] at this
      simp only [Nat.add_zero]
      rw [e1, e2]
      simp
      omega
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      rw [← Nat.add_assoc, S_succ _ (by omega), S_succ _ (by omega),
        hag (t + k + 1) (by omega) (by omega)]
      omega
  have := key (L - t) (by omega)
  rwa [show t + (L - t) = L by omega] at this

theorem trichotomy (c c' : ℕ → Bool) :
    ∀ L, Agree L c c' ∨ LexLt L c c' ∨ LexLt L c' c := by
  intro L
  induction L with
  | zero => left; intro s h2 hs; omega
  | succ L ih =>
    by_cases h : c (L + 1) = c' (L + 1) ∨ L + 1 < 2
    · have ext : ∀ s, s ≤ L + 1 → ¬ s ≤ L → 2 ≤ s → c s = c' s := by
        intro s hs1 hs2 hs3
        have : s = L + 1 := by omega
        subst this
        rcases h with h | h
        · exact h
        · omega
      rcases ih with hag | ⟨t, h2, htL, hag, hc, hc'⟩ | ⟨t, h2, htL, hag, hc, hc'⟩
      · left
        intro s h2 hs
        by_cases hsL : s ≤ L
        · exact hag s h2 hsL
        · exact ext s hs hsL h2
      · right; left
        refine ⟨t, h2, by omega, ?_, hc, hc'⟩
        intro s hts hs
        by_cases hsL : s ≤ L
        · exact hag s hts hsL
        · exact ext s hs hsL (by omega)
      · right; right
        refine ⟨t, h2, by omega, ?_, hc, hc'⟩
        intro s hts hs
        by_cases hsL : s ≤ L
        · exact hag s hts hsL
        · exact (ext s hs hsL (by omega)).symm
    · push Not at h
      obtain ⟨hne, h2⟩ := h
      have vac : ∀ (d d' : ℕ → Bool) s, L + 1 < s → s ≤ L + 1 → d s = d' s := by
        intro d d' s h1 h2; omega
      cases hc : c (L + 1) <;> cases hc' : c' (L + 1)
      · rw [hc, hc'] at hne; exact absurd rfl hne
      · right; left; exact ⟨L + 1, h2, le_rfl, vac c c', hc, hc'⟩
      · right; right; exact ⟨L + 1, h2, le_rfl, vac c' c, hc', hc⟩
      · rw [hc, hc'] at hne; exact absurd rfl hne

/-- **SS, strict monotonicity**: `a1` is strictly increasing in the lex order of `(c_L..c_2)`,
and conversely `a1 c < a1 c'` only if `c <lex c'`. -/
theorem a1_lt_iff_lex (L : ℕ) (c c' : ℕ → Bool) : a1 L c < a1 L c' ↔ LexLt L c c' := by
  constructor
  · intro h
    rcases trichotomy c c' L with hag | hl | hl
    · have := S_congr L c c' hag
      unfold a1 at h; omega
    · exact hl
    · have := S_lt_of_lex L c' c hl
      unfold a1 at h; omega
  · intro h
    have := S_lt_of_lex L c c' h
    unfold a1; omega

/-- **SS, injectivity**: `a1` determines the shape `(c_L..c_2)`. -/
theorem a1_eq_iff (L : ℕ) (c c' : ℕ → Bool) : a1 L c = a1 L c' ↔ Agree L c c' := by
  constructor
  · intro h
    rcases trichotomy c c' L with hag | hl | hl
    · exact hag
    · have := (a1_lt_iff_lex L c c').2 hl; omega
    · have := (a1_lt_iff_lex L c' c).2 hl; omega
  · intro h
    unfold a1
    rw [S_congr L c c' h]

/-- **P2 unrolled**: `a_(L-k) = k + ∑_{s=L-k+1}^{L} c_s wt s`. -/
theorem aDown_eq (c : ℕ → Bool) (L : ℕ) :
    ∀ k, k + 1 ≤ L → aDown c L k = k + ∑ s ∈ Icc (L - k + 1) L, (if c s then wt s else 0) := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [Finset.Icc_eq_empty (by omega)]
    simp [aDown]
  | succ k ih =>
    intro hk
    rw [aDown, ih (by omega)]
    have hI : Icc (L - (k + 1) + 1) L = insert (L - k) (Icc (L - k + 1) L) := by
      rw [show L - (k + 1) + 1 = L - k by omega]
      exact (Finset.insert_Icc_add_one_left_eq_Icc (by omega)).symm
    rw [hI, Finset.sum_insert (by simp)]
    omega

/-- **SS formula**: the P2 recursion unrolls to `a_1 = (L-1) + ∑_{s=2}^{L} c_s(2^(s-1)-1)`. -/
theorem aDown_unroll (c : ℕ → Bool) (L : ℕ) (hL : 1 ≤ L) : aDown c L (L - 1) = a1 L c := by
  rw [aDown_eq c L (L - 1) (by omega), show L - (L - 1) + 1 = 2 by omega]
  rfl

theorem S_add_tail (L : ℕ) (c : ℕ → Bool) :
    S L c + tailBlocks L c = ∑ s ∈ Icc 2 L, wt s := by
  unfold S tailBlocks
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  split_ifs <;> simp

/-- `a_1 + (tail blocks) = B - 1`, `B = 2^L - 1` blocks per key. -/
theorem a1_add_tail (L : ℕ) (hL : 1 ≤ L) (c : ℕ → Bool) :
    a1 L c + tailBlocks L c = 2 ^ L - 2 := by
  have h1 := S_add_tail L c
  have h2 := sum_wt L
  unfold a1
  omega

/-- **SS, tail length**: `T(x) = mu ∑ (1-c_s)(2^(s-1)-1) = mu (B - 1 - a_1(x))`. -/
theorem T_eq (mu L : ℕ) (hL : 1 ≤ L) (c : ℕ → Bool) :
    T mu L c = mu * ((2 ^ L - 1) - 1 - a1 L c) := by
  unfold T
  have := a1_add_tail L hL c
  congr 1
  omega

/-- `a_1 < B`: band_1 lies inside the key. -/
theorem a1_lt_B (L : ℕ) (hL : 1 ≤ L) (c : ℕ → Bool) : a1 L c < 2 ^ L - 1 := by
  have := a1_add_tail L hL c
  have : 2 ^ 1 ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) hL
  rw [pow_one] at this
  omega

/-! ## List order: first difference -/

/-- `l` is below `l'` at their first difference (for equal lengths: lexicographic order;
for block strings: numeric order of the keys). -/
def FirstLt {α : Type} [LT α] (l l' : List α) : Prop :=
  ∃ u a b v v', l = u ++ a :: v ∧ l' = u ++ b :: v' ∧ a < b

theorem exists_first_diff {α : Type} :
    ∀ (l l' : List α), l.length = l'.length → l ≠ l' →
      ∃ u a b v v', l = u ++ a :: v ∧ l' = u ++ b :: v' ∧ a ≠ b ∧ v.length = v'.length := by
  intro l
  induction l with
  | nil => intro l' h hne; cases l' with
    | nil => exact absurd rfl hne
    | cons _ _ => simp at h
  | cons x l ih =>
    intro l' h hne
    cases l' with
    | nil => simp at h
    | cons y l' =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      by_cases hxy : x = y
      · subst hxy
        have hne' : l ≠ l' := fun e => hne (by rw [e])
        obtain ⟨u, a, b, v, v', h1, h2, hab, hv⟩ := ih l' h hne'
        exact ⟨x :: u, a, b, v, v', by simp [h1], by simp [h2], hab, hv⟩
      · exact ⟨[], x, y, l, l', rfl, rfl, hxy, h⟩

theorem getElem?_mid {α : Type} (u v : List α) (a : α) : (u ++ a :: v)[u.length]? = some a := by
  simp

theorem getElem?_pre {α : Type} (u w : List α) (i : ℕ) (hi : i < u.length) :
    (u ++ w)[i]? = u[i]? := by
  rw [List.getElem?_append_left hi]

theorem FirstLt_irrefl {α : Type} [Preorder α] (l : List α) : ¬ FirstLt l l := by
  rintro ⟨u, a, b, v, v', h1, h2, hab⟩
  rw [h1] at h2
  have := List.append_cancel_left h2
  simp only [List.cons.injEq] at this
  rw [this.1] at hab
  exact lt_irrefl _ hab

theorem FirstLt_asymm {α : Type} [Preorder α] (l l' : List α) :
    FirstLt l l' → ¬ FirstLt l' l := by
  rintro ⟨u1, a1, b1, v1, w1, h1, h1', hab1⟩ ⟨u2, a2, b2, v2, w2, h2', h2, hab2⟩
  have A1 : l[u1.length]? = some a1 := by rw [h1]; exact getElem?_mid _ _ _
  have B1 : l'[u1.length]? = some b1 := by rw [h1']; exact getElem?_mid _ _ _
  have A2 : l'[u2.length]? = some a2 := by rw [h2']; exact getElem?_mid _ _ _
  have B2 : l[u2.length]? = some b2 := by rw [h2]; exact getElem?_mid _ _ _
  rcases lt_trichotomy u1.length u2.length with hlt | heq | hgt
  · have e1 : l[u1.length]? = u2[u1.length]? := by rw [h2]; exact getElem?_pre _ _ _ hlt
    have e2 : l'[u1.length]? = u2[u1.length]? := by rw [h2']; exact getElem?_pre _ _ _ hlt
    rw [A1] at e1; rw [B1] at e2
    rw [← e2] at e1
    simp only [Option.some.injEq] at e1
    rw [e1] at hab1
    exact lt_irrefl _ hab1
  · rw [heq] at A1 B1
    rw [A1] at B2; rw [B1] at A2
    simp only [Option.some.injEq] at A2 B2
    rw [A2] at hab1; rw [← B2] at hab2
    exact lt_irrefl _ (lt_trans hab1 hab2)
  · have e1 : l[u2.length]? = u1[u2.length]? := by rw [h1]; exact getElem?_pre _ _ _ hgt
    have e2 : l'[u2.length]? = u1[u2.length]? := by rw [h1']; exact getElem?_pre _ _ _ hgt
    rw [B2] at e1; rw [A2] at e2
    rw [← e2] at e1
    simp only [Option.some.injEq] at e1
    rw [e1] at hab2
    exact lt_irrefl _ hab2

theorem FirstLt_trichotomy {α : Type} [LinearOrder α] (l l' : List α)
    (h : l.length = l'.length) : l = l' ∨ FirstLt l l' ∨ FirstLt l' l := by
  by_cases he : l = l'
  · exact Or.inl he
  · obtain ⟨u, a, b, v, v', h1, h2, hab, _⟩ := exists_first_diff l l' h he
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact Or.inr (Or.inl ⟨u, a, b, v, v', h1, h2, hlt⟩)
    · exact Or.inr (Or.inr ⟨u, b, a, v', v, h2, h1, hgt⟩)

theorem FirstLt_append {α : Type} [LT α] (l l' x y : List α) (h : FirstLt l l') :
    FirstLt (l ++ x) (l' ++ y) := by
  obtain ⟨u, a, b, v, v', h1, h2, hab⟩ := h
  exact ⟨u, a, b, v ++ x, v' ++ y, by simp [h1], by simp [h2], hab⟩

/-- Path order with the last band appended: unit order first, then the last band. -/
theorem FirstLt_snoc_iff {α : Type} [LinearOrder α] (U U' : List α) (e e' : α)
    (h : U.length = U'.length) :
    FirstLt (U ++ [e]) (U' ++ [e']) ↔ FirstLt U U' ∨ (U = U' ∧ e < e') := by
  constructor
  · intro hl
    rcases FirstLt_trichotomy U U' h with he | hl' | hl'
    · subst he
      right
      refine ⟨rfl, ?_⟩
      rcases lt_trichotomy e e' with h1 | h1 | h1
      · exact h1
      · subst h1; exact absurd hl (FirstLt_irrefl _)
      · exact absurd hl (FirstLt_asymm _ _ ⟨U, e', e, [], [], rfl, rfl, h1⟩)
    · exact Or.inl hl'
    · exact absurd hl (FirstLt_asymm _ _ (FirstLt_append _ _ _ _ hl'))
  · rintro (hl | ⟨rfl, hee⟩)
    · exact FirstLt_append _ _ _ _ hl
    · exact ⟨U, e, e', [], [], rfl, rfl, hee⟩

/-! ## Part R: concrete RS2T key layout -/

/-- An RS2T instance: slot choices and fill words per (unit, leaf), units named by their path
prefix; tails per key (full path), scale and block offset. -/
structure Inst (V : Type) where
  c : List V → V → Bool
  fill : List V → V → ℕ → V
  tail : List V → ℕ → ℕ → V

variable {V : Type}

/-- Blocks of the key with remaining path `p` inside the unit of scale `n+1` named by `q`. -/
def blk (I : Inst V) : ℕ → List V → List V → List V
  | 0, _, p => p.take 1
  | _ + 1, _, [] => []
  | n + 1, q, g :: p =>
      g :: (if I.c q g then
              (List.range (2 ^ (n + 1) - 1)).map (I.fill q g) ++ blk I n (q ++ [g]) p
            else
              blk I n (q ++ [g]) p ++ (List.range (2 ^ (n + 1) - 1)).map (I.tail (q ++ g :: p) (n + 1)))

/-- The blocks before the band of the node reached after the path prefix `u`. -/
def pre (I : Inst V) : ℕ → List V → List V → List V
  | _, _, [] => []
  | 0, _, _ :: _ => []
  | n + 1, q, g :: u =>
      g :: (if I.c q g then (List.range (2 ^ (n + 1) - 1)).map (I.fill q g) ++ pre I n (q ++ [g]) u
            else pre I n (q ++ [g]) u)

/-- Slot choices along a unit path, from the root: `(c_L, …, c_2)`. -/
def shape (I : Inst V) : ℕ → List V → List V → List Bool
  | _, _, [] => []
  | 0, _, _ :: _ => []
  | n + 1, q, g :: u => I.c q g :: shape I n (q ++ [g]) u

/-- P2 on bit lists: `aOf (b :: bs) = 1 + b (2^(|bs|+1) - 1) + aOf bs`. -/
def aOf : List Bool → ℕ
  | [] => 0
  | b :: bs => 1 + (if b then 2 ^ (bs.length + 1) - 1 else 0) + aOf bs

theorem length_blk (I : Inst V) :
    ∀ n q p, p.length = n + 1 → (blk I n q p).length = 2 ^ (n + 1) - 1 := by
  intro n
  induction n with
  | zero =>
    intro q p h
    match p, h with
    | [g], _ => simp [blk]
  | succ n ih =>
    intro q p h
    match p, h with
    | g :: p, h =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      have h1 : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
      have h2 : 2 ^ (n + 1 + 1) = 2 * 2 ^ (n + 1) := by rw [pow_succ]; omega
      simp only [blk]
      split_ifs <;> simp [ih _ _ h] <;> omega

/-- **Band lemma**: the key's blocks are `pre u ++ a :: r`, where the prefix depends only on `u`. -/
theorem band_lemma (I : Inst V) :
    ∀ n q u (a : V) v, u.length + v.length = n →
      ∃ r, blk I n q (u ++ a :: v) = pre I n q u ++ a :: r := by
  intro n
  induction n with
  | zero =>
    intro q u a v h
    have hu : u = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hv : v = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hu; subst hv
    exact ⟨[], by simp [blk, pre]⟩
  | succ n ih =>
    intro q u a v h
    match u, h with
    | [], _ =>
      exact ⟨if I.c q a then (List.range (2 ^ (n + 1) - 1)).map (I.fill q a) ++ blk I n (q ++ [a]) v
          else blk I n (q ++ [a]) v ++ (List.range (2 ^ (n + 1) - 1)).map (I.tail (q ++ a :: v) (n + 1)),
        by simp only [List.nil_append, blk, pre]⟩
    | g :: u', h =>
      simp only [List.length_cons] at h
      obtain ⟨r, hr⟩ := ih (q ++ [g]) u' a v (by omega)
      by_cases hc : I.c q g = true
      · exact ⟨r, by simp [blk, pre, hc, hr]⟩
      · refine ⟨r ++ (List.range (2 ^ (n + 1) - 1)).map (I.tail (q ++ g :: (u' ++ a :: v)) (n + 1)), ?_⟩
        simp [blk, pre, hc, hr]

theorem length_shape (I : Inst V) :
    ∀ n q u, u.length ≤ n → (shape I n q u).length = u.length := by
  intro n
  induction n with
  | zero =>
    intro q u h
    have hu : u = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hu; simp [shape]
  | succ n ih =>
    intro q u h
    match u, h with
    | [], _ => simp [shape]
    | g :: u', h =>
      simp only [List.length_cons] at h
      simp [shape, ih _ u' (by omega)]

theorem length_pre (I : Inst V) :
    ∀ n q u, u.length = n → (pre I n q u).length = aOf (shape I n q u) := by
  intro n
  induction n with
  | zero =>
    intro q u h
    have hu : u = [] := List.eq_nil_of_length_eq_zero h
    subst hu; simp [pre, shape, aOf]
  | succ n ih =>
    intro q u h
    match u, h with
    | g :: u', h =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      have hs := length_shape I n (q ++ [g]) u' (by omega)
      simp only [pre, shape, aOf, hs, h]
      split_ifs <;> simp [ih _ u' h] <;> omega

theorem pre_lt (I : Inst V) :
    ∀ n q u (a : V) w, u.length + 1 + w.length ≤ n →
      (pre I n q u).length < (pre I n q (u ++ a :: w)).length := by
  intro n
  induction n with
  | zero => intro q u a w h; omega
  | succ n ih =>
    intro q u a w h
    match u, h with
    | [], _ => simp [pre]
    | g :: u', h =>
      simp only [List.length_cons] at h
      have := ih (q ++ [g]) u' a w (by omega)
      simp only [List.cons_append, pre]
      split_ifs <;> simp <;> omega

/-- The key with unit path `U` (length `n`, `L = n+1`) and band_1 value `e` (= `g_1`). -/
def key (I : Inst V) (n : ℕ) (U : List V) (e : V) : List V := blk I n [] (U ++ [e])

/-- Block index of band_1 for the keys of scale-1 unit `U`. -/
def a1Of (I : Inst V) (n : ℕ) (U : List V) : ℕ := (pre I n [] U).length

/-- Shape of unit `U` as a function `s ↦ c_s`. -/
def shapeFun (I : Inst V) (n : ℕ) (U : List V) : ℕ → Bool :=
  fun s => (shape I n [] U).getD (n + 1 - s) false

theorem key_band1 (I : Inst V) (n : ℕ) (U : List V) (e : V) (hU : U.length = n) :
    ∃ r, key I n U e = pre I n [] U ++ e :: r :=
  band_lemma I n [] U e [] (by simp [hU])

theorem a1_congr (L : ℕ) (c c' : ℕ → Bool) (h : Agree L c c') : a1 L c = a1 L c' :=
  (a1_eq_iff L c c').2 h

/-- The list recursion `aOf` is the SS formula (bits listed from the root). -/
theorem aOf_eq_a1 : ∀ bs : List Bool,
    aOf bs = a1 (bs.length + 1) (fun s => bs.getD (bs.length + 1 - s) false) := by
  intro bs
  induction bs with
  | nil => simp [aOf, a1, S]
  | cons b bs ih =>
    have hc : Agree (bs.length + 1) (fun s => (b :: bs).getD ((b :: bs).length + 1 - s) false)
        (fun s => bs.getD (bs.length + 1 - s) false) := by
      intro s h2 hs
      simp only [List.length_cons]
      rw [show bs.length + 1 + 1 - s = (bs.length + 1 - s) + 1 by omega]
      simp
    have e1 : a1 ((b :: bs).length + 1) (fun s => (b :: bs).getD ((b :: bs).length + 1 - s) false)
        = a1 (bs.length + 1) (fun s => (b :: bs).getD ((b :: bs).length + 1 - s) false) + 1 +
          (if b then 2 ^ (bs.length + 1) - 1 else 0) := by
      simp only [List.length_cons]
      unfold a1
      rw [S_succ (bs.length + 1) (by omega)]
      simp [wt]
      omega
    rw [e1, a1_congr _ _ _ hc, ← ih, aOf]
    omega

/-- **SS in the concrete model**: band_1 of every key of unit `U` sits at block
`(L-1) + ∑_{s=2}^{L} c_s (2^(s-1)-1)` with `c_s` the slot choices along `U`. -/
theorem a1Of_eq_a1 (I : Inst V) (n : ℕ) (U : List V) (hU : U.length = n) :
    a1Of I n U = a1 (n + 1) (shapeFun I n U) := by
  unfold a1Of shapeFun
  rw [length_pre I n [] U hU, aOf_eq_a1, length_shape I n [] U (by omega), hU]

/-- **Tail length in the concrete model**: after band_1 the key has
`∑ (1-c_s)(2^(s-1)-1)` blocks (`T = mu ×` this). -/
theorem tail_length (I : Inst V) (n : ℕ) (U : List V) (e : V) (hU : U.length = n)
    (r : List V) (hr : key I n U e = pre I n [] U ++ e :: r) :
    r.length = tailBlocks (n + 1) (shapeFun I n U) := by
  have hl := length_blk I n [] (U ++ [e]) (by simp [hU])
  have hl' : (key I n U e).length = 2 ^ (n + 1) - 1 := hl
  rw [hr] at hl'
  simp only [List.length_append, List.length_cons] at hl'
  have h1 := a1Of_eq_a1 I n U hU
  have h2 := a1_add_tail (n + 1) (by omega) (shapeFun I n U)
  unfold a1Of at h1
  omega

/-- **Lemma CP / Prop. V**: keys of distinct scale-1 units first differ at a band block
strictly before band_1 of either key. -/
theorem diff_unit_first_diff (I : Inst V) (n : ℕ) (U U' : List V) (e e' : V)
    (hU : U.length = n) (hU' : U'.length = n) (hne : U ≠ U') :
    ∃ p0 a b r r', key I n U e = p0 ++ a :: r ∧ key I n U' e' = p0 ++ b :: r' ∧ a ≠ b ∧
      p0.length < a1Of I n U ∧ p0.length < a1Of I n U' := by
  obtain ⟨u, a, b, v, v', h1, h2, hab, hv⟩ := exists_first_diff U U' (by rw [hU, hU']) hne
  have hlen : u.length + 1 + v.length = n := by rw [← hU, h1]; simp; omega
  obtain ⟨r, hr⟩ := band_lemma I n [] u a (v ++ [e]) (by simp; omega)
  obtain ⟨r', hr'⟩ := band_lemma I n [] u b (v' ++ [e']) (by simp; omega)
  refine ⟨pre I n [] u, a, b, r, r', ?_, ?_, hab, ?_, ?_⟩
  · unfold key; rw [h1, ← hr]; simp
  · unfold key; rw [h2, ← hr']; simp
  · unfold a1Of; rw [h1]; exact pre_lt I n [] u a v (by omega)
  · unfold a1Of; rw [h2]; exact pre_lt I n [] u b v' (by omega)

/-- Two distinct keys of one unit first differ exactly at block `a_1` (band_1). -/
theorem same_unit_first_diff (I : Inst V) (n : ℕ) (U : List V) (e e' : V)
    (hU : U.length = n) :
    ∃ r r', key I n U e = pre I n [] U ++ e :: r ∧ key I n U e' = pre I n [] U ++ e' :: r' ∧
      (pre I n [] U).length = a1Of I n U := by
  obtain ⟨r, hr⟩ := key_band1 I n U e hU
  obtain ⟨r', hr'⟩ := key_band1 I n U e' hU
  exact ⟨r, r', hr, hr', rfl⟩

/-- **Groups = units**: the hash group `(a_1(x), top_{a_1(x)}(x))` of two keys coincides
iff the keys lie in the same scale-1 unit. -/
theorem group_iff (I : Inst V) (n : ℕ) (U U' : List V) (e e' : V)
    (hU : U.length = n) (hU' : U'.length = n) :
    (a1Of I n U = a1Of I n U' ∧
      (key I n U e).take (a1Of I n U) = (key I n U' e').take (a1Of I n U')) ↔ U = U' := by
  constructor
  · rintro ⟨ha, ht⟩
    by_contra hne
    obtain ⟨p0, a, b, r, r', hx, hy, hab, hl, _⟩ := diff_unit_first_diff I n U U' e e' hU hU' hne
    rw [← ha, hx, hy] at ht
    have := congrArg (fun l => l[p0.length]?) ht
    simp only [List.getElem?_take, hl, ite_true, getElem?_mid] at this
    exact hab (Option.some.inj this)
  · rintro rfl
    refine ⟨rfl, ?_⟩
    obtain ⟨r, hr⟩ := key_band1 I n U e hU
    obtain ⟨r', hr'⟩ := key_band1 I n U e' hU
    unfold a1Of
    rw [hr, hr']
    simp

/-- Key order extends path order (Prop. V): first difference of paths ⇒ first difference of keys. -/
theorem blk_mono [LinearOrder V] (I : Inst V) (n : ℕ) (P P' : List V)
    (hP : P.length = n + 1) (hP' : P'.length = n + 1) (h : FirstLt P P') :
    FirstLt (blk I n [] P) (blk I n [] P') := by
  obtain ⟨u, a, b, v, v', h1, h2, hab⟩ := h
  have l1 : u.length + v.length = n := by rw [h1] at hP; simp at hP; omega
  have l2 : u.length + v'.length = n := by rw [h2] at hP'; simp at hP'; omega
  obtain ⟨r, hr⟩ := band_lemma I n [] u a v l1
  obtain ⟨r', hr'⟩ := band_lemma I n [] u b v' l2
  exact ⟨pre I n [] u, a, b, r, r', by rw [h1, hr], by rw [h2, hr'], hab⟩

/-- Key order = path order. -/
theorem blk_lt_iff [LinearOrder V] (I : Inst V) (n : ℕ) (P P' : List V)
    (hP : P.length = n + 1) (hP' : P'.length = n + 1) :
    FirstLt (blk I n [] P) (blk I n [] P') ↔ FirstLt P P' := by
  constructor
  · intro h
    rcases FirstLt_trichotomy P P' (by rw [hP, hP']) with he | hl | hl
    · subst he; exact absurd h (FirstLt_irrefl _)
    · exact hl
    · exact absurd h (FirstLt_asymm _ _ (blk_mono I n P' P hP' hP hl))
  · exact blk_mono I n P P' hP hP'

/-- **Theorem R, deterministic core**: the key order is the order of the scale-1 units
(of any representatives), then, inside a unit, the order of the band_1 block `e`.
Hence "sort one representative per group, bucket each group by block a_1, concatenate"
outputs the keys in sorted order. -/
theorem key_order_iff [LinearOrder V] (I : Inst V) (n : ℕ) (U U' : List V) (e e' : V)
    (hU : U.length = n) (hU' : U'.length = n) :
    FirstLt (key I n U e) (key I n U' e') ↔ FirstLt U U' ∨ (U = U' ∧ e < e') := by
  unfold key
  rw [blk_lt_iff I n _ _ (by simp [hU]) (by simp [hU'])]
  exact FirstLt_snoc_iff U U' e e' (by rw [hU, hU'])

/-- Units are intervals of the key order: the order between keys of distinct units does not
depend on the chosen keys (representatives). -/
theorem unit_order_rep [LinearOrder V] (I : Inst V) (n : ℕ) (U U' : List V) (e e' f f' : V)
    (hU : U.length = n) (hU' : U'.length = n) (hne : U ≠ U') :
    FirstLt (key I n U e) (key I n U' e') ↔ FirstLt (key I n U f) (key I n U' f') := by
  rw [key_order_iff I n U U' e e' hU hU', key_order_iff I n U U' f f' hU hU']
  simp [hne]

/-- Within a unit the band_1 block is the leaf value `e`: `key[a_1] = e`. -/
theorem key_at_a1 (I : Inst V) (n : ℕ) (U : List V) (e : V) (hU : U.length = n) :
    (key I n U e)[a1Of I n U]? = some e := by
  obtain ⟨r, hr⟩ := key_band1 I n U e hU
  rw [hr]
  exact getElem?_mid _ _ _

end RS2TSS

#print axioms RS2TSS.a1_lt_iff_lex
#print axioms RS2TSS.a1_eq_iff
#print axioms RS2TSS.aDown_unroll
#print axioms RS2TSS.T_eq
#print axioms RS2TSS.a1_lt_B
#print axioms RS2TSS.a1Of_eq_a1
#print axioms RS2TSS.tail_length
#print axioms RS2TSS.diff_unit_first_diff
#print axioms RS2TSS.same_unit_first_diff
#print axioms RS2TSS.group_iff
#print axioms RS2TSS.key_order_iff
#print axioms RS2TSS.unit_order_rep
#print axioms RS2TSS.key_at_a1
