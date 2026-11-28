import Mathlib.Data.List.Lex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# v62 Lemmas SB1 and SB2 (gap_peeler_attack.md, Section 2.3)

Model.
* A key with `B` blocks is a `List ℕ` of length `B`, most significant block first.
  The key order is the lexicographic order `List.Lex (· < ·)` of the block sequence
  (for keys of equal length).  `lex_iff_val_lt` shows this is the numeric order of
  `∑ x_i 2^(f (B-1-i))` when all blocks are `< 2^f`.
* `zp x` lists the pairs `(d, x_i)` over the nonzero blocks, top first, where the
  significance of the block at 0-based position `i` is `d = B - i` (the length of the
  suffix starting at that block).  With 1-based indices this is `d_j = B + 1 - i_j`,
  exactly the convention of the notes; it lies in `[1, B]`.
* Codes are compared by `List.Lex PLex` where `PLex` is the lexicographic order of pairs.
  On unpadded lists a proper prefix is smaller; `zpPad B x` pads with sentinel entries
  `(0,0)` up to length `B`, and `zpPad_lex_iff` shows both conventions give the same order.
-/

namespace SBCode

open List

/-- Lexicographic strict order on pairs of naturals. -/
def PLex : ℕ × ℕ → ℕ × ℕ → Prop := Prod.Lex (· < ·) (· < ·)

/-- Key order: lexicographic order of the block sequences. -/
def KeyLt (x y : List ℕ) : Prop := List.Lex (· < ·) x y

/-- Code order: lexicographic order of lists of pairs, pairs ordered lexicographically. -/
def CodeLt (c d : List (ℕ × ℕ)) : Prop := List.Lex PLex c d

/-- The ZP code: (significance, value) of every nonzero block, most significant first.
The significance of a block is the length of the suffix starting at it, i.e. `B - i`
for 0-based index `i`. -/
def zp : List ℕ → List (ℕ × ℕ)
  | [] => []
  | a :: l => if a = 0 then zp l else (l.length + 1, a) :: zp l

/-- ZP padded with sentinel entries `(0,0)` to length `B`. -/
def zpPad (B : ℕ) (x : List ℕ) : List (ℕ × ℕ) :=
  zp x ++ List.replicate (B - (zp x).length) (0, 0)

/-! ### General facts about `List.Lex` -/

theorem lex_cons_cons_iff {α : Type*} {r : α → α → Prop} {a b : α} {l m : List α} :
    List.Lex r (a :: l) (b :: m) ↔ r a b ∨ (a = b ∧ List.Lex r l m) := by
  constructor
  · intro h
    cases h with
    | cons h => exact Or.inr ⟨rfl, h⟩
    | rel h => exact Or.inl h
  · rintro (h | ⟨rfl, h⟩)
    · exact List.Lex.rel h
    · exact List.Lex.cons h

theorem not_lex_nil_right {α : Type*} {r : α → α → Prop} (l : List α) :
    ¬ List.Lex r l [] := by
  intro h; cases h

/-- Truncation of a lexicographic order is non-decreasing. -/
theorem lex_take {α : Type*} {r : α → α → Prop} {l m : List α} (h : List.Lex r l m) (k : ℕ) :
    List.Lex r (l.take k) (m.take k) ∨ l.take k = m.take k := by
  induction h generalizing k with
  | nil =>
    cases k with
    | zero => exact Or.inr rfl
    | succ k => exact Or.inl (by simp)
  | cons h ih =>
    cases k with
    | zero => exact Or.inr rfl
    | succ k =>
      rcases ih k with h' | h'
      · exact Or.inl (by simpa using List.Lex.cons h')
      · exact Or.inr (by simp [h'])
  | rel h =>
    cases k with
    | zero => exact Or.inr rfl
    | succ k => exact Or.inl (by simpa using List.Lex.rel h)

/-! ### Basic facts about `zp` -/

/-- Every significance in `zp l` is in `[1, l.length]`. -/
theorem zp_fst_mem {l : List ℕ} {e : ℕ × ℕ} (he : e ∈ zp l) : 1 ≤ e.1 ∧ e.1 ≤ l.length := by
  induction l with
  | nil => simp [zp] at he
  | cons a l ih =>
    simp only [zp] at he
    split_ifs at he with ha
    · have := ih he; simp; omega
    · rcases List.mem_cons.mp he with rfl | he
      · simp
      · have := ih he; simp; omega

/-- The length of `zp x` is the number of nonzero blocks. -/
theorem length_zp (l : List ℕ) : (zp l).length = l.countP (fun a => a ≠ 0) := by
  induction l with
  | nil => simp [zp]
  | cons a l ih =>
    by_cases ha : a = 0 <;> simp [zp, ha, ih]

@[simp] theorem zp_nil : zp [] = [] := rfl

@[simp] theorem zp_cons_zero (l : List ℕ) : zp (0 :: l) = zp l := by simp [zp]

theorem zp_cons_of_ne {a : ℕ} (l : List ℕ) (ha : a ≠ 0) :
    zp (a :: l) = (l.length + 1, a) :: zp l := by simp [zp, ha]

theorem length_zp_le (l : List ℕ) : (zp l).length ≤ l.length := by
  rw [length_zp]; exact List.countP_le_length

theorem plex_iff {p q : ℕ × ℕ} : PLex p q ↔ p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2) := by
  unfold PLex; exact Prod.lex_def

/-- A code whose significances are all `≤ n` is below any code starting with
an entry of significance `n + 1`. -/
theorem codeLt_of_fst_le {c : List (ℕ × ℕ)} {n b : ℕ} {m : List (ℕ × ℕ)}
    (hc : ∀ e ∈ c, e.1 ≤ n) : CodeLt c ((n + 1, b) :: m) := by
  cases c with
  | nil => exact List.Lex.nil
  | cons e c =>
    apply List.Lex.rel
    rw [plex_iff]; left
    have := hc e (by simp); simp; omega

theorem not_codeLt_of_fst_le {c : List (ℕ × ℕ)} {n a : ℕ} {m : List (ℕ × ℕ)}
    (hc : ∀ e ∈ c, e.1 ≤ n) : ¬ CodeLt ((n + 1, a) :: m) c := by
  cases c with
  | nil => exact not_lex_nil_right _
  | cons e c =>
    intro h
    have he := hc e (by simp)
    rcases lex_cons_cons_iff.mp h with h | ⟨rfl, _⟩
    · rw [plex_iff] at h; simp at h he; omega
    · simp at he

/-! ### Lemma SB1 -/

/-- **Lemma SB1 (order).** For keys with the same number of blocks,
`x < y` in the key order iff `ZP(x) < ZP(y)` in the code order. -/
theorem SB1_order (x y : List ℕ) (hxy : x.length = y.length) :
    KeyLt x y ↔ CodeLt (zp x) (zp y) := by
  unfold KeyLt
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => exact ⟨fun h => absurd h (not_lex_nil_right _), fun h => absurd h (not_lex_nil_right _)⟩
    | cons b y => simp at hxy
  | cons a x ih =>
    cases y with
    | nil => simp at hxy
    | cons b y =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hxy
      have ih' := ih y hxy
      have hx : ∀ e ∈ zp x, e.1 ≤ y.length := fun e he => hxy ▸ (zp_fst_mem he).2
      have hy : ∀ e ∈ zp y, e.1 ≤ y.length := fun e he => (zp_fst_mem he).2
      rw [lex_cons_cons_iff]
      by_cases ha : a = 0 <;> by_cases hb : b = 0
      · subst ha; subst hb; simp [ih']
      · subst ha
        rw [zp_cons_zero, zp_cons_of_ne _ hb]
        constructor
        · intro _; exact codeLt_of_fst_le hx
        · intro _; left; omega
      · subst hb
        rw [zp_cons_zero, zp_cons_of_ne _ ha]
        constructor
        · rintro (h | ⟨h, _⟩) <;> omega
        · intro h; rw [hxy] at h; exact absurd h (not_codeLt_of_fst_le hy)
      · have ih'' : List.Lex (· < ·) x y ↔ List.Lex PLex (zp x) (zp y) := ih'
        rw [zp_cons_of_ne _ ha, zp_cons_of_ne _ hb, hxy]
        unfold CodeLt
        rw [lex_cons_cons_iff, plex_iff, ← ih'']
        simp

/-- **Lemma SB1 (injectivity).** ZP is injective on keys with the same number of blocks. -/
theorem SB1_injective (x y : List ℕ) (hxy : x.length = y.length) (h : zp x = zp y) : x = y := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => rfl
    | cons b y => simp at hxy
  | cons a x ih =>
    cases y with
    | nil => simp at hxy
    | cons b y =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hxy
      by_cases ha : a = 0 <;> by_cases hb : b = 0
      · subst ha; subst hb; simp only [zp_cons_zero] at h; rw [ih y hxy h]
      · subst ha
        rw [zp_cons_zero, zp_cons_of_ne _ hb] at h
        have := (zp_fst_mem (h ▸ List.mem_cons_self : (y.length + 1, b) ∈ zp x)).2
        omega
      · subst hb
        rw [zp_cons_zero, zp_cons_of_ne _ ha] at h
        have := (zp_fst_mem (h ▸ List.mem_cons_self : (x.length + 1, a) ∈ zp y)).2
        omega
      · rw [zp_cons_of_ne _ ha, zp_cons_of_ne _ hb] at h
        simp only [List.cons.injEq, Prod.mk.injEq] at h
        rw [h.1.2, ih y hxy h.2]

/-! ### Sentinel padding gives the same order -/

theorem plex_irrefl (p : ℕ × ℕ) : ¬ PLex p p := by
  rw [plex_iff]; omega

theorem lex_replicate_self (s : ℕ × ℕ) (p : ℕ) :
    ¬ List.Lex PLex (List.replicate p s) (List.replicate p s) := by
  induction p with
  | zero => exact not_lex_nil_right _
  | succ p ih =>
    simp only [List.replicate_succ]
    rw [lex_cons_cons_iff]
    rintro (h | ⟨_, h⟩)
    · exact plex_irrefl _ h
    · exact ih h

/-- Padding two codes to the same length with a sentinel below all their entries
does not change their comparison. -/
theorem lex_pad_iff (s : ℕ × ℕ) (l m : List (ℕ × ℕ)) (p q : ℕ)
    (hl : ∀ e ∈ l, PLex s e) (hm : ∀ e ∈ m, PLex s e)
    (hlen : l.length + p = m.length + q) :
    List.Lex PLex (l ++ List.replicate p s) (m ++ List.replicate q s) ↔ List.Lex PLex l m := by
  induction l generalizing m with
  | nil =>
    cases m with
    | nil =>
      simp at hlen; subst hlen
      simp only [List.nil_append]
      exact ⟨fun h => absurd h (lex_replicate_self s p), fun h => absurd h (not_lex_nil_right _)⟩
    | cons b m =>
      simp at hlen
      obtain ⟨p, rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
      simp only [List.nil_append, List.replicate_succ, List.cons_append]
      exact ⟨fun _ => List.Lex.nil, fun _ => List.Lex.rel (hm b (by simp))⟩
  | cons a l ih =>
    cases m with
    | nil =>
      simp at hlen
      obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
      simp only [List.nil_append, List.replicate_succ, List.cons_append]
      refine ⟨fun h => ?_, fun h => absurd h (not_lex_nil_right _)⟩
      have hsa := hl a (by simp)
      rcases lex_cons_cons_iff.mp h with h | ⟨rfl, _⟩
      · rw [plex_iff] at h hsa; omega
      · exact absurd hsa (plex_irrefl _)
    | cons b m =>
      simp only [List.length_cons] at hlen
      simp only [List.cons_append]
      rw [lex_cons_cons_iff, lex_cons_cons_iff,
        ih m (fun e he => hl e (by simp [he])) (fun e he => hm e (by simp [he])) (by omega)]

theorem zp_sentinel_lt {l : List ℕ} {e : ℕ × ℕ} (he : e ∈ zp l) : PLex (0, 0) e := by
  rw [plex_iff]; left; exact (zp_fst_mem he).1

/-- **Lemma SB1 with the sentinel convention.** For keys of `B` blocks,
`x < y` iff `zpPad B x < zpPad B y` (codes padded by `(0,0)` to length `B`). -/
theorem SB1_order_pad (B : ℕ) (x y : List ℕ) (hx : x.length = B) (hy : y.length = B) :
    KeyLt x y ↔ CodeLt (zpPad B x) (zpPad B y) := by
  rw [SB1_order x y (hx.trans hy.symm)]
  unfold CodeLt zpPad
  have h1 := length_zp_le x
  have h2 := length_zp_le y
  rw [lex_pad_iff (0, 0) _ _ _ _ (fun e he => zp_sentinel_lt he)
    (fun e he => zp_sentinel_lt he) (by omega)]

theorem SB1_injective_pad (B : ℕ) (x y : List ℕ) (hx : x.length = B) (hy : y.length = B)
    (h : zpPad B x = zpPad B y) : x = y := by
  apply SB1_injective x y (hx.trans hy.symm)
  -- the unpadded code is the part before the first sentinel
  have key : ∀ l : List ℕ, (zpPad B l).takeWhile (fun e => decide (e.1 ≠ 0)) = zp l := by
    intro l
    unfold zpPad
    rw [List.takeWhile_append_of_pos]
    · cases hB : B - (zp l).length with
      | zero => simp
      | succ n => simp [List.replicate_succ]
    · intro e he; simpa using (Nat.one_le_iff_ne_zero.mp (zp_fst_mem he).1)
  rw [← key x, ← key y, h]

/-! ### Lemma SB2 -/

/-- Non-strict code order. -/
def CodeLe (c d : List (ℕ × ℕ)) : Prop := CodeLt c d ∨ c = d

/-- **Lemma SB2 (monotone truncation).** For keys with the same number of blocks,
`x < y` implies `take k (ZP x) ≤ take k (ZP y)`. -/
theorem SB2_monotone (k : ℕ) (x y : List ℕ) (hxy : x.length = y.length) (h : KeyLt x y) :
    CodeLe ((zp x).take k) ((zp y).take k) :=
  lex_take ((SB1_order x y hxy).mp h) k

/-- Same with the padded code. -/
theorem SB2_monotone_pad (B k : ℕ) (x y : List ℕ) (hx : x.length = B) (hy : y.length = B)
    (h : KeyLt x y) : CodeLe ((zpPad B x).take k) ((zpPad B y).take k) :=
  lex_take ((SB1_order_pad B x y hx hy).mp h) k

/-- **Lemma SB2 (singleton fibres).** A key with fewer than `k` nonzero blocks has a
truncated code `take k (ZP x)` shared by no other key with the same number of blocks. -/
theorem SB2_singleton (k : ℕ) (x y : List ℕ) (hxy : x.length = y.length)
    (hk : x.countP (fun a => a ≠ 0) < k) (h : (zp y).take k = (zp x).take k) : y = x := by
  rw [← length_zp] at hk
  have hx : (zp x).take k = zp x := List.take_of_length_le (by omega)
  rw [hx] at h
  have hlen : ((zp y).take k).length < k := by rw [h]; exact hk
  rw [List.length_take] at hlen
  have hy : (zp y).take k = zp y := List.take_of_length_le (by omega)
  rw [hy] at h
  exact SB1_injective y x hxy.symm h

/-- Consequence used by Theorem SB: on keys with at most `k` nonzero blocks,
the first-`k` truncation is the full code, hence order-preserving and order-reflecting. -/
theorem SB2_at_most_k (k : ℕ) (x y : List ℕ) (hxy : x.length = y.length)
    (hx : x.countP (fun a => a ≠ 0) ≤ k) (hy : y.countP (fun a => a ≠ 0) ≤ k) :
    KeyLt x y ↔ CodeLt ((zp x).take k) ((zp y).take k) := by
  rw [← length_zp] at hx hy
  rw [List.take_of_length_le hx, List.take_of_length_le hy]
  exact SB1_order x y hxy

/-! ### Lexicographic order = numeric order -/

/-- Numeric value of a block sequence, most significant block first, `f` bits per block. -/
def val (f : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: l => a * 2 ^ (f * l.length) + val f l

theorem val_lt (f : ℕ) (l : List ℕ) (hl : ∀ a ∈ l, a < 2 ^ f) : val f l < 2 ^ (f * l.length) := by
  induction l with
  | nil => simp [val]
  | cons a l ih =>
    simp only [val, List.length_cons]
    have ha : a + 1 ≤ 2 ^ f := hl a (by simp)
    have h1 := ih (fun b hb => hl b (by simp [hb]))
    have hpow : 2 ^ (f * (l.length + 1)) = 2 ^ f * 2 ^ (f * l.length) := by
      rw [Nat.mul_succ, pow_add, mul_comm]
    rw [hpow]
    have := Nat.mul_le_mul_right (2 ^ (f * l.length)) ha
    nlinarith

theorem val_lt_of_head_lt (f : ℕ) {a b : ℕ} {l m : List ℕ} (hlm : l.length = m.length)
    (hl : ∀ c ∈ l, c < 2 ^ f) (hab : a < b) : val f (a :: l) < val f (b :: m) := by
  simp only [val]
  have h1 := val_lt f l hl
  rw [hlm] at h1 ⊢
  have := Nat.mul_le_mul_right (2 ^ (f * m.length)) (Nat.succ_le_of_lt hab)
  rw [Nat.succ_mul] at this
  omega

/-- For keys of equal length with blocks `< 2^f`, the lexicographic key order is the
numeric order of `∑ x_i 2^(f (B-1-i))`. -/
theorem lex_iff_val_lt (f : ℕ) (x y : List ℕ) (hxy : x.length = y.length)
    (hx : ∀ a ∈ x, a < 2 ^ f) (hy : ∀ a ∈ y, a < 2 ^ f) :
    KeyLt x y ↔ val f x < val f y := by
  unfold KeyLt
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => simp [val]
    | cons b y => simp at hxy
  | cons a x ih =>
    cases y with
    | nil => simp at hxy
    | cons b y =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hxy
      have hx' : ∀ c ∈ x, c < 2 ^ f := fun c hc => hx c (by simp [hc])
      have hy' : ∀ c ∈ y, c < 2 ^ f := fun c hc => hy c (by simp [hc])
      rw [lex_cons_cons_iff]
      rcases lt_trichotomy a b with hab | rfl | hab
      · simp only [hab, true_or, true_iff]
        exact val_lt_of_head_lt f hxy hx' hab
      · simp only [lt_irrefl, false_or, true_and, val, hxy]
        rw [ih y hxy hx' hy']
        omega
      · have := val_lt_of_head_lt f hxy.symm hy' hab
        constructor
        · rintro (h | ⟨h, _⟩) <;> omega
        · intro h; omega

end SBCode

#print axioms SBCode.SB1_order
#print axioms SBCode.SB1_injective
#print axioms SBCode.SB1_order_pad
#print axioms SBCode.SB1_injective_pad
#print axioms SBCode.SB2_monotone
#print axioms SBCode.SB2_monotone_pad
#print axioms SBCode.SB2_singleton
#print axioms SBCode.SB2_at_most_k
#print axioms SBCode.lex_iff_val_lt
