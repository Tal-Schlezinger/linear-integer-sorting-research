/-
  v63 / shapes, Section 4: the masked dictionary MD.

  Lemma MD1 (exact runs), Lemma MD2 (correct, order-preserving labels),
  Lemma MD3 (who is labelled; with the skeptic's correction that "exact runs"
  includes full windows, i.e. coverage), and the deterministic counting of
  Lemma P (class size, sibling count, fill reads).

  Words are natural numbers; bit `p` of `x` is `x.testBit p`.
  A window of `f` consecutive positions starting at `lo` is `lo ≤ p < lo + f`;
  as a word it is `winMask lo f = (2^f - 1) * 2^lo`.
  `x AND NOT m` is modelled by `andNot x m = x ^^^ (x &&& m)` (one and-not).
-/
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.List.Pairwise
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace V63B.MaskedDict

open Classical

/-! ## Word operations -/

/-- `x AND NOT m`. -/
def andNot (x m : ℕ) : ℕ := x ^^^ (x &&& m)

theorem testBit_andNot (x m p : ℕ) :
    (andNot x m).testBit p = (x.testBit p && !m.testBit p) := by
  simp only [andNot, Nat.testBit_xor, Nat.testBit_and]
  cases x.testBit p <;> cases m.testBit p <;> rfl

/-- The full window of `f` consecutive positions starting at `lo`. -/
def winMask (lo f : ℕ) : ℕ := (2 ^ f - 1) * 2 ^ lo

theorem testBit_winMask (lo f p : ℕ) :
    (winMask lo f).testBit p = decide (lo ≤ p ∧ p < lo + f) := by
  rw [winMask, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
  by_cases h : lo ≤ p
  · simp only [ge_iff_le, h, decide_true, Bool.true_and, true_and, decide_eq_decide]
    omega
  · simp [h]

/-- `x` and `y` agree outside the window `[lo, lo + f)`. -/
def AgreeOut (lo f x y : ℕ) : Prop :=
  ∀ p, ¬ (lo ≤ p ∧ p < lo + f) → x.testBit p = y.testBit p

theorem AgreeOut.symm {lo f x y : ℕ} (h : AgreeOut lo f x y) : AgreeOut lo f y x :=
  fun p hp => (h p hp).symm

theorem AgreeOut.trans {lo f x y z : ℕ} (h : AgreeOut lo f x y) (h' : AgreeOut lo f y z) :
    AgreeOut lo f x z := fun p hp => (h p hp).trans (h' p hp)

/-- `z` fits in some window of `f` consecutive positions. -/
def Fits (f z : ℕ) : Prop := ∃ lo, ∀ p, z.testBit p = true → lo ≤ p ∧ p < lo + f

/-! ## The run-building step of algorithm MD (step 2) -/

/-- `grow f b acc l`: starting from the accumulated difference `acc` of a run with first
key `b`, absorb keys `s` of `l` while `acc OR (s XOR b)` fits in a window of `f` positions.
Returns (absorbed keys, final `acc`, rest of the list). -/
noncomputable def grow (f b : ℕ) : ℕ → List ℕ → List ℕ × ℕ × List ℕ
  | acc, [] => ([], acc, [])
  | acc, s :: t =>
    if Fits f (acc ||| (s ^^^ b)) then
      (s :: (grow f b (acc ||| (s ^^^ b)) t).1, (grow f b (acc ||| (s ^^^ b)) t).2)
    else ([], acc, s :: t)

theorem grow_rest_length (f b : ℕ) :
    ∀ (acc : ℕ) (l : List ℕ), (grow f b acc l).2.2.length ≤ l.length
  | acc, [] => by simp [grow]
  | acc, s :: t => by
    by_cases h : Fits f (acc ||| (s ^^^ b))
    · have := grow_rest_length f b (acc ||| (s ^^^ b)) t
      simp only [grow, if_pos h, List.length_cons]
      omega
    · simp [grow, if_neg h]

/-- A run: start index, its sample keys, its window `win_R = acc`, and `base_R`. -/
structure Run where
  start : ℕ
  keys : List ℕ
  win : ℕ
  base : ℕ

/-- Step 2 of MD on a sorted sample `S` whose first key has index `i`.
(The first key `s_i` of a run is absorbed with `acc = 0`, since `s_i XOR s_i = 0`.) -/
noncomputable def runs (f : ℕ) (i : ℕ) : List ℕ → List Run
  | [] => []
  | s :: t =>
    ⟨i, s :: (grow f s 0 t).1, (grow f s 0 t).2.1, andNot s (grow f s 0 t).2.1⟩ ::
      runs f (i + 1 + (grow f s 0 t).1.length) (grow f s 0 t).2.2
termination_by l => l.length
decreasing_by
  have := grow_rest_length f s 0 t
  simp only [List.length_cons]
  omega

/-- A run is valid iff its window is a full window of `f` positions. -/
def Valid (f : ℕ) (R : Run) : Prop := ∃ lo, R.win = winMask lo f

/-- `lo_R`, recovered from a valid window. -/
noncomputable def loOf (f w : ℕ) : ℕ :=
  if h : ∃ lo, w = winMask lo f then Classical.choose h else 0

/-- Step 4 check: `(x XOR base_R) AND NOT win_R = 0`. -/
def Passes (x : ℕ) (R : Run) : Prop := andNot (x ^^^ R.base) R.win = 0

/-- Step 4 label: `start_R * 2^f + ((x >> lo_R) AND (2^f - 1))`. -/
noncomputable def label (f : ℕ) (R : Run) (x : ℕ) : ℕ :=
  R.start * 2 ^ f + ((x >>> loOf f R.win) &&& (2 ^ f - 1))

/-! ## Cells -/

/-- The sample part `S ∩ V` of a cell `V`, its window start `lo_V` and its word `z_V`.
By (C1) the cell itself is `V = {y ∈ A : AgreeOut lo_V f y z_V}`. -/
structure Cell where
  keys : List ℕ
  lo : ℕ
  z : ℕ

/-- Separation of consecutive cells: the first sample key of the next cell does not
agree with `z_V` outside `B_V` (a consequence of (C1) and disjointness). -/
def Sep (f : ℕ) : List Cell → Prop
  | c :: d :: cs => (∀ h ∈ d.keys.head?, ¬ AgreeOut c.lo f h c.z) ∧ Sep f (d :: cs)
  | _ => True

/-- The runs that MD1 predicts, paired with their cells. -/
def expect (f : ℕ) : ℕ → List Cell → List (Cell × Run)
  | _, [] => []
  | i, c :: cs =>
    (c, ⟨i, c.keys, winMask c.lo f, andNot c.z (winMask c.lo f)⟩) ::
      expect f (i + c.keys.length) cs

/-! ## Helper lemmas -/

theorem testBit_foldl (b : ℕ) : ∀ (l : List ℕ) (acc p : ℕ),
    (l.foldl (fun a s => a ||| (s ^^^ b)) acc).testBit p = true ↔
      (acc.testBit p = true ∨ ∃ s ∈ l, s.testBit p ≠ b.testBit p)
  | [], acc, p => by simp
  | s :: t, acc, p => by
    rw [List.foldl_cons, testBit_foldl b t]
    simp only [Nat.testBit_or, Nat.testBit_xor, Bool.or_eq_true, List.mem_cons,
      exists_eq_or_imp]
    cases s.testBit p <;> cases b.testBit p <;> simp [or_assoc]

theorem grow_block (f b lo : ℕ) (l2 : List ℕ) :
    ∀ (l1 : List ℕ) (acc : ℕ), (∀ p, acc.testBit p = true → lo ≤ p ∧ p < lo + f) →
      (∀ k ∈ l1, AgreeOut lo f k b) →
      grow f b acc (l1 ++ l2) =
        (l1 ++ (grow f b (l1.foldl (fun a s => a ||| (s ^^^ b)) acc) l2).1,
          (grow f b (l1.foldl (fun a s => a ||| (s ^^^ b)) acc) l2).2)
  | [], acc, _, _ => by simp
  | s :: t, acc, hacc, hl1 => by
    have hs : AgreeOut lo f s b := hl1 s (by simp)
    have hacc' : ∀ p, (acc ||| (s ^^^ b)).testBit p = true → lo ≤ p ∧ p < lo + f := by
      intro p hp
      rw [Nat.testBit_or, Bool.or_eq_true] at hp
      rcases hp with hp | hp
      · exact hacc p hp
      · by_contra hw
        have := hs p hw
        rw [Nat.testBit_xor, this] at hp
        simp at hp
    have hfit : Fits f (acc ||| (s ^^^ b)) := ⟨lo, hacc'⟩
    rw [List.cons_append, grow, if_pos hfit,
      grow_block f b lo l2 t _ hacc' (fun k hk => hl1 k (by simp [hk]))]
    simp

theorem grow_stop (f b acc h : ℕ) (t : List ℕ) (hn : ¬ Fits f (acc ||| (h ^^^ b))) :
    grow f b acc (h :: t) = ([], acc, h :: t) := by
  rw [grow, if_neg hn]

/-! ## Lemma MD1 -/

/-- **Lemma MD1 (exact runs).** If the sample is the concatenation of the nonempty sample
parts of consecutive cells (C0), each sample key agrees with its cell's word outside the
cell's window (C1), every cell is covered (both values of every window bit occur in its
sample part), and consecutive cells are separated (from (C1)), then the runs are exactly
the cells' sample parts, each with `win_R = B_V` and `base_R = z_V AND NOT B_V`. -/
theorem md1 (f : ℕ) : ∀ (cs : List Cell) (i : ℕ),
    (∀ c ∈ cs, c.keys ≠ []) →
    (∀ c ∈ cs, ∀ k ∈ c.keys, AgreeOut c.lo f k c.z) →
    (∀ c ∈ cs, ∀ p, c.lo ≤ p → p < c.lo + f →
      (∃ k ∈ c.keys, k.testBit p = true) ∧ (∃ k ∈ c.keys, k.testBit p = false)) →
    Sep f cs →
    runs f i (cs.flatMap Cell.keys) = (expect f i cs).map Prod.snd
  | [], i, _, _, _, _ => by simp [runs, expect]
  | c :: cs, i, hne, hC1, hcov, hsep => by
    obtain ⟨keys, lo, z⟩ := c
    obtain ⟨s, t, rfl⟩ : ∃ s t, keys = s :: t := by
      cases keys with
      | nil => exact absurd rfl (hne _ (List.mem_cons.2 (Or.inl rfl)))
      | cons s t => exact ⟨s, t, rfl⟩
    have hagree : ∀ k ∈ s :: t, AgreeOut lo f k z := hC1 _ (List.mem_cons.2 (Or.inl rfl))
    have hsz : AgreeOut lo f s z := hagree s (by simp)
    have ht : ∀ k ∈ t, AgreeOut lo f k s :=
      fun k hk => (hagree k (by simp [hk])).trans hsz.symm
    set A := t.foldl (fun a k => a ||| (k ^^^ s)) 0 with hA
    -- the accumulated difference is the full window
    have hAwin : A = winMask lo f := by
      apply Nat.eq_of_testBit_eq
      intro p
      rw [testBit_winMask]
      by_cases hw : lo ≤ p ∧ p < lo + f
      · rw [decide_eq_true hw]
        rw [hA, testBit_foldl]
        right
        obtain ⟨⟨k1, hk1, hb1⟩, ⟨k0, hk0, hb0⟩⟩ := hcov _ (List.mem_cons.2 (Or.inl rfl)) p hw.1 hw.2
        by_cases hsp : s.testBit p = true
        · refine ⟨k0, ?_, by rw [hb0, hsp]; simp⟩
          rcases List.mem_cons.1 hk0 with h | h
          · subst h; rw [hsp] at hb0; simp at hb0
          · exact h
        · refine ⟨k1, ?_, by rw [hb1]; simpa using hsp⟩
          rcases List.mem_cons.1 hk1 with h | h
          · subst h; exact absurd hb1 hsp
          · exact h
      · rw [decide_eq_false hw]
        rw [Bool.eq_false_iff]
        intro hp
        rw [hA, testBit_foldl] at hp
        rcases hp with hp | ⟨k, hk, hkp⟩
        · simp at hp
        · exact hkp (ht k hk p hw)
    -- the run stops exactly at the end of the cell
    have hrest : grow f s A (cs.flatMap Cell.keys) = ([], A, cs.flatMap Cell.keys) := by
      cases cs with
      | nil => simp [grow]
      | cons d cs' =>
        obtain ⟨dkeys, dlo, dz⟩ := d
        cases dkeys with
        | nil => exact absurd rfl (hne _ (List.mem_cons.2 (Or.inr (List.mem_cons.2 (Or.inl rfl)))))
        | cons h u =>
          simp only [List.flatMap_cons, List.cons_append]
          apply grow_stop
          rintro ⟨lo', hlo'⟩
          have hsep1 := hsep.1 h (by simp)
          apply hsep1
          intro p hp
          dsimp only at hp ⊢
          by_contra hne'
          have hhs : h.testBit p ≠ s.testBit p := by rw [hsz p hp]; exact hne'
          have h1 := hlo' p (by
            rw [Nat.testBit_or, Nat.testBit_xor]
            cases hh : h.testBit p <;> cases hs' : s.testBit p <;> simp_all)
          by_cases hf : f = 0
          · subst hf; omega
          · have h2 := hlo' lo (by
              rw [Nat.testBit_or, hAwin, testBit_winMask]; simp; omega)
            have h3 := hlo' (lo + f - 1) (by
              rw [Nat.testBit_or, hAwin, testBit_winMask]; simp; omega)
            omega
    have hgrow : grow f s 0 (t ++ cs.flatMap Cell.keys) = (t, A, cs.flatMap Cell.keys) := by
      rw [grow_block f s lo _ t 0 (by simp) ht, ← hA, hrest]
      simp
    have hbase : andNot s A = andNot z (winMask lo f) := by
      rw [hAwin]
      apply Nat.eq_of_testBit_eq
      intro p
      rw [testBit_andNot, testBit_andNot, testBit_winMask]
      by_cases hw : lo ≤ p ∧ p < lo + f
      · simp [hw]
      · rw [hsz p hw]
    have ih := md1 f cs (i + (s :: t).length) (fun c hc => hne c (by simp [hc]))
      (fun c hc => hC1 c (by simp [hc])) (fun c hc => hcov c (by simp [hc]))
      (by cases cs with
          | nil => trivial
          | cons d cs' => exact hsep.2)
    simp only [List.flatMap_cons, List.cons_append]
    rw [runs, hgrow]
    simp only [expect, List.map_cons]
    rw [hbase, hAwin]
    simp only [List.length_cons] at ih ⊢
    rw [show i + 1 + t.length = i + (t.length + 1) by omega, ih]

/-! ## Properties of the predicted runs -/

theorem expect_fst (f : ℕ) : ∀ (i : ℕ) (cs : List Cell), (expect f i cs).map Prod.fst = cs
  | _, [] => rfl
  | i, c :: cs => by simp [expect, expect_fst f _ cs]

theorem expect_shape (f : ℕ) : ∀ (i : ℕ) (cs : List Cell) (q : Cell × Run),
    q ∈ expect f i cs → q.2.keys = q.1.keys ∧ q.2.win = winMask q.1.lo f ∧
      q.2.base = andNot q.1.z (winMask q.1.lo f)
  | _, [], q, hq => by simp [expect] at hq
  | i, c :: cs, q, hq => by
    simp only [expect, List.mem_cons] at hq
    rcases hq with rfl | hq
    · simp
    · exact expect_shape f _ cs q hq

theorem expect_start_ge (f : ℕ) : ∀ (i : ℕ) (cs : List Cell) (q : Cell × Run),
    q ∈ expect f i cs → i ≤ q.2.start
  | _, [], q, hq => by simp [expect] at hq
  | i, c :: cs, q, hq => by
    simp only [expect, List.mem_cons] at hq
    rcases hq with rfl | hq
    · simp
    · have := expect_start_ge f _ cs q hq; omega

/-- Starts are strictly increasing, and the cells keep their order. -/
theorem expect_pairwise (f : ℕ) (P : Cell → Cell → Prop) : ∀ (i : ℕ) (cs : List Cell),
    (∀ c ∈ cs, c.keys ≠ []) → cs.Pairwise P →
    (expect f i cs).Pairwise (fun a b => a.2.start < b.2.start ∧ P a.1 b.1)
  | _, [], _, _ => by simp [expect]
  | i, c :: cs, hne, hP => by
    simp only [expect, List.pairwise_cons]
    rw [List.pairwise_cons] at hP
    refine ⟨fun q hq => ⟨?_, ?_⟩, expect_pairwise f P _ cs (fun c hc => hne c (by simp [hc])) hP.2⟩
    · have h1 := expect_start_ge f _ cs q hq
      have h2 : c.keys.length ≠ 0 := by
        simpa [List.length_eq_zero_iff] using hne c (by simp)
      omega
    · apply hP.1
      have := List.mem_map_of_mem (f := Prod.fst) hq
      rwa [expect_fst] at this

theorem pairwise_cases {α : Type*} {R : α → α → Prop} :
    ∀ {l : List α}, l.Pairwise R → ∀ {a b : α}, a ∈ l → b ∈ l → a = b ∨ R a b ∨ R b a
  | [], _, _, _, ha, _ => by simp at ha
  | x :: l, h, a, b, ha, hb => by
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.1 ha with ha' | ha' <;> rcases List.mem_cons.1 hb with hb' | hb'
    · exact Or.inl (ha'.trans hb'.symm)
    · rw [ha']; exact Or.inr (Or.inl (h.1 _ hb'))
    · rw [hb']; exact Or.inr (Or.inr (h.1 _ ha'))
    · exact pairwise_cases h.2 ha' hb'

/-! ## Window lemmas -/

theorem agreeOut_iff_mask (lo f x y : ℕ) :
    AgreeOut lo f x y ↔ ∀ p, (winMask lo f).testBit p = false → x.testBit p = y.testBit p := by
  simp only [AgreeOut, testBit_winMask, decide_eq_false_iff_not]

theorem loOf_spec (f lo : ℕ) : winMask (loOf f (winMask lo f)) f = winMask lo f := by
  have h : ∃ lo', winMask lo f = winMask lo' f := ⟨lo, rfl⟩
  rw [loOf, dif_pos h]
  exact (Classical.choose_spec h).symm

theorem loOf_eq (f lo : ℕ) (hf : 1 ≤ f) : loOf f (winMask lo f) = lo := by
  have h := loOf_spec f lo
  set lo' := loOf f (winMask lo f)
  have e : ∀ p, decide (lo' ≤ p ∧ p < lo' + f) = decide (lo ≤ p ∧ p < lo + f) := by
    intro p; rw [← testBit_winMask, ← testBit_winMask, h]
  have a := e lo
  have b := e lo'
  simp only [decide_eq_decide] at a b
  omega

/-- Passing the check means agreeing with `z_V` outside `B_V`, i.e. `x ∈ V` by (C1). -/
theorem passes_iff (x z lo f : ℕ) (R : Run) (hw : R.win = winMask lo f)
    (hb : R.base = andNot z (winMask lo f)) : Passes x R ↔ AgreeOut lo f x z := by
  rw [Passes, hw, hb, AgreeOut]
  constructor
  · intro h p hp
    have := congrArg (fun n => n.testBit p) h
    simp only [testBit_andNot, Nat.testBit_xor, testBit_winMask, decide_eq_false hp,
      Nat.zero_testBit] at this
    revert this
    cases x.testBit p <;> cases z.testBit p <;> simp
  · intro h
    apply Nat.eq_of_testBit_eq
    intro p
    simp only [testBit_andNot, Nat.testBit_xor, testBit_winMask, Nat.zero_testBit]
    by_cases hp : lo ≤ p ∧ p < lo + f
    · simp [hp]
    · rw [h p hp]; simp

/-- Within one cell, comparing keys is comparing windows. -/
theorem lt_iff_window (lo f x y : ℕ) (h : AgreeOut lo f x y) :
    x < y ↔ (x >>> lo) % 2 ^ f < (y >>> lo) % 2 ^ f := by
  have hlow : x % 2 ^ lo = y % 2 ^ lo := by
    apply Nat.eq_of_testBit_eq; intro p
    simp only [Nat.testBit_mod_two_pow]
    by_cases hp : p < lo
    · rw [h p (by omega)]
    · simp [hp]
  have hhigh : x >>> lo >>> f = y >>> lo >>> f := by
    apply Nat.eq_of_testBit_eq; intro p
    simp only [Nat.testBit_shiftRight]
    exact h _ (by omega)
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_eq_div_pow] at hhigh
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  have ex := Nat.div_add_mod x (2 ^ lo)
  have ey := Nat.div_add_mod y (2 ^ lo)
  have ex' := Nat.div_add_mod (x / 2 ^ lo) (2 ^ f)
  have ey' := Nat.div_add_mod (y / 2 ^ lo) (2 ^ f)
  rw [hhigh] at ex'
  have hP : 0 < 2 ^ lo := Nat.two_pow_pos lo
  have hlt : x % 2 ^ lo < 2 ^ lo := Nat.mod_lt _ hP
  have hXY : x < y ↔ x / 2 ^ lo < y / 2 ^ lo := by
    constructor
    · intro hxy
      by_contra hc
      have h1 : 2 ^ lo * (y / 2 ^ lo) ≤ 2 ^ lo * (x / 2 ^ lo) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    · intro hxy
      have h1 : 2 ^ lo * (x / 2 ^ lo + 1) ≤ 2 ^ lo * (y / 2 ^ lo) :=
        Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_add, Nat.mul_one] at h1
      omega
  rw [hXY]
  omega

/-! ## The hypotheses (C0), (C1), coverage, on the sampled cells -/

/-- Hypotheses on the listed cells (the cells meeting the sample, in sorted order), for the
key set `A`; the cell of `c` is `V(c) = {y ∈ A : AgreeOut c.lo f y c.z}` (C1).
* `ne`: each listed cell meets the sample;
* `mem`: each sample key of `c` lies in `A` and in `V(c)`;
* `cov`: coverage (every window bit takes both values on the sample part);
* `C0`: cells are intervals in order (every key of an earlier cell is smaller). -/
structure Hyp (f : ℕ) (A : Set ℕ) (cs : List Cell) : Prop where
  ne : ∀ c ∈ cs, c.keys ≠ []
  mem : ∀ c ∈ cs, ∀ k ∈ c.keys, k ∈ A ∧ AgreeOut c.lo f k c.z
  cov : ∀ c ∈ cs, ∀ p, c.lo ≤ p → p < c.lo + f →
    (∃ k ∈ c.keys, k.testBit p = true) ∧ (∃ k ∈ c.keys, k.testBit p = false)
  C0 : cs.Pairwise (fun c d => ∀ x ∈ A, ∀ y ∈ A,
    AgreeOut c.lo f x c.z → AgreeOut d.lo f y d.z → x < y)

theorem Hyp.sep {f : ℕ} {A : Set ℕ} : ∀ {cs : List Cell}, Hyp f A cs → Sep f cs
  | [], _ => trivial
  | [_], _ => trivial
  | c :: d :: cs, h => by
    refine ⟨?_, Hyp.sep ⟨fun e he => h.ne e (by simp [he]),
      fun e he => h.mem e (by simp [he]), fun e he => h.cov e (by simp [he]),
      (List.pairwise_cons.1 h.C0).2⟩⟩
    intro k hk hagree
    have hkd : k ∈ d.keys := List.mem_of_mem_head? hk
    obtain ⟨hA, hd⟩ := h.mem d (by simp) k hkd
    have := (List.pairwise_cons.1 h.C0).1 d (by simp) k hA k hA hagree hd
    exact lt_irrefl _ this

/-- MD1 under the bundled hypotheses. -/
theorem md1' {f : ℕ} {A : Set ℕ} {cs : List Cell} (h : Hyp f A cs) (i : ℕ) :
    runs f i (cs.flatMap Cell.keys) = (expect f i cs).map Prod.snd :=
  md1 f cs i h.ne (fun c hc k hk => (h.mem c hc k hk).2) h.cov h.sep

/-- **MD1, consequences.** Every run is the sample part of a listed cell, is valid, has
window `B_V`, base `z_V AND NOT B_V`, and (for `f ≥ 1`) `lo_R = lo_V`; run starts strictly
increase along the list of runs. -/
theorem md1_runs {f : ℕ} {A : Set ℕ} {cs : List Cell} (h : Hyp f A cs) (i : ℕ) :
    (∀ R ∈ runs f i (cs.flatMap Cell.keys), ∃ c ∈ cs, R.keys = c.keys ∧
      R.win = winMask c.lo f ∧ R.base = andNot c.z (winMask c.lo f) ∧ Valid f R ∧
      (1 ≤ f → loOf f R.win = c.lo)) ∧
    (runs f i (cs.flatMap Cell.keys)).Pairwise (fun R R' => R.start < R'.start) := by
  rw [md1' h]
  constructor
  · intro R hR
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hR
    have hc : q.1 ∈ cs := by
      have := List.mem_map_of_mem (f := Prod.fst) hq; rwa [expect_fst] at this
    obtain ⟨h1, h2, h3⟩ := expect_shape f i cs q hq
    exact ⟨q.1, hc, h1, h2, h3, ⟨_, h2⟩, fun hf => by rw [h2]; exact loOf_eq f _ hf⟩
  · rw [List.pairwise_map]
    exact (expect_pairwise f (fun _ _ => True) i cs h.ne
      (List.Pairwise.imp (fun _ => trivial) h.C0)).imp (fun h => h.1)

/-! ## Lemma MD2 -/

/-- **Lemma MD2 (a).** A key `x` that passes the check of a run lies in that run's cell
(by (C1)) and its label is (start of the cell's run, `x` restricted to `B_V`). -/
theorem md2_label {f : ℕ} {A : Set ℕ} {cs : List Cell} (h : Hyp f A cs) (i : ℕ)
    {R : Run} (hR : R ∈ runs f i (cs.flatMap Cell.keys)) {x : ℕ} (hx : Passes x R) :
    ∃ c ∈ cs, R.keys = c.keys ∧ AgreeOut c.lo f x c.z ∧
      (1 ≤ f → label f R x = R.start * 2 ^ f + (x >>> c.lo) % 2 ^ f) := by
  obtain ⟨c, hc, hk, hw, hb, -, hlo⟩ := (md1_runs h i).1 R hR
  refine ⟨c, hc, hk, (passes_iff x c.z c.lo f R hw hb).1 hx, fun hf => ?_⟩
  rw [label, hlo hf, Nat.and_two_pow_sub_one_eq_mod]

/-- **Lemma MD2 (b).** Labels are strictly increasing on the labelled keys of `A`. -/
theorem md2_mono {f : ℕ} {A : Set ℕ} {cs : List Cell} (h : Hyp f A cs) (i : ℕ)
    {R R' : Run} (hR : R ∈ runs f i (cs.flatMap Cell.keys))
    (hR' : R' ∈ runs f i (cs.flatMap Cell.keys))
    {x y : ℕ} (hxA : x ∈ A) (hyA : y ∈ A) (hx : Passes x R) (hy : Passes y R')
    (hxy : x < y) : label f R x < label f R' y := by
  rw [md1' h] at hR hR'
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hR
  obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hR'
  obtain ⟨-, hw, hb⟩ := expect_shape f i cs q hq
  obtain ⟨-, hw', hb'⟩ := expect_shape f i cs q' hq'
  have hxV := (passes_iff x _ _ f _ hw hb).1 hx
  have hyV := (passes_iff y _ _ f _ hw' hb').1 hy
  have hP := expect_pairwise f _ i cs h.ne h.C0
  have hwlt : ∀ (R : Run) (u : ℕ), (u >>> loOf f R.win) &&& (2 ^ f - 1) < 2 ^ f := by
    intro R u
    rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by positivity)
  rcases pairwise_cases hP hq hq' with rfl | ⟨hst, hord⟩ | ⟨-, hord⟩
  · -- same cell: compare the windows
    have hxy' : AgreeOut q.1.lo f x y := hxV.trans hyV.symm
    set lo' := loOf f q.2.win with hlo'
    have hm : winMask lo' f = winMask q.1.lo f := by rw [hlo', hw]; exact loOf_spec f _
    have hxy'' : AgreeOut lo' f x y := by
      rw [agreeOut_iff_mask, hm, ← agreeOut_iff_mask]; exact hxy'
    have := (lt_iff_window lo' f x y hxy'').1 hxy
    rw [label, label, ← hlo', Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]
    omega
  · -- earlier cell: earlier start
    have h1 := hwlt q.2 x
    have h2 : (q.2.start + 1) * 2 ^ f ≤ q'.2.start * 2 ^ f := Nat.mul_le_mul_right _ hst
    rw [label, label]
    rw [Nat.add_mul, one_mul] at h2
    omega
  · -- later cell: impossible by (C0)
    exact absurd (hord y hyA x hxA hyV hxV) (by omega)

/-! ## Lemma MD3 (with coverage) -/

/-- Sample key of run `R` in the `Q`-class of `x`. -/
def InClass (Q x : ℕ) (R : Run) : Prop := ∃ s ∈ R.keys, s &&& Q = x &&& Q

/-- `x` is labelled by run `R`: `H[x AND Q] = R` (the only run with a sample key of the
class, so no `⊥`), `R` is valid, and the XOR/AND check passes. -/
def Labelled (f Q : ℕ) (rs : List Run) (x : ℕ) (R : Run) : Prop :=
  R ∈ rs ∧ InClass Q x R ∧ (∀ R' ∈ rs, InClass Q x R' → R' = R) ∧ Valid f R ∧ Passes x R

/-- **Lemma MD3 (corrected: with coverage, so that the runs are exact including full
windows).** Every `x ∈ A` of a listed cell `c` whose `Q`-class is pure (all keys of `A` in
the class lie in `V(c)`) and meets the sample is labelled, by the run of its own cell. -/
theorem md3 {f : ℕ} {A : Set ℕ} {cs : List Cell} (h : Hyp f A cs) (i Q : ℕ)
    {c : Cell} (hc : c ∈ cs) {x : ℕ} (hxA : x ∈ A) (hxV : AgreeOut c.lo f x c.z)
    (hpure : ∀ y ∈ A, y &&& Q = x &&& Q → AgreeOut c.lo f y c.z)
    (hmeet : ∃ d ∈ cs, ∃ s ∈ d.keys, s &&& Q = x &&& Q) :
    ∃ R, R.keys = c.keys ∧ Labelled f Q (runs f i (cs.flatMap Cell.keys)) x R := by
  have hP := expect_pairwise f _ i cs h.ne h.C0
  have hcm : c ∈ (expect f i cs).map Prod.fst := by rwa [expect_fst]
  obtain ⟨q, hq, hq1⟩ := List.mem_map.1 hcm
  obtain ⟨hk, hw, hb⟩ := expect_shape f i cs q hq
  rw [hq1] at hk hw hb
  -- a run with a sample key in the class is the run of `c`
  have huniq : ∀ q' ∈ expect f i cs, InClass Q x q'.2 → q' = q := by
    intro q' hq' ⟨s, hs, hsQ⟩
    obtain ⟨hk', -, -⟩ := expect_shape f i cs q' hq'
    have hq'c : q'.1 ∈ cs := by
      have := List.mem_map_of_mem (f := Prod.fst) hq'; rwa [expect_fst] at this
    rw [hk'] at hs
    obtain ⟨hsA, hsV'⟩ := h.mem _ hq'c s hs
    have hsV : AgreeOut q.1.lo f s q.1.z := hq1 ▸ hpure s hsA hsQ
    rcases pairwise_cases hP hq' hq with e | ⟨-, hord⟩ | ⟨-, hord⟩
    · exact e
    · exact absurd (hord s hsA s hsA hsV' hsV) (lt_irrefl _)
    · exact absurd (hord s hsA s hsA hsV hsV') (lt_irrefl _)
  refine ⟨q.2, hk, ?_⟩
  rw [md1' h]
  refine ⟨List.mem_map_of_mem hq, ?_, ?_, ⟨_, hw⟩, (passes_iff x c.z c.lo f _ hw hb).2 hxV⟩
  · obtain ⟨d, hd, s, hs, hsQ⟩ := hmeet
    have hdm : d ∈ (expect f i cs).map Prod.fst := by rwa [expect_fst]
    obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hdm
    have hin : InClass Q x q'.2 := ⟨s, by rw [(expect_shape f i cs q' hq').1]; exact hs, hsQ⟩
    rw [← huniq q' hq' hin]; exact hin
  · intro R' hR' hin
    obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hR'
    rw [huniq q' hq' hin]

/-- Keys with impure classes are never mislabelled: passing the check of the run of a cell
`d` puts the key in `V(d)` (so a key of another cell always fails). -/
theorem no_mislabel {f : ℕ} {A : Set ℕ} {cs : List Cell} (h : Hyp f A cs) (i : ℕ)
    {c d : Cell} (hc : c ∈ cs) (hd : d ∈ cs) (hcd : c ≠ d) {x : ℕ} (hxA : x ∈ A)
    (hxV : AgreeOut c.lo f x c.z) {R : Run} (hR : R ∈ runs f i (cs.flatMap Cell.keys))
    (hRd : ∀ q ∈ expect f i cs, q.2 = R → q.1 = d) : ¬ Passes x R := by
  intro hx
  rw [md1' h] at hR
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hR
  have hqd := hRd q hq rfl
  obtain ⟨-, hw, hb⟩ := expect_shape f i cs q hq
  have hxd := (passes_iff x _ _ f _ hw hb).1 hx
  rw [hqd] at hxd
  have hP := h.C0
  rcases pairwise_cases hP hc hd with e | hord | hord
  · exact hcd e
  · exact lt_irrefl _ (hord x hxA x hxA hxV hxd)
  · exact lt_irrefl _ (hord x hxA x hxA hxd hxV)

/-! ## The window test of step 2 -/

/-- Index of the lowest set bit of `z` (the note's `msb(z AND -z)`). -/
noncomputable def lowBit (z : ℕ) : ℕ :=
  if h : ∃ p, z.testBit p = true then Nat.find h else 0

/-- The step-2 test `msb(z) - msb(z AND -z) ≤ f - 1` decides `Fits f z` for `z ≠ 0`, `f ≥ 1`
(`msb = Nat.log2`). -/
theorem fits_iff_msb (f z : ℕ) (hz : z ≠ 0) (hf : 1 ≤ f) :
    Fits f z ↔ z.log2 - lowBit z ≤ f - 1 := by
  have hex : ∃ p, z.testBit p = true := Nat.exists_testBit_of_ne_zero hz
  have hlow : z.testBit (lowBit z) = true := by
    rw [lowBit, dif_pos hex]; exact Nat.find_spec hex
  have hmin : ∀ p, p < lowBit z → z.testBit p = false := by
    intro p hp
    rw [lowBit, dif_pos hex] at hp
    have := Nat.find_min hex hp
    simpa using this
  have hhi : z.testBit z.log2 = true := Nat.testBit_log2 hz
  have hmax : ∀ p, z.log2 < p → z.testBit p = false := by
    intro p hp
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le Nat.lt_log2_self
      (Nat.pow_le_pow_right (by norm_num) hp))
  constructor
  · rintro ⟨lo, hlo⟩
    have h1 := hlo _ hlow
    have h2 := hlo _ hhi
    omega
  · intro h
    refine ⟨lowBit z, fun p hp => ⟨?_, ?_⟩⟩
    · by_contra hc
      rw [hmin p (by omega)] at hp; exact absurd hp (by simp)
    · by_contra hc
      rw [hmax p (by omega)] at hp; exact absurd hp (by simp)

/-! ## Lemma P: the deterministic counting -/

/-- Masked values agree when the words agree on every position of `Q`. -/
theorem masked_eq (Q x y : ℕ) (h : ∀ p, Q.testBit p = true → x.testBit p = y.testBit p) :
    x &&& Q = y &&& Q := by
  apply Nat.eq_of_testBit_eq; intro p
  simp only [Nat.testBit_and]
  cases hq : Q.testBit p
  · simp
  · rw [h p hq]

/-- If the band lies outside `Q`, every key of a unit has the unit's masked base. -/
theorem masked_eq_base (Q lo f x z : ℕ)
    (hQ : ∀ p, lo ≤ p → p < lo + f → Q.testBit p = false) (hx : AgreeOut lo f x z) :
    x &&& Q = z &&& Q :=
  masked_eq Q x z fun p hp => hx p fun hw => by rw [hQ p hw.1 hw.2] at hp; exact absurd hp (by simp)

/-- Free bits: varying a word on a finite set `M` of positions gives `2^|M|` words. -/
theorem vary_bits (x : ℕ) (M : Finset ℕ) :
    ∃ T : Finset ℕ, T.card = 2 ^ M.card ∧ ∀ y ∈ T, ∀ p ∉ M, y.testBit p = x.testBit p := by
  induction M using Finset.induction_on with
  | empty => exact ⟨{x}, by simp, by simp⟩
  | insert a M ha ih =>
    obtain ⟨T, hT, hTb⟩ := ih
    refine ⟨T ∪ T.image (fun y => y ^^^ 2 ^ a), ?_, ?_⟩
    · have hdisj : Disjoint T (T.image (fun y => y ^^^ 2 ^ a)) := by
        rw [Finset.disjoint_left]
        intro y hy hy'
        obtain ⟨y', hy'T, rfl⟩ := Finset.mem_image.1 hy'
        have e1 := hTb _ hy a ha
        have e2 := hTb _ hy'T a ha
        rw [Nat.testBit_xor, Nat.testBit_two_pow_self, e2] at e1
        cases hb : x.testBit a <;> simp [hb] at e1
      have hinj : Set.InjOn (fun y => y ^^^ 2 ^ a) T := by
        intro u _ v _ e
        have := congrArg (· ^^^ 2 ^ a) e
        simpa [Nat.xor_assoc] using this
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj, hT,
        Finset.card_insert_of_notMem ha, pow_succ]
      ring
    · intro y hy p hp
      rw [Finset.mem_insert, not_or] at hp
      rcases Finset.mem_union.1 hy with hy | hy
      · exact hTb y hy p hp.2
      · obtain ⟨y', hy'T, rfl⟩ := Finset.mem_image.1 hy
        rw [Nat.testBit_xor, Nat.testBit_two_pow, hTb y' hy'T p hp.2]
        simp [Ne.symm hp.1]

/-- The multiples of 4 in an interval of length `l`. -/
def mult4 (a l : ℕ) : Finset ℕ := (Finset.Ico a (a + l)).filter (fun p => p % 4 = 0)

theorem card_mult4_ge (a l : ℕ) : l / 4 ≤ (mult4 a l).card := by
  have : (Finset.range (l / 4)).card ≤ (mult4 a l).card := by
    apply Finset.card_le_card_of_injOn (fun j => (a + 3) / 4 * 4 + 4 * j)
    · intro j hj
      simp only [Finset.coe_range, Set.mem_Iio] at hj
      simp only [mult4, Finset.coe_filter, Finset.mem_Ico, Set.mem_setOf_eq]
      omega
    · intro u _ v _ e
      simp only at e
      omega
  simpa using this

theorem card_mult4_le (a l : ℕ) : (mult4 a l).card ≤ (l + 3) / 4 := by
  have hsub : mult4 a l ⊆ (Finset.range ((l + 3) / 4)).image (fun j => (a + 3) / 4 * 4 + 4 * j) := by
    intro p hp
    simp only [mult4, Finset.mem_filter, Finset.mem_Ico] at hp
    simp only [Finset.mem_image, Finset.mem_range]
    exact ⟨(p - (a + 3) / 4 * 4) / 4, by omega, by omega⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

/-- Non-multiples of 4 in an interval of length `l`: at least `(3l - 3)/4`, so an
interval loses at most `3/4` of a position beyond the fraction `1/4`. -/
theorem card_nonmult4_ge (a l : ℕ) :
    3 * l ≤ 4 * ((Finset.Ico a (a + l)).filter (fun p => p % 4 ≠ 0)).card + 3 := by
  have h := Finset.card_filter_add_card_filter_not
    (s := Finset.Ico a (a + l)) (fun p => p % 4 = 0)
  have h2 := card_mult4_le a l
  simp only [Nat.card_Ico, add_tsub_cancel_left] at h
  simp only [mult4] at h2
  simp only [ne_eq]
  omega

/-- **Lemma P, class size.** Let `Q` contain no multiple of 4 of the band `[lo, lo + mu)`.
For every word `x` there are at least `2^⌊mu/4⌋` words that agree with `x` outside the
band and have the same masked value `y AND Q = x AND Q`. -/
theorem lemmaP_class_size (Q lo mu x : ℕ)
    (hQ : ∀ p, lo ≤ p → p < lo + mu → p % 4 = 0 → Q.testBit p = false) :
    ∃ T : Finset ℕ, 2 ^ (mu / 4) ≤ T.card ∧
      ∀ y ∈ T, AgreeOut lo mu y x ∧ y &&& Q = x &&& Q := by
  obtain ⟨T, hT, hTb⟩ := vary_bits x (mult4 lo mu)
  refine ⟨T, ?_, fun y hy => ⟨?_, ?_⟩⟩
  · rw [hT]; exact Nat.pow_le_pow_right (by norm_num) (card_mult4_ge lo mu)
  · intro p hp
    exact hTb y hy p (by simp only [mult4, Finset.mem_filter, Finset.mem_Ico]; tauto)
  · apply masked_eq
    intro p hp
    apply hTb y hy p
    simp only [mult4, Finset.mem_filter, Finset.mem_Ico]
    rintro ⟨⟨h1, h2⟩, h3⟩
    rw [hQ p h1 h2 h3] at hp; exact absurd hp (by simp)

/-- **Lemma P, class size inside the unit.** If the unit `{y : AgreeOut lo mu y z}` lies in
`A` (all `2^mu` band values occur, as in RSUH) and `x` is in the unit, then the `Q`-class
of `x` contains at least `2^⌊mu/4⌋` keys of `A` from `x`'s own unit. -/
theorem lemmaP_class_in_unit (Q lo mu x z : ℕ) (A : Set ℕ)
    (hQ : ∀ p, lo ≤ p → p < lo + mu → p % 4 = 0 → Q.testBit p = false)
    (hcube : ∀ y, AgreeOut lo mu y z → y ∈ A) (hx : AgreeOut lo mu x z) :
    ∃ T : Finset ℕ, 2 ^ (mu / 4) ≤ T.card ∧
      ∀ y ∈ T, y ∈ A ∧ AgreeOut lo mu y z ∧ y &&& Q = x &&& Q := by
  obtain ⟨T, hT, hTb⟩ := lemmaP_class_size Q lo mu x hQ
  exact ⟨T, hT, fun y hy => ⟨hcube y ((hTb y hy).1.trans hx), (hTb y hy).1.trans hx,
    (hTb y hy).2⟩⟩

/-- **Lemma P, sibling count.** If `Q` contains every non-multiple of 4 of the band, the
band values `g' < 2^mu` that agree with `g` on `Q ∩ band` number at most `2^⌈mu/4⌉`. -/
theorem lemmaP_siblings (Q lo mu g : ℕ)
    (hQ : ∀ p, lo ≤ p → p < lo + mu → p % 4 ≠ 0 → Q.testBit p = true) :
    ((Finset.range (2 ^ mu)).filter (fun g' =>
        ∀ j < mu, Q.testBit (lo + j) = true → g'.testBit j = g.testBit j)).card
      ≤ 2 ^ ((mu + 3) / 4) := by
  set free := (Finset.range mu).filter (fun j => (lo + j) % 4 = 0)
  have hfree : free.card ≤ (mu + 3) / 4 := by
    have : free.card = (mult4 lo mu).card := by
      apply Finset.card_bij (fun j _ => lo + j)
      · intro j hj
        simp only [free, Finset.mem_filter, Finset.mem_range] at hj
        simp only [mult4, Finset.mem_filter, Finset.mem_Ico]; omega
      · intro u _ v _ e; omega
      · intro p hp
        simp only [mult4, Finset.mem_filter, Finset.mem_Ico] at hp
        exact ⟨p - lo, by simp only [free, Finset.mem_filter, Finset.mem_range]; omega,
          by omega⟩
    rw [this]; exact card_mult4_le lo mu
  calc _ ≤ free.powerset.card := by
        apply Finset.card_le_card_of_injOn (fun g' => free.filter (fun j => g'.testBit j = true))
        · intro g' _
          simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff,
            Finset.coe_subset]
          exact Finset.filter_subset _ _
        · intro u hu v hv e
          simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hu hv
          simp only at e
          apply Nat.eq_of_testBit_eq
          intro j
          by_cases hj : j < mu
          · by_cases hjf : j ∈ free
            · have := congrArg (fun s : Finset ℕ => j ∈ s) e
              simp only [Finset.mem_filter, hjf, true_and, eq_iff_iff] at this
              cases hu' : u.testBit j <;> cases hv' : v.testBit j <;> simp_all
            · simp only [free, Finset.mem_filter, Finset.mem_range, not_and] at hjf
              have hq := hQ (lo + j) (by omega) (by omega) (hjf hj)
              rw [hu.2 j hj hq, hv.2 j hj hq]
          · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hu.1 (Nat.pow_le_pow_right (by norm_num)
                (by omega))),
              Nat.testBit_lt_two_pow (lt_of_lt_of_le hv.1 (Nat.pow_le_pow_right (by norm_num)
                (by omega)))]
    _ = 2 ^ free.card := Finset.card_powerset _
    _ ≤ 2 ^ ((mu + 3) / 4) := Nat.pow_le_pow_right (by norm_num) hfree

end V63B.MaskedDict

open V63B.MaskedDict in
#print axioms md1
open V63B.MaskedDict in
#print axioms md1_runs
open V63B.MaskedDict in
#print axioms md2_label
open V63B.MaskedDict in
#print axioms md2_mono
open V63B.MaskedDict in
#print axioms md3
open V63B.MaskedDict in
#print axioms no_mislabel
open V63B.MaskedDict in
#print axioms lemmaP_class_in_unit
open V63B.MaskedDict in
#print axioms lemmaP_siblings
open V63B.MaskedDict in
#print axioms card_nonmult4_ge
open V63B.MaskedDict in
#print axioms fits_iff_msb
open V63B.MaskedDict in
#print axioms masked_eq_base
