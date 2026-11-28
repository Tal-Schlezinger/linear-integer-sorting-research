/-
v63 lean_cushion (a): MASKHASH Lemma MH-correct (wild/note.md, Section 2.1).

Self-contained; core Lean 4 only (no Mathlib, no Batteries). Checked with Lean 4.36.0-rc2.

Conventions.
* Keys are natural numbers (W-bit words are the naturals below 2^W; W plays no role in
  correctness, so it does not appear).
* A dyadic interval of *width exponent* k with representative r is
    dy k r = { x : x / 2^k = r / 2^k } = [ start k r , start k r + 2^k - 1 ],
  start k r = r / 2^k * 2^k.  The note's I_G (positions > hi_G fixed) is dy (hi_G + 1) r_G;
  the singleton {r_G} (D_G = 0) is dy 0 r_G.
* The field of x on positions [lo, k-1] is  fld lo k x = x / 2^lo % 2^(k - lo)
  (= (x >> lo) AND (2^(k-lo) - 1), the note's field with h = k - 1).

Contents (all proved, no `sorry`):
 Part 1  arithmetic of dyadic intervals and fields
   decomp, field_order          -- keys agreeing above k-1 and below lo are ordered by the field
   inDy_iff                     -- dy k r is the integer interval [start, start + 2^k - 1]
   dy_nested, dy_laminar        -- dyadic intervals are disjoint or nested
 Part 2  bit-level bridges used by the algorithm
   orAll, testBit_orAll         -- D_G = OR_{x in G} (x XOR r) contains every x XOR r
   div_eq_of_or_lt              -- D < 2^k  ==> every key of G lies in dy k r
   mod_eq_of_or_mod             -- D % 2^lo = 0 ==> every key agrees with r below lo
   lowZeros, mod_lowZeros       -- lsb(D) as a function, and D % 2^lsb(D) = 0
   lt_two_pow_log2              -- msb: D < 2^(log2 D + 1)
 Part 3  the cluster scan (Step 4 of MASKHASH) on abstract integer intervals
   scan, scan_sub, scan_roots_ordered, scan_partition
 Part 4  the label theorem (Steps 5 and 6)
   labels_correct               -- x < y  iff  (cluster x, field x) <lex (cluster y, field y)
   labels_injective
 Part 5  assembly: nice groups -> sorted intervals -> clusters -> labels
   mh_correct
-/

namespace Cushion.MH

/-! ## Part 1. Dyadic intervals and fields -/

/-- The field of `x` on positions `lo .. k-1`. -/
def fld (lo k x : Nat) : Nat := x / 2 ^ lo % 2 ^ (k - lo)

theorem decomp {lo k : Nat} (hl : lo ≤ k) (x : Nat) :
    x = 2 ^ k * (x / 2 ^ k) + 2 ^ lo * fld lo k x + x % 2 ^ lo := by
  have e1 := (Nat.div_add_mod x (2 ^ lo)).symm
  have e2 := (Nat.div_add_mod (x / 2 ^ lo) (2 ^ (k - lo))).symm
  have e3 : x / 2 ^ lo / 2 ^ (k - lo) = x / 2 ^ k := by
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.add_sub_cancel' hl]
  have e4 : 2 ^ k = 2 ^ lo * 2 ^ (k - lo) := by
    rw [← Nat.pow_add, Nat.add_sub_cancel' hl]
  rw [e3] at e2
  unfold fld
  generalize x / 2 ^ k = Q at e2 ⊢
  generalize x / 2 ^ lo % 2 ^ (k - lo) = f at e2 ⊢
  generalize x / 2 ^ lo = q at e1 e2
  subst e2
  rw [e4, Nat.mul_add, Nat.mul_assoc] at *
  exact e1

theorem fld_lt (lo k x : Nat) : fld lo k x < 2 ^ (k - lo) := Nat.mod_lt _ (Nat.two_pow_pos _)

/-- **Field order.** Keys that agree on all positions `≥ k` and on all positions `< lo`
are ordered by their field on `[lo, k-1]`. -/
theorem field_order {lo k x y : Nat} (hl : lo ≤ k)
    (hhi : x / 2 ^ k = y / 2 ^ k) (hlo : x % 2 ^ lo = y % 2 ^ lo) :
    x < y ↔ fld lo k x < fld lo k y := by
  have ex := decomp hl x
  have ey := decomp hl y
  rw [hhi, hlo] at ex
  constructor
  · intro hxy
    rcases Nat.lt_or_ge (fld lo k x) (fld lo k y) with h1 | h1
    · exact h1
    · exfalso
      have : 2 ^ lo * fld lo k y ≤ 2 ^ lo * fld lo k x := Nat.mul_le_mul_left _ h1
      omega
  · intro hf
    have : 2 ^ lo * fld lo k x < 2 ^ lo * fld lo k y :=
      (Nat.mul_lt_mul_left (Nat.two_pow_pos lo)).2 hf
    omega

/-- Keys that agree above and below the field and have equal fields are equal. -/
theorem field_inj {lo k x y : Nat} (hl : lo ≤ k)
    (hhi : x / 2 ^ k = y / 2 ^ k) (hlo : x % 2 ^ lo = y % 2 ^ lo)
    (hf : fld lo k x = fld lo k y) : x = y := by
  have ex := decomp hl x
  have ey := decomp hl y
  rw [hhi, hlo, hf] at ex
  omega

def start (k r : Nat) : Nat := r / 2 ^ k * 2 ^ k

/-- Membership in the dyadic interval `dy k r`. -/
def inDy (k r x : Nat) : Prop := x / 2 ^ k = r / 2 ^ k

theorem inDy_iff (k r x : Nat) :
    inDy k r x ↔ start k r ≤ x ∧ x < start k r + 2 ^ k := by
  unfold inDy start
  have hp := Nat.two_pow_pos k
  constructor
  · intro h
    have e := Nat.div_add_mod x (2 ^ k)
    have m := Nat.mod_lt x hp
    rw [h] at e
    constructor
    · rw [Nat.mul_comm]; omega
    · rw [Nat.mul_comm]; omega
  · intro ⟨h1, h2⟩
    exact Nat.div_eq_of_lt_le h1 (by rw [Nat.add_mul, Nat.one_mul]; exact h2)

theorem inDy_self (k r : Nat) : inDy k r r := rfl

theorem inDy_start (k r : Nat) : inDy k r (start k r) := by
  rw [inDy_iff]; exact ⟨Nat.le_refl _, Nat.lt_add_of_pos_right (Nat.two_pow_pos k)⟩

/-- **Nesting.** If the dyadic intervals `dy k₁ r₁` and `dy k₂ r₂` share a point and
`k₁ ≤ k₂`, then `dy k₁ r₁ ⊆ dy k₂ r₂`. -/
theorem dy_nested {k₁ k₂ r₁ r₂ x : Nat} (hk : k₁ ≤ k₂)
    (h1 : inDy k₁ r₁ x) (h2 : inDy k₂ r₂ x) : ∀ y, inDy k₁ r₁ y → inDy k₂ r₂ y := by
  intro y hy
  unfold inDy at *
  have e : ∀ z, z / 2 ^ k₂ = z / 2 ^ k₁ / 2 ^ (k₂ - k₁) := by
    intro z; rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.add_sub_cancel' hk]
  rw [e y, hy, ← h1, ← e x, h2]

/-- **Laminarity.** Two dyadic intervals are nested or disjoint. -/
theorem dy_laminar (k₁ r₁ k₂ r₂ : Nat) :
    (∀ y, inDy k₁ r₁ y → inDy k₂ r₂ y) ∨ (∀ y, inDy k₂ r₂ y → inDy k₁ r₁ y) ∨
    (∀ y, ¬ (inDy k₁ r₁ y ∧ inDy k₂ r₂ y)) := by
  by_cases hx : ∃ x, inDy k₁ r₁ x ∧ inDy k₂ r₂ x
  · obtain ⟨x, h1, h2⟩ := hx
    rcases Nat.le_total k₁ k₂ with hk | hk
    · exact Or.inl (dy_nested hk h1 h2)
    · exact Or.inr (Or.inl (dy_nested hk h2 h1))
  · right; right
    intro y hy; exact hx ⟨y, hy⟩

/-- The dyadic interval as an inclusive pair `(start, end)`. -/
def dyIv (k r : Nat) : Nat × Nat := (start k r, start k r + 2 ^ k - 1)

theorem mem_dyIv {k r x : Nat} : inDy k r x ↔ (dyIv k r).1 ≤ x ∧ x ≤ (dyIv k r).2 := by
  rw [inDy_iff]; unfold dyIv; simp only
  have := Nat.two_pow_pos k
  omega

/-! ## Part 2. Bit-level bridges -/

/-- `orAll r G = OR_{x ∈ G} (x XOR r)`, the note's `D_G`. -/
def orAll (r : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => (x ^^^ r) ||| orAll r xs

theorem testBit_orAll {r x : Nat} {G : List Nat} (hx : x ∈ G) (i : Nat)
    (hb : (x ^^^ r).testBit i = true) : (orAll r G).testBit i = true := by
  induction G with
  | nil => cases hx
  | cons y ys ih =>
    simp only [orAll, Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.1 hx with h | h
    · subst h; exact Or.inl hb
    · exact Or.inr (ih h)

/-- If `D_G < 2^k`, every key of `G` agrees with `r` on all positions `≥ k`. -/
theorem div_eq_of_or_lt {r k : Nat} {G : List Nat} (hD : orAll r G < 2 ^ k) :
    ∀ x ∈ G, x / 2 ^ k = r / 2 ^ k := by
  intro x hx
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
  have hlt : orAll r G < 2 ^ (i + k) :=
    Nat.lt_of_lt_of_le hD (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))
  have h0 := Nat.testBit_lt_two_pow hlt
  have : (x ^^^ r).testBit (i + k) = false := by
    cases hb : (x ^^^ r).testBit (i + k) with
    | false => rfl
    | true => rw [testBit_orAll hx _ hb] at h0; cases h0
  rw [Nat.testBit_xor] at this
  revert this
  cases x.testBit (i + k) <;> cases r.testBit (i + k) <;> simp

/-- If `D_G % 2^lo = 0`, every key of `G` agrees with `r` on all positions `< lo`. -/
theorem mod_eq_of_or_mod {r lo : Nat} {G : List Nat} (hD : orAll r G % 2 ^ lo = 0) :
    ∀ x ∈ G, x % 2 ^ lo = r % 2 ^ lo := by
  intro x hx
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases hi : i < lo
  · simp only [hi, decide_true, Bool.true_and]
    have h0 : (orAll r G % 2 ^ lo).testBit i = false := by rw [hD]; exact Nat.zero_testBit i
    rw [Nat.testBit_mod_two_pow] at h0
    simp only [hi, decide_true, Bool.true_and] at h0
    have : (x ^^^ r).testBit i = false := by
      cases hb : (x ^^^ r).testBit i with
      | false => rfl
      | true => rw [testBit_orAll hx _ hb] at h0; cases h0
    rw [Nat.testBit_xor] at this
    revert this
    cases x.testBit i <;> cases r.testBit i <;> simp
  · simp [hi]

/-- msb: `D < 2^(log2 D + 1)`. -/
theorem lt_two_pow_log2 (D : Nat) : D < 2 ^ (D.log2 + 1) := Nat.lt_log2_self

/-- lsb, as the number of trailing zero bits (`0` for `D = 0`). -/
def lowZeros (D : Nat) : Nat :=
  if h : D = 0 then 0 else if D % 2 = 1 then 0 else lowZeros (D / 2) + 1
termination_by D
decreasing_by omega

theorem mod_lowZeros (D : Nat) : D % 2 ^ lowZeros D = 0 := by
  induction D using Nat.strongRecOn with
  | ind D ih =>
    unfold lowZeros
    by_cases h0 : D = 0
    · simp [h0]
    · simp only [h0, dite_false]
      by_cases h1 : D % 2 = 1
      · simp [h1, Nat.mod_one]
      · simp only [h1, ite_false]
        have hD : D = 2 * (D / 2) := by omega
        have ihD := ih (D / 2) (by omega)
        calc D % 2 ^ (lowZeros (D / 2) + 1)
            = (2 * (D / 2)) % (2 * 2 ^ lowZeros (D / 2)) := by
              rw [← hD, Nat.pow_succ, Nat.mul_comm (2 ^ lowZeros (D / 2)) 2]
          _ = 2 * (D / 2 % 2 ^ lowZeros (D / 2)) := Nat.mul_mod_mul_left ..
          _ = 0 := by rw [ihD]

/-- For `D ≠ 0` with `D < 2^k`, the lsb is below `k`, so `lo = lsb D` satisfies `lo ≤ k`. -/
theorem lowZeros_lt {D k : Nat} (h0 : D ≠ 0) (hk : D < 2 ^ k) : lowZeros D < k := by
  have hm := mod_lowZeros D
  have hle : 2 ^ lowZeros D ≤ D :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero h0) (Nat.dvd_of_mod_eq_zero hm)
  rcases Nat.lt_or_ge (lowZeros D) k with h | h
  · exact h
  · have := Nat.pow_le_pow_right (by decide : 0 < 2) h
    omega

/-- Agreement below `lo` passes to every smaller `lo'`. -/
theorem mod_eq_of_le {x r lo lo' : Nat} (hle : lo' ≤ lo) (h : x % 2 ^ lo = r % 2 ^ lo) :
    x % 2 ^ lo' = r % 2 ^ lo' := by
  have e : ∀ z, z % 2 ^ lo % 2 ^ lo' = z % 2 ^ lo' := fun z =>
    Nat.mod_mod_of_dvd z (Nat.pow_dvd_pow 2 hle)
  rw [← e x, h, e r]

/-! ## Part 3. The cluster scan on abstract intervals -/

/-- An interval `(start, end)`, inclusive. -/
abbrev Iv := Nat × Nat

def valid (J : Iv) : Prop := J.1 ≤ J.2
def sub (J R : Iv) : Prop := R.1 ≤ J.1 ∧ J.2 ≤ R.2
/-- Nested or disjoint. -/
def lam (A B : Iv) : Prop := sub A B ∨ sub B A ∨ A.2 < B.1 ∨ B.2 < A.1
/-- The sort order of Step 4: start ascending, end descending. -/
def before (A B : Iv) : Prop := A.1 < B.1 ∨ (A.1 = B.1 ∧ B.2 ≤ A.2)

instance (J R : Iv) : Decidable (sub J R) := by unfold sub; infer_instance

/-- The scan of Step 4.  `R` is the current root, `acc` the members of its cluster so far. -/
def scanFrom : Iv → List Iv → List Iv → List (Iv × List Iv)
  | R, acc, [] => [(R, acc)]
  | R, acc, J :: rest =>
    if J.1 ≤ R.2 then scanFrom R (acc ++ [J]) rest else (R, acc) :: scanFrom J [J] rest

def scan : List Iv → List (Iv × List Iv)
  | [] => []
  | J :: rest => scanFrom J [J] rest

/-- The key step: in the scan order, an interval that starts inside the current root is
contained in it. -/
theorem join_sub {R J : Iv} (hv : valid J) (hb : before R J) (hl : lam R J) (hs : J.1 ≤ R.2) :
    sub J R := by
  unfold valid at hv; unfold before at hb; unfold lam sub at hl; unfold sub
  omega

theorem sub_refl (R : Iv) : sub R R := ⟨Nat.le_refl _, Nat.le_refl _⟩

/-- All invariants of `scanFrom` at once. -/
theorem scanFrom_spec : ∀ (rest : List Iv) (R : Iv) (acc : List Iv),
    (∀ J ∈ rest, valid J) → rest.Pairwise before → rest.Pairwise lam →
    (∀ J ∈ rest, before R J ∧ lam R J) → (∀ J ∈ acc, sub J R) →
    (∀ c ∈ scanFrom R acc rest, ∀ J ∈ c.2, sub J c.1) ∧
    (∀ c ∈ scanFrom R acc rest, c.1 = R ∨ c.1 ∈ rest) ∧
    ((scanFrom R acc rest).map Prod.fst).Pairwise (fun A B => A.2 < B.1) ∧
    ((scanFrom R acc rest).map Prod.snd).flatten = acc ++ rest := by
  intro rest
  induction rest with
  | nil =>
    intro R acc _ _ _ _ hacc
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro c hc; simp [scanFrom] at hc; subst hc; exact hacc
    · intro c hc; simp [scanFrom] at hc; subst hc; exact Or.inl rfl
    · simp [scanFrom]
    · simp [scanFrom]
  | cons J rest ih =>
    intro R acc hv hpb hpl hR hacc
    have hvJ : valid J := hv J (List.mem_cons_self ..)
    have hv' : ∀ K ∈ rest, valid K := fun K hK => hv K (List.mem_cons_of_mem _ hK)
    have hpb' := (List.pairwise_cons.1 hpb).2
    have hpl' := (List.pairwise_cons.1 hpl).2
    have hJb := (List.pairwise_cons.1 hpb).1
    have hJl := (List.pairwise_cons.1 hpl).1
    have hRJ := hR J (List.mem_cons_self ..)
    have hR' : ∀ K ∈ rest, before R K ∧ lam R K := fun K hK => hR K (List.mem_cons_of_mem _ hK)
    by_cases hs : J.1 ≤ R.2
    · -- J joins the current cluster
      have hJsub := join_sub hvJ hRJ.1 hRJ.2 hs
      have hacc' : ∀ K ∈ acc ++ [J], sub K R := by
        intro K hK
        rcases List.mem_append.1 hK with h | h
        · exact hacc K h
        · simp at h; subst h; exact hJsub
      obtain ⟨a, b, c, d⟩ := ih R (acc ++ [J]) hv' hpb' hpl' hR' hacc'
      simp only [scanFrom, hs, ite_true]
      refine ⟨a, ?_, c, ?_⟩
      · intro c' hc'
        rcases b c' hc' with h | h
        · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem _ h)
      · rw [d]; simp
    · -- J opens a new cluster
      have hJJ : ∀ K ∈ [J], sub K J := by intro K hK; simp at hK; subst hK; exact sub_refl _
      have hJ' : ∀ K ∈ rest, before J K ∧ lam J K := fun K hK => ⟨hJb K hK, hJl K hK⟩
      obtain ⟨a, b, c, d⟩ := ih J [J] hv' hpb' hpl' hJ' hJJ
      simp only [scanFrom, hs, ite_false]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro c' hc'
        rcases List.mem_cons.1 hc' with h | h
        · subst h; exact hacc
        · exact a c' h
      · intro c' hc'
        rcases List.mem_cons.1 hc' with h | h
        · subst h; exact Or.inl rfl
        · rcases b c' h with h2 | h2
          · exact Or.inr (h2 ▸ List.mem_cons_self ..)
          · exact Or.inr (List.mem_cons_of_mem _ h2)
      · simp only [List.map_cons, List.pairwise_cons]
        refine ⟨?_, c⟩
        intro B hB
        obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hB
        have hstart : J.1 ≤ c'.1.1 := by
          rcases b c' hc' with h2 | h2
          · rw [h2]; exact Nat.le_refl _
          · rcases hJb _ h2 with h3 | h3
            · exact Nat.le_of_lt h3
            · exact Nat.le_of_eq h3.1
        omega
      · simp only [List.map_cons, List.flatten_cons, d]; simp

/-- Hypotheses on the sorted list of nice-group intervals. -/
structure Good (l : List Iv) : Prop where
  valid : ∀ J ∈ l, valid J
  sorted : l.Pairwise before
  laminar : l.Pairwise lam

/-- Every member of a cluster is contained in the cluster's root. -/
theorem scan_sub {l : List Iv} (hg : Good l) : ∀ c ∈ scan l, ∀ J ∈ c.2, sub J c.1 := by
  cases l with
  | nil => intro c hc; simp [scan] at hc
  | cons J rest =>
    have hpb := List.pairwise_cons.1 hg.sorted
    have hpl := List.pairwise_cons.1 hg.laminar
    exact (scanFrom_spec rest J [J] (fun K hK => hg.valid K (List.mem_cons_of_mem _ hK))
      hpb.2 hpl.2 (fun K hK => ⟨hpb.1 K hK, hpl.1 K hK⟩)
      (by intro K hK; simp at hK; subst hK; exact sub_refl _)).1

/-- Cluster roots are pairwise disjoint and increasing. -/
theorem scan_roots_ordered {l : List Iv} (hg : Good l) :
    ((scan l).map Prod.fst).Pairwise (fun A B => A.2 < B.1) := by
  cases l with
  | nil => simp [scan]
  | cons J rest =>
    have hpb := List.pairwise_cons.1 hg.sorted
    have hpl := List.pairwise_cons.1 hg.laminar
    exact (scanFrom_spec rest J [J] (fun K hK => hg.valid K (List.mem_cons_of_mem _ hK))
      hpb.2 hpl.2 (fun K hK => ⟨hpb.1 K hK, hpl.1 K hK⟩)
      (by intro K hK; simp at hK; subst hK; exact sub_refl _)).2.2.1

/-- The clusters partition the list, in order. -/
theorem scan_partition {l : List Iv} (hg : Good l) :
    ((scan l).map Prod.snd).flatten = l := by
  cases l with
  | nil => simp [scan]
  | cons J rest =>
    have hpb := List.pairwise_cons.1 hg.sorted
    have hpl := List.pairwise_cons.1 hg.laminar
    have := (scanFrom_spec rest J [J] (fun K hK => hg.valid K (List.mem_cons_of_mem _ hK))
      hpb.2 hpl.2 (fun K hK => ⟨hpb.1 K hK, hpl.1 K hK⟩)
      (by intro K hK; simp at hK; subst hK; exact sub_refl _)).2.2.2
    simpa [scan] using this

/-- Dyadic intervals are pairwise laminar (as integer intervals). -/
theorem dyIv_lam (k₁ r₁ k₂ r₂ : Nat) : lam (dyIv k₁ r₁) (dyIv k₂ r₂) := by
  have hp1 := Nat.two_pow_pos k₁
  have hp2 := Nat.two_pow_pos k₂
  have s1 := (mem_dyIv (k := k₁) (r := r₁) (x := start k₁ r₁)).1 (inDy_start _ _)
  have s2 := (mem_dyIv (k := k₂) (r := r₂) (x := start k₂ r₂)).1 (inDy_start _ _)
  rcases dy_laminar k₁ r₁ k₂ r₂ with h | h | h
  · -- dy₁ ⊆ dy₂ : test the two endpoints of dy₁
    left
    have a := (mem_dyIv.1 (h _ (mem_dyIv.2 ⟨Nat.le_refl _, s1.2⟩)))
    have b := (mem_dyIv.1 (h _ (mem_dyIv.2 ⟨s1.2, Nat.le_refl _⟩)))
    exact ⟨a.1, b.2⟩
  · right; left
    have a := (mem_dyIv.1 (h _ (mem_dyIv.2 ⟨Nat.le_refl _, s2.2⟩)))
    have b := (mem_dyIv.1 (h _ (mem_dyIv.2 ⟨s2.2, Nat.le_refl _⟩)))
    exact ⟨a.1, b.2⟩
  · -- disjoint
    right; right
    unfold dyIv at *; simp only at *
    by_cases c1 : start k₁ r₁ + 2 ^ k₁ - 1 < start k₂ r₂
    · exact Or.inl c1
    · by_cases c2 : start k₂ r₂ + 2 ^ k₂ - 1 < start k₁ r₁
      · exact Or.inr c2
      · exfalso
        -- the larger of the two starts lies in both intervals
        rcases Nat.le_total (start k₁ r₁) (start k₂ r₂) with hle | hle
        · apply h (start k₂ r₂)
          refine ⟨mem_dyIv.2 ?_, mem_dyIv.2 ?_⟩ <;> (unfold dyIv; simp only; omega)
        · apply h (start k₁ r₁)
          refine ⟨mem_dyIv.2 ?_, mem_dyIv.2 ?_⟩ <;> (unfold dyIv; simp only; omega)

/-! ## Part 4. The label theorem -/

/-- **Labels are order-exact.**  Clusters are indexed by `i < m`.  Cluster `i` has root
interval `[S i, E i]`, roots ordered (`i < j → E i < S j`), a representative `r i`, a width
exponent `k i` and a low end `lo i ≤ k i`.  Every labelled key `x` (predicate `K`) lies in
its root interval, and agrees with `r (c x)` on positions `≥ k (c x)` and `< lo (c x)`.
Then the key order is the lexicographic order of `(c x, fld (lo (c x)) (k (c x)) x)`. -/
theorem labels_correct (m : Nat) (S E r k lo c : Nat → Nat) (K : Nat → Prop)
    (hroot : ∀ i j, i < j → j < m → E i < S j)
    (hlok : ∀ i, lo i ≤ k i)
    (hc : ∀ x, K x → c x < m)
    (hmem : ∀ x, K x → S (c x) ≤ x ∧ x ≤ E (c x))
    (hhi : ∀ x, K x → x / 2 ^ k (c x) = r (c x) / 2 ^ k (c x))
    (hlo : ∀ x, K x → x % 2 ^ lo (c x) = r (c x) % 2 ^ lo (c x))
    (x y : Nat) (hx : K x) (hy : K y) :
    x < y ↔ (c x < c y ∨ (c x = c y ∧ fld (lo (c x)) (k (c x)) x < fld (lo (c y)) (k (c y)) y)) := by
  rcases Nat.lt_trichotomy (c x) (c y) with h | h | h
  · have := hroot _ _ h (hc y hy)
    have := hmem x hx; have := hmem y hy
    constructor
    · intro _; exact Or.inl h
    · intro _; omega
  · have e1 := hhi x hx; have e2 := hhi y hy
    have f1 := hlo x hx; have f2 := hlo y hy
    rw [h] at e1 f1 ⊢
    have hfo := field_order (hlok (c y)) (e1.trans e2.symm) (f1.trans f2.symm)
    constructor
    · intro hxy; exact Or.inr ⟨rfl, hfo.1 hxy⟩
    · intro hh
      rcases hh with hh | ⟨_, hh⟩
      · exact absurd hh (Nat.lt_irrefl _)
      · exact hfo.2 hh
  · have := hroot _ _ h (hc x hx)
    have := hmem x hx; have := hmem y hy
    constructor
    · intro _; omega
    · intro hh
      rcases hh with hh | ⟨hh, _⟩
      · omega
      · omega

/-- Labels determine keys. -/
theorem labels_injective (r k lo c : Nat → Nat) (K : Nat → Prop)
    (hlok : ∀ i, lo i ≤ k i)
    (hhi : ∀ x, K x → x / 2 ^ k (c x) = r (c x) / 2 ^ k (c x))
    (hlo : ∀ x, K x → x % 2 ^ lo (c x) = r (c x) % 2 ^ lo (c x))
    (x y : Nat) (hx : K x) (hy : K y) (hcc : c x = c y)
    (hf : fld (lo (c x)) (k (c x)) x = fld (lo (c y)) (k (c y)) y) : x = y := by
  have e1 := hhi x hx; have e2 := hhi y hy
  have f1 := hlo x hx; have f2 := hlo y hy
  rw [hcc] at e1 f1 hf
  exact field_inj (hlok (c y)) (e1.trans e2.symm) (f1.trans f2.symm) hf

/-! ## Part 5. Assembly

A *nice group* is recorded as `(k, r, G)`: its keys `G`, representative `r`, and width exponent
`k` with `orAll r G < 2^k` (the algorithm takes `k = msb(D_G) + 1`, or `k = 0` if `D_G = 0`;
`lt_two_pow_log2` shows `D_G < 2^(msb D_G + 1)`).  Its interval is `dyIv k r`.  The list of
nice groups is sorted by `before` on the intervals (Step 4).  The scan gives clusters; cluster
`i` has root `dyIv k' r'` (the first group of the cluster) and a low end `lo` with
`orAll r' C % 2^lo = 0` for its key list `C` (the algorithm takes `lo = lowZeros (orAll r' C)`,
and `mod_lowZeros` gives the property).

`mh_correct` states the conclusion for one pair of keys taken from two clusters of the scan,
using only the hypotheses above. -/

/-- Membership of every key of a nice group in its dyadic interval. -/
theorem group_in_interval {k r : Nat} {G : List Nat} (hD : orAll r G < 2 ^ k) :
    ∀ x ∈ G, (dyIv k r).1 ≤ x ∧ x ≤ (dyIv k r).2 := by
  intro x hx
  exact mem_dyIv.1 (div_eq_of_or_lt hD x hx)

/-- **MH-correct, assembled.**  Let `l` be the sorted list of intervals of the nice groups,
`roots = (scan l).map Prod.fst`, and let cluster `i` be described by its root's dyadic data
`(kr i, rr i)` (so `roots[i] = dyIv (kr i) (rr i)`) and a low end `lo i ≤ kr i` such that all
keys of the cluster agree with `rr i` below `lo i`.  Let `c x` be the cluster index of key `x`
and assume `x` lies in some group interval belonging to cluster `c x`.  Then the key order is
the lexicographic order of labels `(c x, field)`. -/
theorem mh_correct (l : List Iv) (hg : Good l)
    (kr rr lo c : Nat → Nat) (K : Nat → Prop)
    (hroots : ∀ i (hi : i < (scan l).length), ((scan l)[i]).1 = dyIv (kr i) (rr i))
    (hlok : ∀ i, lo i ≤ kr i)
    (hc : ∀ x, K x → c x < (scan l).length)
    (hgroup : ∀ x (hx : K x), ∃ J ∈ ((scan l)[c x]'(hc x hx)).2, J.1 ≤ x ∧ x ≤ J.2)
    (hlo : ∀ x, K x → x % 2 ^ lo (c x) = rr (c x) % 2 ^ lo (c x))
    (x y : Nat) (hx : K x) (hy : K y) :
    x < y ↔ (c x < c y ∨ (c x = c y ∧ fld (lo (c x)) (kr (c x)) x < fld (lo (c y)) (kr (c y)) y)) := by
  have hsub := scan_sub hg
  have hord := scan_roots_ordered hg
  rw [List.pairwise_iff_getElem] at hord
  -- every labelled key lies in its root interval
  have hmem : ∀ z, K z → (dyIv (kr (c z)) (rr (c z))).1 ≤ z ∧ z ≤ (dyIv (kr (c z)) (rr (c z))).2 := by
    intro z hz
    obtain ⟨J, hJ, h1, h2⟩ := hgroup z hz
    have hs := hsub _ (List.getElem_mem (hc z hz)) J hJ
    rw [hroots _ (hc z hz)] at hs
    exact ⟨Nat.le_trans hs.1 h1, Nat.le_trans h2 hs.2⟩
  apply labels_correct ((scan l).length) (fun i => (dyIv (kr i) (rr i)).1)
    (fun i => (dyIv (kr i) (rr i)).2) rr kr lo c K
  · intro i j hij hj
    have := hord i j (by simpa using Nat.lt_trans hij hj) (by simpa using hj) hij
    simp only [List.getElem_map] at this
    rw [hroots i (Nat.lt_trans hij hj), hroots j hj] at this
    exact this
  · exact hlok
  · exact hc
  · exact hmem
  · intro z hz; exact mem_dyIv.2 (hmem z hz)
  · exact hlo
  · exact hx
  · exact hy

end Cushion.MH

-- Sanity checks by evaluation.
#eval Cushion.MH.scan [(0, 7), (0, 3), (2, 2), (4, 5), (8, 15), (9, 9)]
#eval Cushion.MH.lowZeros 40   -- 3
#eval Cushion.MH.fld 2 5 0b1011101   -- bits 2..4 of 1011101 = 111 = 7

#print axioms Cushion.MH.mh_correct
#print axioms Cushion.MH.dyIv_lam
#print axioms Cushion.MH.lowZeros_lt
#print axioms Cushion.MH.labels_injective
