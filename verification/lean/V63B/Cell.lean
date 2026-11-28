/-
  v63 / predecessor, Section 1.3: mu-cell sets, the coverage step of Lemma D2,
  and the counting bound of Lemma D1(c).

  Words are modelled as natural numbers; bit `i` of `x` is `x.testBit i`.
  Windows of bit positions are closed intervals `[lo, hi]`; the band of a cell
  `U` is `[lo_U, lo_U + mu - 1]`, written half-open as `lo_U <= i < lo_U + mu`
  (so that `mu = 0` gives the empty band), and `top_U + 1 = lo_U + mu`.
-/
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace V63B.Cells

/-! ## Bit-level helpers -/

/-- `x` and `y` differ only at bit positions `i` with `lo <= i < t`. -/
def DiffIn (lo t x y : ℕ) : Prop :=
  ∀ i, x.testBit i ≠ y.testBit i → lo ≤ i ∧ i < t

/-- The support (set bits) of `z` lies in the closed window `[lo, hi]`. -/
def SupportedIn (z lo hi : ℕ) : Prop :=
  ∀ i, z.testBit i = true → lo ≤ i ∧ i ≤ hi

lemma diffIn_iff (lo t x y : ℕ) :
    DiffIn lo t x y ↔ x / 2 ^ t = y / 2 ^ t ∧ x % 2 ^ lo = y % 2 ^ lo := by
  constructor
  · intro h
    refine ⟨Nat.eq_of_testBit_eq fun i => ?_, Nat.eq_of_testBit_eq fun i => ?_⟩
    · rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
      by_contra hne
      have := (h _ hne).2
      omega
    · rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
      by_cases hi : i < lo
      · by_contra hne
        have : x.testBit i ≠ y.testBit i := by
          intro heq; apply hne; rw [heq]
        have := (h _ this).1
        omega
      · simp [hi]
  · rintro ⟨h1, h2⟩ i hne
    by_contra hni
    rcases Nat.lt_or_ge i lo with hlo | hlo
    · apply hne
      have := congrArg (fun z => z.testBit i) h2
      simp only [Nat.testBit_mod_two_pow, hlo, decide_true, Bool.true_and] at this
      exact this
    · have hti : t ≤ i := by omega
      apply hne
      have := congrArg (fun z => z.testBit (i - t)) h1
      simp only [Nat.testBit_div_two_pow, Nat.sub_add_cancel hti] at this
      exact this

lemma diffIn_iff_xor (lo hi x y : ℕ) :
    DiffIn lo (hi + 1) x y ↔ SupportedIn (x ^^^ y) lo hi := by
  constructor
  · intro h i hi'
    rw [Nat.testBit_xor] at hi'
    have : x.testBit i ≠ y.testBit i := by
      intro heq; rw [heq] at hi'; simp at hi'
    have := h i this
    omega
  · intro h i hne
    have : (x ^^^ y).testBit i = true := by
      rw [Nat.testBit_xor]
      cases hx : x.testBit i <;> cases hy : y.testBit i <;> simp_all
    have := h i this
    omega

lemma DiffIn.trans {lo t x y z : ℕ} (h1 : DiffIn lo t x y) (h2 : DiffIn lo t y z) :
    DiffIn lo t x z := by
  intro i hne
  by_cases hxy : x.testBit i = y.testBit i
  · exact h2 i (by rwa [hxy] at hne)
  · exact h1 i hxy

lemma DiffIn.mono {a b lo t x y : ℕ} (h : DiffIn a b x y) (hlo : lo ≤ a) (ht : b ≤ t) :
    DiffIn lo t x y := by
  intro i hne
  have := h i hne
  omega

/-- `z` has zeros on the half-open band `[lo, lo + s)` iff `(z / 2^lo) % 2^s = 0`. -/
lemma zeroOn_iff (z lo s : ℕ) :
    (∀ i, lo ≤ i → i < lo + s → z.testBit i = false) ↔ z / 2 ^ lo % 2 ^ s = 0 := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.zero_testBit]
    by_cases hj : j < s
    · simp [hj, h (j + lo) (by omega) (by omega)]
    · simp [hj]
  · intro h i h1 h2
    have := congrArg (fun z => z.testBit (i - lo)) h
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.zero_testBit,
      Nat.sub_add_cancel h1] at this
    have hs : i - lo < s := by omega
    simpa [hs] using this

/-- Decomposition of a word into high part, window part and low part. -/
lemma decomp (x lo s : ℕ) :
    x = x / 2 ^ (lo + s) * 2 ^ (lo + s) + (x / 2 ^ lo % 2 ^ s) * 2 ^ lo + x % 2 ^ lo := by
  have h1 := Nat.div_add_mod x (2 ^ lo)
  have h2 := Nat.div_add_mod (x / 2 ^ lo) (2 ^ s)
  have h3 : x / 2 ^ lo / 2 ^ s = x / 2 ^ (lo + s) := by
    rw [Nat.div_div_eq_div_mul, ← pow_add]
  rw [← h3, pow_add]
  conv_lhs => rw [← h1, ← h2]
  ring

/-! ## (a) mu-cell sets -/

/-- A cell is given by its base word and the low end `lo_U` of its band. -/
structure Cell where
  base : ℕ
  lo : ℕ

/-- `top_U = lo_U + mu - 1` (only meaningful for `mu >= 1`). -/
def Cell.top (mu : ℕ) (U : Cell) : ℕ := U.lo + mu - 1

/-- (P1) The keys of the cell: `{ base_U + v 2^(lo_U) : 0 <= v < 2^mu }`. -/
def Cell.carrier (mu : ℕ) (U : Cell) : Set ℕ :=
  {x | ∃ v < 2 ^ mu, x = U.base + v * 2 ^ U.lo}

/-- `base_U` has zeros on `band(U) = [lo_U, top_U]`. -/
def Cell.BaseZeroOnBand (mu : ℕ) (U : Cell) : Prop :=
  ∀ i, U.lo ≤ i → i < U.lo + mu → U.base.testBit i = false

/-- **Definition (mu-cell set).** `A` is partitioned into the cells of `cells`, which
satisfy (P1) (each cell is the full cube `base_U + v 2^(lo_U)`, `v < 2^mu`, with `base_U`
zero on the band) and (P2) (each cell is the trie node
`{x in A : x >> (top_U + 1) = base_U >> (top_U + 1)}`, where `top_U + 1 = lo_U + mu`). -/
structure IsMuCellSet (mu : ℕ) (A : Set ℕ) (cells : Set Cell) : Prop where
  cover : A = ⋃ U ∈ cells, U.carrier mu
  disjoint : cells.PairwiseDisjoint (Cell.carrier mu)
  P1 : ∀ U ∈ cells, U.BaseZeroOnBand mu
  P2 : ∀ U ∈ cells, U.carrier mu = {x | x ∈ A ∧ x >>> (U.lo + mu) = U.base >>> (U.lo + mu)}

/-- Under (P1), membership in a cell means: agree with `base_U` outside the band. -/
theorem Cell.mem_carrier_iff (mu : ℕ) (U : Cell) (hU : U.BaseZeroOnBand mu) (x : ℕ) :
    x ∈ U.carrier mu ↔ DiffIn U.lo (U.lo + mu) x U.base := by
  have hz : U.base / 2 ^ U.lo % 2 ^ mu = 0 := (zeroOn_iff U.base U.lo mu).1 hU
  have hpos : 0 < 2 ^ U.lo := pow_pos (by norm_num : (0:ℕ) < 2) _
  have hposm : 0 < 2 ^ mu := pow_pos (by norm_num : (0:ℕ) < 2) _
  rw [diffIn_iff]
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨?_, Nat.add_mul_mod_self_right _ _ _⟩
    have hq : U.base / 2 ^ U.lo = 2 ^ mu * (U.base / 2 ^ U.lo / 2 ^ mu) := by
      have := Nat.div_add_mod (U.base / 2 ^ U.lo) (2 ^ mu)
      rw [hz] at this; omega
    rw [pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
      Nat.add_mul_div_right _ _ hpos, hq, Nat.mul_add_div hposm, Nat.div_eq_of_lt hv,
      Nat.mul_div_cancel_left _ hposm]
    simp
  · rintro ⟨h1, h2⟩
    refine ⟨x / 2 ^ U.lo % 2 ^ mu, Nat.mod_lt _ hposm, ?_⟩
    have dx := decomp x U.lo mu
    have db := decomp U.base U.lo mu
    rw [hz, zero_mul, add_zero] at db
    rw [h1, h2] at dx
    omega

/-- (P2) makes every cell an interval of sorted `A`. -/
theorem IsMuCellSet.interval {mu : ℕ} {A : Set ℕ} {cells : Set Cell}
    (hA : IsMuCellSet mu A cells) {U : Cell} (hU : U ∈ cells) {x y z : ℕ}
    (hx : x ∈ U.carrier mu) (hz : z ∈ U.carrier mu) (hy : y ∈ A) (hxy : x ≤ y) (hyz : y ≤ z) :
    y ∈ U.carrier mu := by
  rw [hA.P2 U hU] at hx hz ⊢
  obtain ⟨-, hx⟩ := hx
  obtain ⟨-, hz⟩ := hz
  refine ⟨hy, ?_⟩
  rw [Nat.shiftRight_eq_div_pow] at hx hz ⊢
  rw [Nat.shiftRight_eq_div_pow] at hx hz
  have h1 := Nat.div_le_div_right (c := 2 ^ (U.lo + mu)) hxy
  have h2 := Nat.div_le_div_right (c := 2 ^ (U.lo + mu)) hyz
  omega

/-! ## (b) Cubes of trie nodes and the coverage step of Lemma D2 -/

/-- `y` with bits `lo..hi` cleared (`base_z` of an output node). -/
def baseZ (lo hi y : ℕ) : ℕ := y / 2 ^ (hi + 1) * 2 ^ (hi + 1) + y % 2 ^ lo

/-- `Cube(z) = { base_z + v 2^lo : 0 <= v < 2^span }`, window `[lo, hi]`,
`span = hi - lo + 1` (an empty window `lo = hi + 1` gives span 0). -/
def cube (lo hi y : ℕ) : Set ℕ :=
  {x | ∃ v < 2 ^ (hi + 1 - lo), x = baseZ lo hi y + v * 2 ^ lo}

/-- `base_z` agrees with `y` outside the window. -/
lemma baseZ_diffIn (lo hi y : ℕ) (h : lo ≤ hi + 1) : DiffIn lo (hi + 1) (baseZ lo hi y) y := by
  rw [diffIn_iff]
  have hpos : 0 < 2 ^ (hi + 1) := pow_pos (by norm_num : (0:ℕ) < 2) _
  have hlt : y % 2 ^ lo < 2 ^ (hi + 1) :=
    lt_of_lt_of_le (Nat.mod_lt _ (pow_pos (by norm_num : (0:ℕ) < 2) _))
      (Nat.pow_le_pow_right (by norm_num) h)
  refine ⟨?_, ?_⟩
  · unfold baseZ
    rw [mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt hlt, add_zero]
  · unfold baseZ
    have hd : 2 ^ lo ∣ 2 ^ (hi + 1) := Nat.pow_dvd_pow 2 h
    obtain ⟨k, hk⟩ := hd
    have e : y / 2 ^ (hi + 1) * 2 ^ (hi + 1) + y % 2 ^ lo
        = y % 2 ^ lo + 2 ^ lo * (y / 2 ^ (hi + 1) * k) := by rw [hk]; ring
    rw [e, Nat.add_mul_mod_self_left, Nat.mod_mod]

/-- `base_z` has zeros on the window, so it does not depend on which sample `y` is used
among words that agree outside the window. -/
lemma baseZ_zero (lo hi y : ℕ) (h : lo ≤ hi + 1) :
    ∀ i, lo ≤ i → i ≤ hi → (baseZ lo hi y).testBit i = false := by
  intro i h1 h2
  have hpos : 0 < 2 ^ lo := pow_pos (by norm_num : (0:ℕ) < 2) _
  have key : baseZ lo hi y / 2 ^ lo % 2 ^ (hi + 1 - lo) = 0 := by
    unfold baseZ
    have he : 2 ^ (hi + 1) = 2 ^ lo * 2 ^ (hi + 1 - lo) := by
      rw [← pow_add, Nat.add_sub_cancel' h]
    rw [he, mul_comm (y / _), mul_assoc, Nat.mul_add_div hpos,
      Nat.div_eq_of_lt (Nat.mod_lt _ hpos), add_zero]
    simp
  exact (zeroOn_iff _ lo (hi + 1 - lo)).2 key i h1 (by omega)

lemma baseZ_congr {lo hi y y' : ℕ} (h : DiffIn lo (hi + 1) y y') : baseZ lo hi y = baseZ lo hi y' := by
  rw [diffIn_iff] at h
  unfold baseZ; rw [h.1, h.2]

/-- **Cube characterization.** For a window `[lo, hi]` (with `lo <= hi + 1`), `Cube` is exactly
the set of words `x` with `x XOR y` supported in the window. -/
theorem mem_cube_iff (lo hi y x : ℕ) (h : lo ≤ hi + 1) :
    x ∈ cube lo hi y ↔ SupportedIn (x ^^^ y) lo hi := by
  rw [← diffIn_iff_xor]
  set s := hi + 1 - lo with hs
  have ht : hi + 1 = lo + s := by omega
  have hpos : 0 < 2 ^ lo := pow_pos (by norm_num : (0:ℕ) < 2) _
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine DiffIn.trans ?_ (baseZ_diffIn lo hi y h)
    rw [diffIn_iff]
    have hb := (diffIn_iff _ _ _ _).1 (baseZ_diffIn lo hi y h)
    refine ⟨?_, Nat.add_mul_mod_self_right _ _ _⟩
    -- the base is a multiple of 2^(hi+1) plus something below 2^lo
    have hbz : baseZ lo hi y % 2 ^ lo < 2 ^ lo := Nat.mod_lt _ hpos
    have hd := decomp (baseZ lo hi y) lo s
    have hz : baseZ lo hi y / 2 ^ lo % 2 ^ s = 0 :=
      (zeroOn_iff _ lo s).1 (fun i h1 h2 => baseZ_zero lo hi y h i h1 (by omega))
    rw [hz, zero_mul, add_zero, ← ht] at hd
    have hlt : v * 2 ^ lo + baseZ lo hi y % 2 ^ lo < 2 ^ (hi + 1) := by
      rw [ht, pow_add]
      have : (v + 1) * 2 ^ lo ≤ 2 ^ s * 2 ^ lo := Nat.mul_le_mul_right _ hv
      nlinarith
    have hpos' : 0 < 2 ^ (hi + 1) := pow_pos (by norm_num : (0:ℕ) < 2) _
    have : baseZ lo hi y + v * 2 ^ lo
        = 2 ^ (hi + 1) * (baseZ lo hi y / 2 ^ (hi + 1)) + (v * 2 ^ lo + baseZ lo hi y % 2 ^ lo) := by
      conv_lhs => rw [hd]
      ring
    rw [this, Nat.mul_add_div hpos', Nat.div_eq_of_lt hlt, add_zero]
  · intro hd
    have hd' := (diffIn_iff _ _ _ _).1 hd
    refine ⟨x / 2 ^ lo % 2 ^ s, Nat.mod_lt _ (pow_pos (by norm_num : (0:ℕ) < 2) _), ?_⟩
    have dx := decomp x lo s
    rw [← ht, hd'.1, hd'.2] at dx
    unfold baseZ
    omega

/-- **Coverage step, core form.** If `x XOR y_1` is supported in the window `[lo, hi]`,
then `x` is in the cube of the node (built from the sample `y_1`). -/
theorem mem_cube_of_supported {lo hi x y1 : ℕ} (h : lo ≤ hi + 1)
    (hx : SupportedIn (x ^^^ y1) lo hi) : x ∈ cube lo hi y1 :=
  (mem_cube_iff lo hi y1 x h).2 hx

/-- **Coverage step of Lemma D2.** Let `U` be a cell satisfying (P1), `x` and `y_U` keys of `U`,
`y_1` a sample of the node `z`, and `M = M_z` with `y_U XOR y_1` supported on `M` (an XOR of gaps
inside `I_z`). If the window `[lo, hi]` contains `band(U)` and contains the support of `M`
(as `[lsb M, msb M]` does), then `x XOR y_1` is supported in the window and `x ∈ Cube(z)`. -/
theorem coverage (mu : ℕ) (U : Cell) (hU : U.BaseZeroOnBand mu) {x yU y1 M lo hi : ℕ}
    (hlohi : lo ≤ hi + 1)
    (hx : x ∈ U.carrier mu) (hyU : yU ∈ U.carrier mu)
    (hband : ∀ i, U.lo ≤ i → i < U.lo + mu → lo ≤ i ∧ i ≤ hi)
    (hM : SupportedIn M lo hi)
    (hgap : ∀ i, (yU ^^^ y1).testBit i = true → M.testBit i = true) :
    SupportedIn (x ^^^ y1) lo hi ∧ x ∈ cube lo hi y1 := by
  have h1 : DiffIn U.lo (U.lo + mu) x U.base := (U.mem_carrier_iff mu hU x).1 hx
  have h2 : DiffIn U.lo (U.lo + mu) yU U.base := (U.mem_carrier_iff mu hU yU).1 hyU
  have hxyU : DiffIn lo (hi + 1) x yU := by
    intro i hne
    by_cases hb : x.testBit i = U.base.testBit i
    · have := h2 i (by rw [← hb]; exact fun h => hne h.symm)
      have := hband i this.1 this.2; omega
    · have := h1 i hb
      have := hband i this.1 this.2; omega
  have hyy : DiffIn lo (hi + 1) yU y1 := by
    rw [diffIn_iff_xor]
    intro i hi'
    exact hM i (hgap i hi')
  have hs : SupportedIn (x ^^^ y1) lo hi := (diffIn_iff_xor _ _ _ _).1 (hxyU.trans hyy)
  exact ⟨hs, mem_cube_of_supported hlohi hs⟩

/-! ### The window `[lsb M, msb M]` -/

/-- Most significant set bit (`0` for `M = 0`). -/
noncomputable def msb (M : ℕ) : ℕ := Nat.log 2 M

open Classical in
/-- Least significant set bit (`0` for `M = 0`). -/
noncomputable def lsb (M : ℕ) : ℕ :=
  if h : M = 0 then 0 else Nat.find (Nat.exists_testBit_of_ne_zero h)

lemma le_msb_of_testBit {M i : ℕ} (h : M.testBit i = true) : i ≤ msb M := by
  unfold msb
  by_contra hlt
  rw [not_le] at hlt
  have hM : M ≠ 0 := by rintro rfl; simp at h
  have h1 : M < 2 ^ (Nat.log 2 M + 1) := Nat.lt_pow_succ_log_self (by norm_num) M
  have h2 : M < 2 ^ i := lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) hlt)
  rw [Nat.testBit_lt_two_pow h2] at h
  exact absurd h (by simp)

lemma lsb_le_of_testBit {M i : ℕ} (h : M.testBit i = true) : lsb M ≤ i := by
  classical
  have hM : M ≠ 0 := by rintro rfl; simp at h
  unfold lsb
  rw [dif_neg hM]
  exact Nat.find_min' _ h

lemma supportedIn_lsb_msb (M : ℕ) : SupportedIn M (lsb M) (msb M) :=
  fun _ h => ⟨lsb_le_of_testBit h, le_msb_of_testBit h⟩

lemma lsb_le_msb_succ (M : ℕ) : lsb M ≤ msb M + 1 := by
  classical
  by_cases hM : M = 0
  · simp [lsb, hM]
  · obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero hM
    have := lsb_le_of_testBit hi
    have := le_msb_of_testBit hi
    omega

/-- **Coverage step of Lemma D2 in the notation of the notes.** `M_U` (= `M_{z_U}`) has bits
`lo_U` and `top_U = lo_U + mu - 1` set (both ends of the band), every bit of `M_U` is a bit of
`M_z`, and `y_U XOR y_1` is supported on `M_z`. Then `band(U) ⊆ [lsb M_z, msb M_z]`, and every
key `x` of the cell `U` lies in `Cube(z)` for the window `[lsb M_z, msb M_z]`. -/
theorem coverage_D2 (mu : ℕ) (hmu : 1 ≤ mu) (U : Cell) (hU : U.BaseZeroOnBand mu)
    {x yU y1 MU Mz : ℕ}
    (hx : x ∈ U.carrier mu) (hyU : yU ∈ U.carrier mu)
    (hlo : MU.testBit U.lo = true) (htop : MU.testBit (U.lo + mu - 1) = true)
    (hsub : ∀ i, MU.testBit i = true → Mz.testBit i = true)
    (hgap : ∀ i, (yU ^^^ y1).testBit i = true → Mz.testBit i = true) :
    x ∈ cube (lsb Mz) (msb Mz) y1 := by
  have hband : ∀ i, U.lo ≤ i → i < U.lo + mu → lsb Mz ≤ i ∧ i ≤ msb Mz := by
    intro i h1 h2
    have a := lsb_le_of_testBit (hsub _ hlo)
    have b := le_msb_of_testBit (hsub _ htop)
    omega
  exact (coverage mu U hU (lsb_le_msb_succ Mz) hx hyU hband (supportedIn_lsb_msb Mz) hgap).2

/-! ## (c) The counting bound of Lemma D1(c) -/

/-- **Lemma D1(c), abstract form.** The output nodes `z ∈ T` have pairwise disjoint sample
intervals `I z ⊆ S`. Each output node contributes `size z` keys, where either `z` is dense,
`size z ≤ c k_z / p` with `k_z = |I z|`, or `z` is a leaf, `size z ≤ k_z` (a single sample
contributing one key). Then the total is at most `(c/p + 1) |S|`. -/
theorem total_le {ι α : Type*} [DecidableEq α] (S : Finset α) (T : Finset ι)
    (I : ι → Finset α) (size : ι → ℕ) (c p : ℝ) (hc : 0 ≤ c) (hp : 0 ≤ p)
    (hsub : ∀ z ∈ T, I z ⊆ S) (hdisj : (T : Set ι).PairwiseDisjoint I)
    (hsize : ∀ z ∈ T, (size z : ℝ) ≤ c * (I z).card / p ∨ size z ≤ (I z).card) :
    (∑ z ∈ T, (size z : ℝ)) ≤ (c / p + 1) * S.card := by
  have hcp : 0 ≤ c / p := div_nonneg hc hp
  have hterm : ∀ z ∈ T, (size z : ℝ) ≤ (c / p + 1) * (I z).card := by
    intro z hz
    have hk : (0 : ℝ) ≤ (I z).card := Nat.cast_nonneg _
    rcases hsize z hz with h | h
    · calc (size z : ℝ) ≤ c * (I z).card / p := h
        _ = c / p * (I z).card := by ring
        _ ≤ (c / p + 1) * (I z).card := by nlinarith
    · have h' : (size z : ℝ) ≤ (I z).card := by exact_mod_cast h
      nlinarith
  have hcard : (∑ z ∈ T, ((I z).card : ℝ)) ≤ S.card := by
    have h1 : (T.biUnion I).card = ∑ z ∈ T, (I z).card := Finset.card_biUnion hdisj
    have h2 : (T.biUnion I).card ≤ S.card :=
      Finset.card_le_card (Finset.biUnion_subset.2 hsub)
    rw [h1] at h2
    exact_mod_cast h2
  calc (∑ z ∈ T, (size z : ℝ)) ≤ ∑ z ∈ T, (c / p + 1) * ((I z).card : ℝ) :=
        Finset.sum_le_sum hterm
    _ = (c / p + 1) * ∑ z ∈ T, ((I z).card : ℝ) := by rw [Finset.mul_sum]
    _ ≤ (c / p + 1) * S.card := mul_le_mul_of_nonneg_left hcard (by linarith)

/-- The generated list `C` (here: the union of the cubes `Cube z`, each of `size z` elements)
satisfies `|C| <= (c/p + 1) |S|`. -/
theorem card_C_le {ι α β : Type*} [DecidableEq α] [DecidableEq β] (S : Finset α) (T : Finset ι)
    (I : ι → Finset α) (Cz : ι → Finset β) (c p : ℝ) (hc : 0 ≤ c) (hp : 0 ≤ p)
    (hsub : ∀ z ∈ T, I z ⊆ S) (hdisj : (T : Set ι).PairwiseDisjoint I)
    (hsize : ∀ z ∈ T, ((Cz z).card : ℝ) ≤ c * (I z).card / p ∨ (Cz z).card ≤ (I z).card) :
    ((T.biUnion Cz).card : ℝ) ≤ (c / p + 1) * S.card := by
  have h1 : (T.biUnion Cz).card ≤ ∑ z ∈ T, (Cz z).card := Finset.card_biUnion_le
  have h1' : ((T.biUnion Cz).card : ℝ) ≤ ∑ z ∈ T, ((Cz z).card : ℝ) := by exact_mod_cast h1
  exact h1'.trans (total_le S T I (fun z => (Cz z).card) c p hc hp hsub hdisj hsize)

end V63B.Cells

#print axioms V63B.Cells.Cell.mem_carrier_iff
#print axioms V63B.Cells.IsMuCellSet.interval
#print axioms V63B.Cells.mem_cube_iff
#print axioms V63B.Cells.mem_cube_of_supported
#print axioms V63B.Cells.coverage
#print axioms V63B.Cells.coverage_D2
#print axioms V63B.Cells.total_le
#print axioms V63B.Cells.card_C_le
