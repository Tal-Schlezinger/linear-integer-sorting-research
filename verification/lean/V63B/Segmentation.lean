/-
  v63 / pointer_chase, Section 2.2-2.3 (Lemma Learn, the deterministic part):
  the greedy run segmentation of the sorted sample recovers exactly the units.

  Abstract setting.
  * Keys have type `α`; `D a b : Set ℕ` is the set of bit positions where `a` and `b`
    differ (for words modelled as naturals, `xorDiff a b = {p | (a ^^^ b).testBit p}`).
  * A set of positions *fits* in width `h` if it lies inside a window `[lo, lo + h)`.
    `fits_iff` shows this is the "[min lsb, max msb] has width <= h" test of the notes.
  * Greedy segmentation (`segment`), as in Section 2.2 step 2: a run starts at a key `a`
    (the head) and absorbs the next key `b` as long as the union of the XOR supports of
    ALL run members with the head (including `b`) still fits in width `h`; otherwise
    a new run starts at `b`.
  * The sample is a concatenation of blocks (the sample keys of the units, in order).
    Block `u` has head `u.head`, further keys `u.tail` and band `[u.lo, u.hi]`.
    `Block.Good`: band width <= h; every key differs from the head only inside the
    band (Fact R); the XORs with the head reach both ends of the band (full span).
    `Chain`: the head of each block differs from the first key of the next block
    outside every width-`h` window containing the band (separation).

  Main theorem `segment_eq_blocks`: the greedy runs are exactly the blocks.
  Sortedness of the sample is not used by the induction (only the block order is).

  Variant: the per-key test (absorb `b` iff the support of `head XOR b` alone fits in
  width `h`) is NOT correct under the same hypotheses (`segmentPK_counterexample`);
  it is correct under the stronger separation `¬ Fits h (D head next)`
  (`segmentPK_eq_blocks`).
-/
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Bitwise
import Mathlib.Order.Interval.Set.Basic

namespace V63B.Segmentation

open Set

/-! ## Windows -/

/-- A set of bit positions fits inside a window of width `h`. -/
def Fits (h : ℕ) (S : Set ℕ) : Prop := ∃ lo, S ⊆ Ico lo (lo + h)

/-- `Fits` is the diameter test: any two positions are less than `h` apart. -/
theorem fits_iff (h : ℕ) (S : Set ℕ) : Fits h S ↔ ∀ p ∈ S, ∀ q ∈ S, q < p + h := by
  constructor
  · rintro ⟨lo, hS⟩ p hp q hq
    have h1 := hS hp
    have h2 := hS hq
    simp only [mem_Ico] at h1 h2
    omega
  · intro H
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, empty_subset _⟩
    · exact ⟨sInf S, fun q hq => ⟨Nat.sInf_le hq, H _ (Nat.sInf_mem hne) q hq⟩⟩

variable {α : Type*}

/-! ## The greedy segmentation -/

/-- Union of the difference sets of the head `a` with the keys `xs`. -/
def runDiff (D : α → α → Set ℕ) (a : α) (xs : List α) : Set ℕ :=
  {p | ∃ x ∈ xs, p ∈ D a x}

open Classical in
/-- Greedy runs: current head `a`, current further members `acc`, remaining input. -/
noncomputable def grow (D : α → α → Set ℕ) (h : ℕ) : α → List α → List α → List (List α)
  | a, acc, [] => [a :: acc]
  | a, acc, b :: rest =>
      if Fits h (runDiff D a (acc ++ [b])) then grow D h a (acc ++ [b]) rest
      else (a :: acc) :: grow D h b [] rest

/-- Greedy segmentation of a (sorted) sample into runs. -/
noncomputable def segment (D : α → α → Set ℕ) (h : ℕ) : List α → List (List α)
  | [] => []
  | a :: rest => grow D h a [] rest

/-! ## Blocks and the hypotheses -/

/-- A block of consecutive sample keys (the sample keys of one unit) with its band. -/
structure Block (α : Type*) where
  head : α
  tail : List α
  lo : ℕ
  hi : ℕ

/-- All keys of a block, head first. -/
def Block.keys (u : Block α) : List α := u.head :: u.tail

/-- The band `[lo, hi]` of a block. -/
def Block.band (u : Block α) : Set ℕ := Icc u.lo u.hi

/-- Within-block hypotheses: band width at most `h`, agreement with the head outside the
band (Fact R), and full span (the XORs with the head reach both ends of the band). -/
structure Block.Good (D : α → α → Set ℕ) (h : ℕ) (u : Block α) : Prop where
  width : u.hi < u.lo + h
  agree : ∀ x ∈ u.tail, D u.head x ⊆ u.band
  span_lo : ∃ x ∈ u.tail, u.lo ∈ D u.head x
  span_hi : ∃ x ∈ u.tail, u.hi ∈ D u.head x

/-- Separation: `b` differs from the head of `u` outside every width-`h` window that
contains the band of `u`. -/
def Separated (D : α → α → Set ℕ) (h : ℕ) (u : Block α) (b : α) : Prop :=
  ∀ l, u.band ⊆ Ico l (l + h) → ¬ D u.head b ⊆ Ico l (l + h)

/-- Separation between each block and the first key of the next block. -/
def Chain (D : α → α → Set ℕ) (h : ℕ) : List (Block α) → Prop
  | u :: v :: us => Separated D h u v.head ∧ Chain D h (v :: us)
  | _ => True

/-- The global form of the separation hypothesis: keys of different blocks differ
outside every width-`h` window containing the band of either block. -/
def PairSep (D : α → α → Set ℕ) (h : ℕ) (u v : Block α) : Prop :=
  ∀ x ∈ u.keys, ∀ y ∈ v.keys, ∀ l,
    (u.band ⊆ Ico l (l + h) ∨ v.band ⊆ Ico l (l + h)) → ¬ D x y ⊆ Ico l (l + h)

theorem chain_tail {D : α → α → Set ℕ} {h : ℕ} {u : Block α} {us : List (Block α)}
    (hc : Chain D h (u :: us)) : Chain D h us := by
  cases us with
  | nil => trivial
  | cons v vs => exact hc.2

/-- The global pairwise separation implies the chain condition. -/
theorem chain_of_pairwise (D : α → α → Set ℕ) (h : ℕ) :
    ∀ us : List (Block α), us.Pairwise (PairSep D h) → Chain D h us
  | [], _ => trivial
  | [_], _ => trivial
  | u :: v :: us, hp => by
    refine ⟨?_, chain_of_pairwise D h (v :: us) (List.Pairwise.of_cons hp)⟩
    intro l hl
    have huv : PairSep D h u v := List.rel_of_pairwise_cons hp (List.mem_cons_self ..)
    exact huv u.head (List.mem_cons_self ..) v.head (List.mem_cons_self ..) l (Or.inl hl)

/-! ## The induction -/

/-- One block: a run whose head is the head of a good block absorbs exactly the block
and then stops, provided the next key is separated. -/
theorem grow_block (D : α → α → Set ℕ) (h : ℕ) (u : Block α) (hu : u.Good D h)
    (rest : List α) (hsep : ∀ b r, rest = b :: r → Separated D h u b) :
    ∀ (mid acc : List α), acc ++ mid = u.tail →
      grow D h u.head acc (mid ++ rest) = u.keys :: segment D h rest := by
  intro mid
  induction mid with
  | nil =>
    intro acc hacc
    simp only [List.append_nil] at hacc
    subst hacc
    cases rest with
    | nil => simp [grow, segment, Block.keys]
    | cons b r =>
      have hnot : ¬ Fits h (runDiff D u.head (u.tail ++ [b])) := by
        rintro ⟨l, hl⟩
        obtain ⟨x, hx, hxlo⟩ := hu.span_lo
        obtain ⟨y, hy, hyhi⟩ := hu.span_hi
        have h1 := hl ⟨x, by simp [hx], hxlo⟩
        have h2 := hl ⟨y, by simp [hy], hyhi⟩
        apply hsep b r rfl l
        · intro p hp
          simp only [Block.band, mem_Icc] at hp
          simp only [mem_Ico] at h1 h2 ⊢
          omega
        · intro p hp
          exact hl ⟨b, by simp, hp⟩
      simp only [List.nil_append, grow, hnot, ite_false, segment, Block.keys]
  | cons m mid ih =>
    intro acc hacc
    have hfit : Fits h (runDiff D u.head (acc ++ [m])) := by
      refine ⟨u.lo, ?_⟩
      rintro p ⟨x, hx, hp⟩
      have hx' : x ∈ u.tail := by
        rw [← hacc]
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | hx
        · exact List.mem_append_left _ hx
        · subst hx; simp
      have hb := hu.agree x hx' hp
      simp only [Block.band, mem_Icc] at hb
      have hw := hu.width
      simp only [mem_Ico]
      omega
    simp only [List.cons_append, grow, hfit, ite_true]
    exact ih (acc ++ [m]) (by simpa using hacc)

/-- **Lemma Learn, deterministic part.** If the sample is the concatenation of good blocks
and consecutive blocks are separated, the greedy runs are exactly the blocks. -/
theorem segment_eq_blocks (D : α → α → Set ℕ) (h : ℕ) :
    ∀ us : List (Block α), (∀ u ∈ us, u.Good D h) → Chain D h us →
      segment D h (us.flatMap Block.keys) = us.map Block.keys
  | [], _, _ => by simp [segment]
  | u :: us, hg, hc => by
    have ih := segment_eq_blocks D h us (fun v hv => hg v (by simp [hv])) (chain_tail hc)
    have hsep : ∀ b r, us.flatMap Block.keys = b :: r → Separated D h u b := by
      intro b r hbr
      cases us with
      | nil => simp at hbr
      | cons v vs =>
        simp only [List.flatMap_cons, Block.keys, List.cons_append, List.cons.injEq] at hbr
        rw [← hbr.1]
        exact hc.1
    have key := grow_block D h u (hg u (by simp)) (us.flatMap Block.keys) hsep u.tail []
      (by simp)
    rw [List.flatMap_cons, List.map_cons, ← ih, ← key]
    simp [Block.keys, segment]

/-- The same with the global pairwise separation hypothesis. -/
theorem segment_eq_blocks_of_pairwise (D : α → α → Set ℕ) (h : ℕ) (us : List (Block α))
    (hg : ∀ u ∈ us, u.Good D h) (hp : us.Pairwise (PairSep D h)) :
    segment D h (us.flatMap Block.keys) = us.map Block.keys :=
  segment_eq_blocks D h us hg (chain_of_pairwise D h us hp)

/-! ## Words as naturals -/

/-- Positions where two words differ: the support of their XOR. -/
def xorDiff (a b : ℕ) : Set ℕ := {p | (a ^^^ b).testBit p = true}

/-- Lemma Learn (deterministic part) for words: greedy runs = units. -/
theorem segment_xor_eq_blocks (h : ℕ) (us : List (Block ℕ))
    (hg : ∀ u ∈ us, u.Good xorDiff h) (hp : us.Pairwise (PairSep xorDiff h)) :
    segment xorDiff h (us.flatMap Block.keys) = us.map Block.keys :=
  segment_eq_blocks_of_pairwise xorDiff h us hg hp

/-! ## The per-key variant -/

open Classical in
/-- Per-key greedy: absorb `b` iff the support of `head XOR b` alone fits in width `h`. -/
noncomputable def growPK (D : α → α → Set ℕ) (h : ℕ) : α → List α → List α → List (List α)
  | a, acc, [] => [a :: acc]
  | a, acc, b :: rest =>
      if Fits h (D a b) then growPK D h a (acc ++ [b]) rest
      else (a :: acc) :: growPK D h b [] rest

noncomputable def segmentPK (D : α → α → Set ℕ) (h : ℕ) : List α → List (List α)
  | [] => []
  | a :: rest => growPK D h a [] rest

lemma lt_of_testBit {n k p : ℕ} (hn : n < 2 ^ k) (hb : n.testBit p = true) : p < k := by
  by_contra hc
  rw [not_lt] at hc
  have := Nat.testBit_eq_false_of_lt
    (lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) hc))
  simp_all

lemma xorDiff_0_1 : xorDiff 0 1 = {0} := by
  ext p
  simp only [xorDiff, mem_ofPred_eq, mem_singleton_iff]
  constructor
  · intro hb
    have := lt_of_testBit (k := 1) (by decide) hb
    omega
  · rintro rfl; decide

lemma xorDiff_2_3 : xorDiff 2 3 = {0} := by
  ext p
  simp only [xorDiff, mem_ofPred_eq, mem_singleton_iff]
  constructor
  · intro hb
    have := lt_of_testBit (k := 1) (by decide) hb
    omega
  · rintro rfl; decide

lemma xorDiff_0_2 : xorDiff 0 2 = {1} := by
  ext p
  simp only [xorDiff, mem_ofPred_eq, mem_singleton_iff]
  constructor
  · intro hb
    have := lt_of_testBit (k := 2) (by decide) hb
    interval_cases p
    · revert hb; decide
    · rfl
  · rintro rfl; decide

lemma xorDiff_0_3 : 0 ∈ xorDiff 0 3 ∧ 1 ∈ xorDiff 0 3 := by
  simp only [xorDiff, mem_ofPred_eq]; decide

/-- The two-block instance used against the per-key variant (`h = 1`):
blocks `{0, 1}` and `{2, 3}`, both with band `[0, 0]`. -/
def cexBlocks : List (Block ℕ) := [⟨0, [1], 0, 0⟩, ⟨2, [3], 0, 0⟩]

/-- **The per-key variant is false under the stated hypotheses.** The instance satisfies
all hypotheses of `segment_xor_eq_blocks` (so the cumulative greedy recovers the blocks),
but the per-key greedy returns the runs `[0, 1, 2], [3]`. -/
theorem segmentPK_counterexample :
    (∀ u ∈ cexBlocks, u.Good xorDiff 1) ∧ cexBlocks.Pairwise (PairSep xorDiff 1) ∧
      segment xorDiff 1 (cexBlocks.flatMap Block.keys) = cexBlocks.map Block.keys ∧
      segmentPK xorDiff 1 (cexBlocks.flatMap Block.keys) = [[0, 1, 2], [3]] ∧
      segmentPK xorDiff 1 (cexBlocks.flatMap Block.keys) ≠ cexBlocks.map Block.keys := by
  have hgood : ∀ u ∈ cexBlocks, u.Good xorDiff 1 := by
    intro u hu
    simp only [cexBlocks, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · refine ⟨by decide, ?_, ⟨1, by simp, by simp [xorDiff_0_1]⟩,
        ⟨1, by simp, by simp [xorDiff_0_1]⟩⟩
      intro x hx
      simp only [List.mem_singleton] at hx
      subst hx
      simp [xorDiff_0_1, Block.band]
    · refine ⟨by decide, ?_, ⟨3, by simp, by simp [xorDiff_2_3]⟩,
        ⟨3, by simp, by simp [xorDiff_2_3]⟩⟩
      intro x hx
      simp only [List.mem_singleton] at hx
      subst hx
      simp [xorDiff_2_3, Block.band]
  have hpair : cexBlocks.Pairwise (PairSep xorDiff 1) := by
    simp only [cexBlocks, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff,
      implies_true]
    intro x hx y hy l hl
    have hl0 : l = 0 := by
      rcases hl with hl | hl <;>
      · have := hl (show (0 : ℕ) ∈ Icc 0 0 by simp)
        simp only [mem_Ico] at this
        omega
    subst hl0
    intro hsub
    have h1 : 1 ∈ xorDiff x y := by
      simp only [Block.keys, List.mem_cons, List.not_mem_nil, or_false] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        simp only [xorDiff, mem_ofPred_eq] <;> decide
    have := hsub h1
    simp at this
  refine ⟨hgood, hpair, segment_eq_blocks_of_pairwise xorDiff 1 _ hgood hpair, ?_, ?_⟩
  · have f01 : Fits 1 (xorDiff 0 1) := ⟨0, by simp [xorDiff_0_1]⟩
    have f02 : Fits 1 (xorDiff 0 2) := ⟨1, by simp [xorDiff_0_2]⟩
    have f03 : ¬ Fits 1 (xorDiff 0 3) := by
      rintro ⟨l, hl⟩
      have a := hl xorDiff_0_3.1
      have b := hl xorDiff_0_3.2
      simp only [mem_Ico] at a b
      omega
    simp [cexBlocks, Block.keys, segmentPK, growPK, f01, f02, f03]
  · intro heq
    have : segmentPK xorDiff 1 (cexBlocks.flatMap Block.keys) = [[0, 1, 2], [3]] := by
      have f01 : Fits 1 (xorDiff 0 1) := ⟨0, by simp [xorDiff_0_1]⟩
      have f02 : Fits 1 (xorDiff 0 2) := ⟨1, by simp [xorDiff_0_2]⟩
      have f03 : ¬ Fits 1 (xorDiff 0 3) := by
        rintro ⟨l, hl⟩
        have a := hl xorDiff_0_3.1
        have b := hl xorDiff_0_3.2
        simp only [mem_Ico] at a b
        omega
      simp [cexBlocks, Block.keys, segmentPK, growPK, f01, f02, f03]
    rw [this] at heq
    simp [cexBlocks, Block.keys] at heq

/-- Strong separation for the per-key variant: the head of each block and the first key
of the next block differ in no window of width `h` at all. -/
def ChainPK (D : α → α → Set ℕ) (h : ℕ) : List (Block α) → Prop
  | u :: v :: us => ¬ Fits h (D u.head v.head) ∧ ChainPK D h (v :: us)
  | _ => True

theorem growPK_block (D : α → α → Set ℕ) (h : ℕ) (u : Block α)
    (hw : u.hi < u.lo + h) (hag : ∀ x ∈ u.tail, D u.head x ⊆ u.band)
    (rest : List α) (hsep : ∀ b r, rest = b :: r → ¬ Fits h (D u.head b)) :
    ∀ (mid acc : List α), acc ++ mid = u.tail →
      growPK D h u.head acc (mid ++ rest) = u.keys :: segmentPK D h rest := by
  intro mid
  induction mid with
  | nil =>
    intro acc hacc
    simp only [List.append_nil] at hacc
    subst hacc
    cases rest with
    | nil => simp [growPK, segmentPK, Block.keys]
    | cons b r =>
      simp only [List.nil_append, growPK, hsep b r rfl, ite_false, segmentPK, Block.keys]
  | cons m mid ih =>
    intro acc hacc
    have hm : m ∈ u.tail := by rw [← hacc]; simp
    have hfit : Fits h (D u.head m) := by
      refine ⟨u.lo, fun p hp => ?_⟩
      have hb := hag m hm hp
      simp only [Block.band, mem_Icc] at hb
      simp only [mem_Ico]
      omega
    simp only [List.cons_append, growPK, hfit, ite_true]
    exact ih (acc ++ [m]) (by simpa using hacc)

/-- The per-key greedy recovers the blocks under the strong separation (full span is
not needed there). -/
theorem segmentPK_eq_blocks (D : α → α → Set ℕ) (h : ℕ) :
    ∀ us : List (Block α), (∀ u ∈ us, u.hi < u.lo + h ∧ ∀ x ∈ u.tail, D u.head x ⊆ u.band) →
      ChainPK D h us → segmentPK D h (us.flatMap Block.keys) = us.map Block.keys
  | [], _, _ => by simp [segmentPK]
  | u :: us, hg, hc => by
    have hc' : ChainPK D h us := by
      cases us with
      | nil => trivial
      | cons v vs => exact hc.2
    have ih := segmentPK_eq_blocks D h us (fun v hv => hg v (by simp [hv])) hc'
    have hsep : ∀ b r, us.flatMap Block.keys = b :: r → ¬ Fits h (D u.head b) := by
      intro b r hbr
      cases us with
      | nil => simp at hbr
      | cons v vs =>
        simp only [List.flatMap_cons, Block.keys, List.cons_append, List.cons.injEq] at hbr
        rw [← hbr.1]
        exact hc.1
    have hu := hg u (by simp)
    have key := growPK_block D h u hu.1 hu.2 (us.flatMap Block.keys) hsep u.tail [] (by simp)
    rw [List.flatMap_cons, List.map_cons, ← ih, ← key]
    simp [Block.keys, segmentPK]

end V63B.Segmentation

#print axioms V63B.Segmentation.fits_iff
#print axioms V63B.Segmentation.segment_eq_blocks
#print axioms V63B.Segmentation.segment_eq_blocks_of_pairwise
#print axioms V63B.Segmentation.segment_xor_eq_blocks
#print axioms V63B.Segmentation.segmentPK_counterexample
#print axioms V63B.Segmentation.segmentPK_eq_blocks
