import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Order.Partition.Finpartition
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The deterministic lemmas behind Theorem HS-T (v64, `bb1_rsuht` §2, §3.2; `gap_bb_verify` §2.1)

Everything is over naturals, finsets of naturals and lists of naturals.

* `fd x y = Nat.log2 (x ^^^ y)` is the first difference `msb (x XOR y)`.
* `hi G`, `lo G` are the maximum and the minimum of `fd x y` over ordered pairs `x ≠ y` of `G`
  (both `0` when `G` has fewer than two elements), `br G = hi G - lo G + 1`.
  The characterisations are `fd_le_hi`, `lo_le_fd`, `exists_fd_eq_hi`, `exists_fd_eq_lo`.

Main results.

* (a) `BR_mono`: `H ⊆ G → br H ≤ br G`.
* (b) `ST_count`, `ST_count_partition`: straddlers of consecutive blocks of length `M` have total
  length at most `(⌈n / M⌉ - 1) * q`.
* (c) `card_straddlers_le` (monotone cell labelling), `CALLS` (cells are a partition of the key
  set into intervals of the sorted order), `CALLS_try` (at most `C - 1` groups fail TRY),
  `CALLS_failed_keys`.
* (d) `tryPass_iff`, `try_list_iff`, `br_le_iff_window`, `try_p_eq_hi`: TRY passes iff
  `br G ≤ b` iff all first differences lie in the window.
* (e) `FD`, `FD_nested`: first differences inside the range of a unit bound `br` of every
  subset by the width of the range.
-/

namespace V64B.HSTCore

/-! ## First differences, `hi`, `lo`, `br` -/

/-- The first difference of `x` and `y`: the index of the top bit of `x XOR y`. -/
def fd (x y : ℕ) : ℕ := (x ^^^ y).log2

/-- The set of first differences of ordered pairs of distinct elements of `G`. -/
def fdSet (G : Finset ℕ) : Finset ℕ := G.offDiag.image (fun p => fd p.1 p.2)

/-- `hi G`: the largest first difference of a pair of distinct elements (`0` if none). -/
def hi (G : Finset ℕ) : ℕ := if h : (fdSet G).Nonempty then (fdSet G).max' h else 0

/-- `lo G`: the smallest first difference of a pair of distinct elements (`0` if none). -/
def lo (G : Finset ℕ) : ℕ := if h : (fdSet G).Nonempty then (fdSet G).min' h else 0

/-- The bit range `br G = hi G - lo G + 1`. -/
def br (G : Finset ℕ) : ℕ := hi G - lo G + 1

theorem mem_fdSet {G : Finset ℕ} {m : ℕ} :
    m ∈ fdSet G ↔ ∃ x ∈ G, ∃ y ∈ G, x ≠ y ∧ fd x y = m := by
  simp only [fdSet, Finset.mem_image, Finset.mem_offDiag, Prod.exists]
  constructor
  · rintro ⟨x, y, ⟨hx, hy, hxy⟩, rfl⟩
    exact ⟨x, hx, y, hy, hxy, rfl⟩
  · rintro ⟨x, hx, y, hy, hxy, rfl⟩
    exact ⟨x, y, ⟨hx, hy, hxy⟩, rfl⟩

theorem fdSet_nonempty {G : Finset ℕ} (h : 2 ≤ G.card) : (fdSet G).Nonempty := by
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h
  exact ⟨fd x y, mem_fdSet.mpr ⟨x, hx, y, hy, hxy, rfl⟩⟩

theorem fd_le_hi {G : Finset ℕ} {x y : ℕ} (hx : x ∈ G) (hy : y ∈ G) (hxy : x ≠ y) :
    fd x y ≤ hi G := by
  have hm : fd x y ∈ fdSet G := mem_fdSet.mpr ⟨x, hx, y, hy, hxy, rfl⟩
  have hne : (fdSet G).Nonempty := ⟨_, hm⟩
  simp only [hi, hne, ↓reduceDIte]
  exact Finset.le_max' _ _ hm

theorem lo_le_fd {G : Finset ℕ} {x y : ℕ} (hx : x ∈ G) (hy : y ∈ G) (hxy : x ≠ y) :
    lo G ≤ fd x y := by
  have hm : fd x y ∈ fdSet G := mem_fdSet.mpr ⟨x, hx, y, hy, hxy, rfl⟩
  have hne : (fdSet G).Nonempty := ⟨_, hm⟩
  simp only [lo, hne, ↓reduceDIte]
  exact Finset.min'_le _ _ hm

theorem exists_fd_eq_hi {G : Finset ℕ} (h : 2 ≤ G.card) :
    ∃ x ∈ G, ∃ y ∈ G, x ≠ y ∧ fd x y = hi G := by
  have hne := fdSet_nonempty h
  have : hi G ∈ fdSet G := by
    simp only [hi, hne, ↓reduceDIte]
    exact Finset.max'_mem _ _
  exact mem_fdSet.mp this

theorem exists_fd_eq_lo {G : Finset ℕ} (h : 2 ≤ G.card) :
    ∃ x ∈ G, ∃ y ∈ G, x ≠ y ∧ fd x y = lo G := by
  have hne := fdSet_nonempty h
  have : lo G ∈ fdSet G := by
    simp only [lo, hne, ↓reduceDIte]
    exact Finset.min'_mem _ _
  exact mem_fdSet.mp this

theorem lo_le_hi (G : Finset ℕ) : lo G ≤ hi G := by
  by_cases hne : (fdSet G).Nonempty
  · simp only [hi, lo, hne, ↓reduceDIte]
    exact Finset.min'_le _ _ (Finset.max'_mem _ _)
  · simp only [hi, lo, hne, ↓reduceDIte]
    exact le_rfl

theorem one_le_br (G : Finset ℕ) : 1 ≤ br G := by
  unfold br; omega

/-- With fewer than two elements there is no pair, and `br G = 1` by convention. -/
theorem br_eq_one_of_card_lt_two {G : Finset ℕ} (h : G.card < 2) : br G = 1 := by
  have hne : ¬ (fdSet G).Nonempty := by
    rintro ⟨m, hm⟩
    obtain ⟨x, hx, y, hy, hxy, -⟩ := mem_fdSet.mp hm
    have : 1 < G.card := Finset.one_lt_card.mpr ⟨x, hx, y, hy, hxy⟩
    omega
  simp [br, hi, lo, hne]

/-! ## (a) Lemma BR-mono -/

/-- **Lemma BR-mono**, as stated: a subset `H` of `G` with at least two elements has
`br H ≤ br G`. -/
theorem BR_mono_of_two_le {H G : Finset ℕ} (hHG : H ⊆ G) (hH : 2 ≤ H.card) : br H ≤ br G := by
  obtain ⟨x, hx, y, hy, hxy, hxhi⟩ := exists_fd_eq_hi hH
  obtain ⟨x', hx', y', hy', hxy', hxlo⟩ := exists_fd_eq_lo hH
  have h1 : hi H ≤ hi G := hxhi ▸ fd_le_hi (hHG hx) (hHG hy) hxy
  have h2 : lo G ≤ lo H := hxlo ▸ lo_le_fd (hHG hx') (hHG hy') hxy'
  have h3 := lo_le_hi H
  unfold br
  omega

/-- **Lemma BR-mono** without the size hypothesis (with the convention `br = 1` for sets with
fewer than two elements the hypothesis `|H| ≥ 2` is not needed). -/
theorem BR_mono {H G : Finset ℕ} (hHG : H ⊆ G) : br H ≤ br G := by
  by_cases hH : 2 ≤ H.card
  · exact BR_mono_of_two_le hHG hH
  · rw [br_eq_one_of_card_lt_two (by omega)]
    exact one_le_br G

/-- `br G ≤ b` says exactly that every first difference is at least `hi G + 1 - b`
(truncated subtraction, i.e. `max 0 (hi G - b + 1)`). -/
theorem br_le_iff {G : Finset ℕ} (hG : 2 ≤ G.card) (b : ℕ) :
    br G ≤ b ↔ ∀ x ∈ G, ∀ y ∈ G, x ≠ y → hi G + 1 - b ≤ fd x y := by
  have h3 := lo_le_hi G
  constructor
  · intro h x hx y hy hxy
    have := lo_le_fd hx hy hxy
    unfold br at h
    omega
  · intro h
    obtain ⟨x, hx, y, hy, hxy, hlo⟩ := exists_fd_eq_lo hG
    have := h x hx y hy hxy
    unfold br
    omega

/-- `br G ≤ b` iff all first differences lie in the window `[q, q + b)`, `q = hi G + 1 - b`. -/
theorem br_le_iff_window {G : Finset ℕ} (hG : 2 ≤ G.card) (b : ℕ) :
    br G ≤ b ↔ ∀ x ∈ G, ∀ y ∈ G, x ≠ y →
      hi G + 1 - b ≤ fd x y ∧ fd x y < hi G + 1 - b + b := by
  rw [br_le_iff hG]
  constructor
  · intro h x hx y hy hxy
    have := fd_le_hi hx hy hxy
    exact ⟨h x hx y hy hxy, by omega⟩
  · intro h x hx y hy hxy
    exact (h x hx y hy hxy).1

/-! ## Lemma TW (copied from `V64/L4_bb1rsuht_TW.lean`) and its converse -/

/-- The top window: bits `q .. q+b-1` of `x`. -/
def tau (q b x : ℕ) : ℕ := x / 2 ^ q % 2 ^ b

theorem testBit_tau (q b x i : ℕ) :
    (tau q b x).testBit i = (decide (i < b) && x.testBit (i + q)) := by
  simp [tau, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]

/-- Bits above the first difference agree. -/
theorem testBit_eq_of_fd_lt {x y j : ℕ} (hj : fd x y < j) : x.testBit j = y.testBit j := by
  have hlt : x ^^^ y < 2 ^ j :=
    lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) hj)
  have := Nat.testBit_lt_two_pow hlt
  rw [Nat.testBit_xor] at this
  cases hx : x.testBit j <;> cases hy : y.testBit j <;> simp_all

/-- Pairwise core of Lemma TW: if `x ≠ y` and the first difference lies in the window
`[q, q + b)`, then `x < y ↔ τ x < τ y`. -/
theorem tau_lt_iff {x y q b : ℕ} (hxy : x ≠ y) (hq : q ≤ fd x y)
    (hb : fd x y < q + b) : x < y ↔ tau q b x < tau q b y := by
  unfold fd at hq hb
  set m := (x ^^^ y).log2 with hmdef
  have hz : x ^^^ y ≠ 0 := by
    intro h
    apply hxy
    apply Nat.eq_of_testBit_eq
    intro i
    have := congrArg (fun n => n.testBit i) h
    simp only [Nat.testBit_xor, Nat.zero_testBit] at this
    cases hx : x.testBit i <;> cases hy : y.testBit i <;> simp_all
  have htop : (x.testBit m ^^ y.testBit m) = true := by
    have := Nat.testBit_log2 hz
    rw [Nat.testBit_xor] at this
    exact this
  have habove : ∀ j, m < j → x.testBit j = y.testBit j := fun j hj =>
    testBit_eq_of_fd_lt (x := x) (y := y) hj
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
  · have h1 : x < y := Nat.lt_of_testBit m hx hy habove
    have h2 : tau q b x < tau q b y :=
      Nat.lt_of_testBit (m - q) (tx.trans hx) (ty.trans hy) tabove
    exact ⟨fun _ => h2, fun _ => h1⟩
  · have h1 : y < x := Nat.lt_of_testBit m hy hx (fun j hj => (habove j hj).symm)
    have h2 : tau q b y < tau q b x :=
      Nat.lt_of_testBit (m - q) (ty.trans hy) (tx.trans hx) (fun j hj => (tabove j hj).symm)
    exact ⟨fun h => absurd h1 (Nat.lt_asymm h), fun h => absurd h2 (Nat.lt_asymm h)⟩

/-- Converse core: a first difference below the window gives equal `τ`. -/
theorem tau_eq_of_fd_lt {x y q : ℕ} (b : ℕ) (h : fd x y < q) : tau q b x = tau q b y := by
  have hdiv : x / 2 ^ q = y / 2 ^ q := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
    exact testBit_eq_of_fd_lt (by omega)
  unfold tau
  rw [hdiv]

/-! ## (d) The TRY criterion -/

/-- The strict-increase test of TRY on a group `G` with window width `b`: with `p = hi G`,
`q = max 0 (p - b + 1)` and `τ = tau q b`, the keys of `G` in increasing order have strictly
increasing `τ`. -/
def TryPass (b : ℕ) (G : Finset ℕ) : Prop :=
  ∀ x ∈ G, ∀ y ∈ G, x < y → tau (hi G + 1 - b) b x < tau (hi G + 1 - b) b y

/-- Lemma TW on a group: if `br G ≤ b` then `τ` decides every comparison inside `G`. -/
theorem tau_lt_iff_of_br_le {b : ℕ} {G : Finset ℕ} (h : br G ≤ b) {x y : ℕ}
    (hx : x ∈ G) (hy : y ∈ G) (hxy : x ≠ y) :
    x < y ↔ tau (hi G + 1 - b) b x < tau (hi G + 1 - b) b y := by
  have h1 := lo_le_fd hx hy hxy
  have h2 := fd_le_hi hx hy hxy
  unfold br at h
  exact tau_lt_iff hxy (by omega) (by omega)

/-- Direction "TW": `br G ≤ b` implies that TRY passes. -/
theorem tryPass_of_br_le {b : ℕ} {G : Finset ℕ} (h : br G ≤ b) : TryPass b G :=
  fun _ hx _ hy hxy => (tau_lt_iff_of_br_le h hx hy hxy.ne).mp hxy

/-- Direction "TW-converse": if `br G > b`, two distinct keys of `G` have equal `τ`. -/
theorem exists_tau_eq_of_br_gt {b : ℕ} {G : Finset ℕ} (hG : 2 ≤ G.card) (h : b < br G) :
    ∃ x ∈ G, ∃ y ∈ G, x ≠ y ∧ tau (hi G + 1 - b) b x = tau (hi G + 1 - b) b y := by
  obtain ⟨x, hx, y, hy, hxy, hlo⟩ := exists_fd_eq_lo hG
  have h3 := lo_le_hi G
  unfold br at h
  exact ⟨x, hx, y, hy, hxy, tau_eq_of_fd_lt b (by omega)⟩

/-- **TRY criterion**: a group with at least two keys passes iff `br G ≤ b`. -/
theorem tryPass_iff {b : ℕ} {G : Finset ℕ} (hG : 2 ≤ G.card) : TryPass b G ↔ br G ≤ b := by
  constructor
  · intro hp
    by_contra hbr
    obtain ⟨x, hx, y, hy, hxy, heq⟩ := exists_tau_eq_of_br_gt hG (not_le.mp hbr)
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · have := hp x hx y hy hlt; omega
    · have := hp y hy x hx hgt; omega
  · exact tryPass_of_br_le

/-- **TRY criterion** in the wording of the task: TRY passes iff all first differences of the
group lie in the window `[q, q + b)`, `q = hi G + 1 - b`. -/
theorem tryPass_iff_window {b : ℕ} {G : Finset ℕ} (hG : 2 ≤ G.card) :
    TryPass b G ↔ ∀ x ∈ G, ∀ y ∈ G, x ≠ y →
      hi G + 1 - b ≤ fd x y ∧ fd x y < hi G + 1 - b + b := by
  rw [tryPass_iff hG, br_le_iff_window hG]

/-- **TRY criterion, list form** (the test as the algorithm runs it). Let `l` be the keys of
`G` (no repetition) in an order in which `τ` is weakly increasing (the output of the radix sort
by `τ`). The verification "strictly increasing in `τ` and in the full keys" succeeds iff
`br G ≤ b`. -/
theorem try_list_iff {b : ℕ} {G : Finset ℕ} (hG : 2 ≤ G.card) (l : List ℕ)
    (hl : l.toFinset = G) (hnd : l.Nodup)
    (hsorted : (l.map (tau (hi G + 1 - b) b)).Pairwise (· ≤ ·)) :
    ((l.map (tau (hi G + 1 - b) b)).Pairwise (· < ·) ∧ l.Pairwise (· < ·)) ↔ br G ≤ b := by
  have hmem : ∀ x, x ∈ l ↔ x ∈ G := fun x => by rw [← hl, List.mem_toFinset]
  constructor
  · rintro ⟨hstrict, -⟩
    by_contra hbr
    obtain ⟨x, hx, y, hy, hxy, heq⟩ := exists_tau_eq_of_br_gt hG (not_le.mp hbr)
    have hnd' : (l.map (tau (hi G + 1 - b) b)).Nodup :=
      hstrict.imp (fun h => Nat.ne_of_lt h)
    exact hxy (List.inj_on_of_nodup_map hnd' ((hmem x).mpr hx) ((hmem y).mpr hy) heq)
  · intro hbr
    rw [List.pairwise_map] at hsorted ⊢
    have hboth : l.Pairwise (fun a c =>
        tau (hi G + 1 - b) b a < tau (hi G + 1 - b) b c ∧ a < c) := by
      refine (hsorted.and hnd).imp_of_mem ?_
      intro a c ha hc hac
      obtain ⟨hle, hne⟩ := hac
      have h1 := tau_lt_iff_of_br_le hbr ((hmem a).mp ha) ((hmem c).mp hc) hne
      have h2 := tau_lt_iff_of_br_le hbr ((hmem c).mp hc) ((hmem a).mp ha) (Ne.symm hne)
      have hlt : a < c := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hlt
        · have := h2.mp hgt; omega
      exact ⟨h1.mp hlt, hlt⟩
    exact ⟨hboth.imp (fun h => h.1), hboth.imp (fun h => h.2)⟩

/-! ### The `p` computed by TRY is `hi G` -/

theorem log2_or (a c : ℕ) : (a ||| c).log2 = max a.log2 c.log2 := by
  apply le_antisymm
  · by_cases hz : a ||| c = 0
    · rw [hz, Nat.log2_zero]; exact Nat.zero_le _
    · have ha : a < 2 ^ (max a.log2 c.log2 + 1) :=
        lt_of_lt_of_le Nat.lt_log2_self
          (Nat.pow_le_pow_right (by decide) (by have := le_max_left a.log2 c.log2; omega))
      have hc : c < 2 ^ (max a.log2 c.log2 + 1) :=
        lt_of_lt_of_le Nat.lt_log2_self
          (Nat.pow_le_pow_right (by decide) (by have := le_max_right a.log2 c.log2; omega))
      have := (Nat.log2_lt hz).mpr (Nat.or_lt_two_pow ha hc)
      omega
  · apply max_le
    · by_cases ha : a = 0
      · rw [ha, Nat.log2_zero]; exact Nat.zero_le _
      · have h1 : a ≤ a ||| c := Nat.left_le_or
        have hz : a ||| c ≠ 0 := by omega
        exact (Nat.le_log2 hz).mpr (le_trans (Nat.log2_self_le ha) h1)
    · by_cases hc : c = 0
      · rw [hc, Nat.log2_zero]; exact Nat.zero_le _
      · have h1 : c ≤ a ||| c := Nat.right_le_or
        have hz : a ||| c ≠ 0 := by omega
        exact (Nat.le_log2 hz).mpr (le_trans (Nat.log2_self_le hc) h1)

theorem log2_xor_le (a c : ℕ) : (a ^^^ c).log2 ≤ max a.log2 c.log2 := by
  by_cases hz : a ^^^ c = 0
  · rw [hz, Nat.log2_zero]; exact Nat.zero_le _
  · have ha : a < 2 ^ (max a.log2 c.log2 + 1) :=
      lt_of_lt_of_le Nat.lt_log2_self
        (Nat.pow_le_pow_right (by decide) (by have := le_max_left a.log2 c.log2; omega))
    have hc : c < 2 ^ (max a.log2 c.log2 + 1) :=
      lt_of_lt_of_le Nat.lt_log2_self
        (Nat.pow_le_pow_right (by decide) (by have := le_max_right a.log2 c.log2; omega))
    have := (Nat.log2_lt hz).mpr (Nat.xor_lt_two_pow ha hc)
    omega

/-- Ultrametric inequality for first differences. -/
theorem fd_le_max (x y z : ℕ) : fd x y ≤ max (fd x z) (fd y z) := by
  have h : x ^^^ y = (x ^^^ z) ^^^ (y ^^^ z) := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_xor]
    cases x.testBit i <;> cases y.testBit i <;> cases z.testBit i <;> rfl
  unfold fd
  rw [h]
  exact log2_xor_le _ _

theorem log2_foldr_or_le_iff (l : List ℕ) (k : ℕ) :
    (l.foldr (· ||| ·) 0).log2 ≤ k ↔ ∀ a ∈ l, a.log2 ≤ k := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons, List.mem_cons, forall_eq_or_imp]
    rw [log2_or, max_le_iff, ih]

/-- The value `p = msb (OR over x in G of (x XOR x0))` computed by TRY (for any `x0 ∈ G` and
any listing `l` of `G`) equals `hi G`. -/
theorem try_p_eq_hi {G : Finset ℕ} (hG : 2 ≤ G.card) (l : List ℕ) (hl : l.toFinset = G)
    {x0 : ℕ} (hx0 : x0 ∈ G) :
    ((l.map (· ^^^ x0)).foldr (· ||| ·) 0).log2 = hi G := by
  have hmem : ∀ x, x ∈ l ↔ x ∈ G := fun x => by rw [← hl, List.mem_toFinset]
  apply le_antisymm
  · rw [log2_foldr_or_le_iff]
    intro a ha
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    by_cases hxx : x = x0
    · subst hxx
      simp
    · exact fd_le_hi ((hmem x).mp hx) hx0 hxx
  · obtain ⟨x, hx, y, hy, hxy, hhi⟩ := exists_fd_eq_hi hG
    have hall := (log2_foldr_or_le_iff (l.map (· ^^^ x0))
      ((l.map (· ^^^ x0)).foldr (· ||| ·) 0).log2).mp le_rfl
    have h1 : fd x x0 ≤ _ := hall _ (List.mem_map.mpr ⟨x, (hmem x).mpr hx, rfl⟩)
    have h2 : fd y x0 ≤ _ := hall _ (List.mem_map.mpr ⟨y, (hmem y).mpr hy, rfl⟩)
    rw [← hhi]
    exact le_trans (fd_le_max x y x0) (max_le h1 h2)

/-! ## (e) Lemma FD, abstract form -/

/-- If all first differences of `G` lie in `[a, c]`, then `br G ≤ c - a + 1`. -/
theorem br_le_of_window {G : Finset ℕ} {a c : ℕ} (hG : 2 ≤ G.card)
    (h : ∀ x ∈ G, ∀ y ∈ G, x ≠ y → a ≤ fd x y ∧ fd x y ≤ c) : br G ≤ c - a + 1 := by
  obtain ⟨x, hx, y, hy, hxy, hxhi⟩ := exists_fd_eq_hi hG
  obtain ⟨x', hx', y', hy', hxy', hxlo⟩ := exists_fd_eq_lo hG
  have h1 := h x hx y hy hxy
  have h2 := h x' hx' y' hy' hxy'
  unfold br
  omega

/-- **Lemma FD, abstract form.** Let `U` be a unit whose range is
`[top - ω + 1, top]` (lower end truncated at `0`), and suppose every two distinct keys of `U`
have their first difference in that range. Then every subset `G` of `U` with at least two
keys has `br G ≤ ω`. -/
theorem FD {U : Finset ℕ} {top ω : ℕ}
    (hU : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → top + 1 - ω ≤ fd x y ∧ fd x y ≤ top)
    {G : Finset ℕ} (hGU : G ⊆ U) (hG : 2 ≤ G.card) : br G ≤ ω := by
  have h := br_le_of_window hG (fun x hx y hy hxy => hU x (hGU hx) y (hGU hy) hxy)
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hG
  have h1 := hU x (hGU hx) y (hGU hy) hxy
  omega

/-- **Lemma FD from Prop V and nesting.** Units are indexed by `ι`; `le V U` says that `V` is `U`
or a descendant of `U`. If the band of every unit lies in its range, ranges are nested along
`le`, and every two distinct keys of `U` have their first difference in the band of some unit
`V` with `le V U` (their lowest common unit), then every subset of `U` with at least two keys
has `br` at most the width of the range of `U`. -/
theorem FD_nested {ι : Type*} (keys : ι → Finset ℕ) (rlo rhi blo bhi : ι → ℕ)
    (le : ι → ι → Prop)
    (hband : ∀ V, rlo V ≤ blo V ∧ bhi V ≤ rhi V)
    (hnest : ∀ V U, le V U → rlo U ≤ rlo V ∧ rhi V ≤ rhi U)
    (U : ι)
    (hV : ∀ x ∈ keys U, ∀ y ∈ keys U, x ≠ y →
      ∃ V, le V U ∧ blo V ≤ fd x y ∧ fd x y ≤ bhi V)
    {G : Finset ℕ} (hGU : G ⊆ keys U) (hG : 2 ≤ G.card) : br G ≤ rhi U - rlo U + 1 := by
  apply br_le_of_window hG
  intro x hx y hy hxy
  obtain ⟨V, hle, h1, h2⟩ := hV x (hGU hx) y (hGU hy) hxy
  have h3 := hband V
  have h4 := hnest V U hle
  omega

/-! ## Counting straddlers: the core of ST-count and CALLS -/

/-- `I` is an interval of the sorted order of `A`: an element of `A` between two elements of
`I` is in `I`. -/
def ConvexIn (A I : Finset ℕ) : Prop :=
  ∀ x ∈ I, ∀ z ∈ I, ∀ y ∈ A, x ≤ y → y ≤ z → y ∈ I

/-- The minimum of a finset of naturals (`0` for the empty set). -/
def fmin (I : Finset ℕ) : ℕ := if h : I.Nonempty then I.min' h else 0

theorem fmin_mem {I : Finset ℕ} (h : I.Nonempty) : fmin I ∈ I := by
  simp only [fmin, h, ↓reduceDIte]
  exact I.min'_mem h

theorem fmin_le {I : Finset ℕ} {x : ℕ} (hx : x ∈ I) : fmin I ≤ x := by
  have h : I.Nonempty := ⟨x, hx⟩
  simp only [fmin, h, ↓reduceDIte]
  exact I.min'_le x hx

/-- `I` meets two cells of the labelling `cell`. -/
def Straddles (cell : ℕ → ℕ) (I : Finset ℕ) : Prop := ∃ x ∈ I, ∃ y ∈ I, cell x ≠ cell y

theorem straddle_exists_gt {A I : Finset ℕ} {cell : ℕ → ℕ}
    (hmono : ∀ x ∈ A, ∀ y ∈ A, x ≤ y → cell x ≤ cell y) (hsub : I ⊆ A)
    (hs : Straddles cell I) : ∃ z ∈ I, cell (fmin I) < cell z := by
  obtain ⟨x, hx, y, hy, hne⟩ := hs
  have hm : fmin I ∈ I := fmin_mem ⟨x, hx⟩
  have h1 := hmono _ (hsub hm) _ (hsub hx) (fmin_le hx)
  have h2 := hmono _ (hsub hm) _ (hsub hy) (fmin_le hy)
  by_cases h : cell (fmin I) < cell x
  · exact ⟨x, hx, h⟩
  · exact ⟨y, hy, by omega⟩

/-- **Core counting lemma.** Let `cell` be a labelling of the keys `A` that is monotone in the
sorted order (so the cells are consecutive intervals), and let `S` be a family of pairwise
disjoint intervals of the sorted order of `A`, each of which meets two cells. Then `S` has at
most `C - 1` members, `C` the number of cells. -/
theorem card_straddlers_le (A : Finset ℕ) (cell : ℕ → ℕ)
    (hmono : ∀ x ∈ A, ∀ y ∈ A, x ≤ y → cell x ≤ cell y)
    (S : Finset (Finset ℕ)) (hsub : ∀ I ∈ S, I ⊆ A) (hconv : ∀ I ∈ S, ConvexIn A I)
    (hdisj : ∀ I ∈ S, ∀ J ∈ S, I ≠ J → Disjoint I J)
    (hstr : ∀ I ∈ S, Straddles cell I) :
    S.card ≤ (A.image cell).card - 1 := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨I0, hI0⟩
  · simp
  have hA : A.Nonempty := by
    obtain ⟨x, hx, -⟩ := hstr I0 hI0
    exact ⟨x, hsub I0 hI0 hx⟩
  have hmA : A.max' hA ∈ A := A.max'_mem hA
  have key : ∀ I ∈ S, ∀ J ∈ S, fmin I < fmin J → cell (fmin I) < cell (fmin J) := by
    intro I hI J hJ hlt
    obtain ⟨z, hz, hcz⟩ := straddle_exists_gt hmono (hsub I hI) (hstr I hI)
    obtain ⟨y, hy, -⟩ := hstr J hJ
    have hmI : fmin I ∈ I := fmin_mem ⟨z, hz⟩
    have hmJ : fmin J ∈ J := fmin_mem ⟨y, hy⟩
    have hIJ : I ≠ J := by
      rintro rfl
      omega
    have hzJ : z < fmin J := by
      by_contra hcon
      have : fmin J ∈ I :=
        hconv I hI _ hmI _ hz _ (hsub J hJ hmJ) hlt.le (by omega)
      exact Finset.disjoint_left.mp (hdisj I hI J hJ hIJ) this hmJ
    have := hmono _ (hsub I hI hz) _ (hsub J hJ hmJ) hzJ.le
    omega
  have hinj : Set.InjOn (fun I => cell (fmin I)) (S : Set (Finset ℕ)) := by
    intro I hI J hJ heq
    have heq' : cell (fmin I) = cell (fmin J) := heq
    have hI' : I ∈ S := hI
    have hJ' : J ∈ S := hJ
    by_contra hne
    rcases lt_trichotomy (fmin I) (fmin J) with h | h | h
    · have := key I hI' J hJ' h; omega
    · obtain ⟨x, hx, -⟩ := hstr I hI'
      obtain ⟨y, hy, -⟩ := hstr J hJ'
      have hmI : fmin I ∈ I := fmin_mem ⟨x, hx⟩
      have hmJ : fmin J ∈ J := fmin_mem ⟨y, hy⟩
      rw [← h] at hmJ
      exact Finset.disjoint_left.mp (hdisj I hI' J hJ' hne) hmI hmJ
    · have := key J hJ' I hI' h; omega
  have hmaps : ∀ I ∈ S, cell (fmin I) ∈ (A.image cell).erase (cell (A.max' hA)) := by
    intro I hI
    obtain ⟨z, hz, hcz⟩ := straddle_exists_gt hmono (hsub I hI) (hstr I hI)
    have hmI : fmin I ∈ I := fmin_mem ⟨z, hz⟩
    have := hmono _ (hsub I hI hz) _ hmA (A.le_max' _ (hsub I hI hz))
    rw [Finset.mem_erase]
    exact ⟨by omega, Finset.mem_image_of_mem _ (hsub I hI hmI)⟩
  have hcard := Finset.card_le_card_of_injOn (fun I => cell (fmin I)) hmaps hinj
  rw [Finset.card_erase_of_mem (Finset.mem_image_of_mem _ hmA)] at hcard
  exact hcard

/-! ## (b) Lemma ST-count -/

/-- `I` lies inside one of the consecutive blocks `[k M, (k+1) M)`. -/
def InOneBlock (M : ℕ) (I : Finset ℕ) : Prop := ∃ k, I ⊆ Finset.Ico (k * M) ((k + 1) * M)

theorem straddles_of_not_inOneBlock {M : ℕ} (hM : 0 < M) {I : Finset ℕ}
    (h : ¬ InOneBlock M I) : Straddles (fun x => x / M) I := by
  by_contra hs
  apply h
  rcases I.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact ⟨0, by simp⟩
  refine ⟨x / M, fun y hy => ?_⟩
  have hyx : y / M = x / M := by
    by_contra hne
    exact hs ⟨y, hy, x, hx, hne⟩
  rw [Finset.mem_Ico, ← hyx]
  have h1 := Nat.div_add_mod y M
  have h2 := Nat.mod_lt y hM
  have h3 : (y / M + 1) * M = y / M * M + M := Nat.succ_mul _ _
  have h4 : y / M * M = M * (y / M) := Nat.mul_comm _ _
  constructor <;> omega

/-- The number of blocks of length `M` that meet `[0, n)` is at most `⌈n / M⌉`. -/
theorem card_image_div_le (n M : ℕ) (hM : 0 < M) :
    ((Finset.range n).image (fun x => x / M)).card ≤ (n + M - 1) / M := by
  have hsub : (Finset.range n).image (fun x => x / M) ⊆ Finset.range ((n + M - 1) / M) := by
    intro k hk
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk
    rw [Finset.mem_range] at hx ⊢
    rw [Nat.div_lt_iff_lt_mul hM]
    have h1 := Nat.div_add_mod (n + M - 1) M
    have h2 := Nat.mod_lt (n + M - 1) hM
    have h3 : (n + M - 1) / M * M = M * ((n + M - 1) / M) := Nat.mul_comm _ _
    omega
  calc ((Finset.range n).image (fun x => x / M)).card
      ≤ (Finset.range ((n + M - 1) / M)).card := Finset.card_le_card hsub
    _ = (n + M - 1) / M := Finset.card_range _

open Classical in
/-- Count form of ST-count: at most `⌈n / M⌉ - 1` pairwise disjoint intervals of `[0, n)` are
not inside one block. -/
theorem ST_card (n M : ℕ) (hM : 0 < M) (P : Finset (Finset ℕ))
    (hsub : ∀ I ∈ P, I ⊆ Finset.range n) (hconv : ∀ I ∈ P, ConvexIn (Finset.range n) I)
    (hdisj : ∀ I ∈ P, ∀ J ∈ P, I ≠ J → Disjoint I J) :
    (P.filter (fun I => ¬ InOneBlock M I)).card ≤ (n + M - 1) / M - 1 := by
  have h := card_straddlers_le (Finset.range n) (fun x => x / M)
    (fun x _ y _ hxy => Nat.div_le_div_right hxy)
    (P.filter (fun I => ¬ InOneBlock M I))
    (fun I hI => hsub I (Finset.mem_filter.mp hI).1)
    (fun I hI => hconv I (Finset.mem_filter.mp hI).1)
    (fun I hI J hJ hne => hdisj I (Finset.mem_filter.mp hI).1 J (Finset.mem_filter.mp hJ).1 hne)
    (fun I hI => straddles_of_not_inOneBlock hM (Finset.mem_filter.mp hI).2)
  have h2 := card_image_div_le n M hM
  omega

open Classical in
/-- **Lemma ST-count.** Let `[0, n)` be cut into consecutive blocks of length `M ≥ 1`, and let
`P` be a family of pairwise disjoint intervals of `[0, n)` of length at most `q` (for instance
the parts of a partition of `[0, n)` into intervals). The intervals of `P` that are not inside
one block have total length at most `(⌈n / M⌉ - 1) q`. -/
theorem ST_count (n M q : ℕ) (hM : 0 < M) (P : Finset (Finset ℕ))
    (hsub : ∀ I ∈ P, I ⊆ Finset.range n) (hconv : ∀ I ∈ P, ConvexIn (Finset.range n) I)
    (hdisj : ∀ I ∈ P, ∀ J ∈ P, I ≠ J → Disjoint I J) (hlen : ∀ I ∈ P, I.card ≤ q) :
    ∑ I ∈ P.filter (fun I => ¬ InOneBlock M I), I.card ≤ ((n + M - 1) / M - 1) * q := by
  have hcount := ST_card n M hM P hsub hconv hdisj
  have hsum := Finset.sum_le_card_nsmul (P.filter (fun I => ¬ InOneBlock M I))
    (fun I => I.card) q (fun I hI => hlen I (Finset.mem_filter.mp hI).1)
  rw [smul_eq_mul] at hsum
  exact le_trans hsum (Nat.mul_le_mul_right q hcount)

theorem convexIn_Ico (A : Finset ℕ) (a c : ℕ) : ConvexIn A (Finset.Ico a c) := by
  intro x hx z hz y _ hxy hyz
  rw [Finset.mem_Ico] at hx hz ⊢
  omega

open Classical in
/-- **Lemma ST-count**, literal form: `P` is a partition of `[0, n)` into intervals
`[a, c)` of length at most `q`. -/
theorem ST_count_partition (n M q : ℕ) (hM : 0 < M) (P : Finpartition (Finset.range n))
    (hint : ∀ I ∈ P.parts, ∃ a c, I = Finset.Ico a c) (hlen : ∀ I ∈ P.parts, I.card ≤ q) :
    ∑ I ∈ P.parts.filter (fun I => ¬ InOneBlock M I), I.card ≤ ((n + M - 1) / M - 1) * q := by
  refine ST_count n M q hM P.parts (fun I hI => P.le hI) ?_ ?_ hlen
  · intro I hI
    obtain ⟨a, c, rfl⟩ := hint I hI
    exact convexIn_Ico _ a c
  · intro I hI J hJ hne
    exact P.disjoint hI hJ hne

/-! ## (c) CALLS -/

open Classical in
/-- **CALLS, counting form.** Let the keys `A` be partitioned into cells `Q`, each an interval
of the sorted order of `A`, and let `P` be the groups of one round: pairwise disjoint nonempty
intervals of the sorted order of `A`. The groups that are not contained in one cell number at
most `C - 1`, where `C` is the number of cells. -/
theorem CALLS (A : Finset ℕ) (Q : Finpartition A) (hQ : ∀ c ∈ Q.parts, ConvexIn A c)
    (P : Finset (Finset ℕ)) (hsub : ∀ I ∈ P, I ⊆ A) (hne : ∀ I ∈ P, I.Nonempty)
    (hconv : ∀ I ∈ P, ConvexIn A I) (hdisj : ∀ I ∈ P, ∀ J ∈ P, I ≠ J → Disjoint I J) :
    (P.filter (fun I => ¬ ∃ c ∈ Q.parts, I ⊆ c)).card ≤ Q.parts.card - 1 := by
  have hmono : ∀ x ∈ A, ∀ y ∈ A, x ≤ y → fmin (Q.part x) ≤ fmin (Q.part y) := by
    intro x hx y hy hxy
    by_contra hlt
    have hpy : Q.part y ∈ Q.parts := Q.part_mem.mpr hy
    have hyy : y ∈ Q.part y := Q.mem_part hy
    have hxx : x ∈ Q.part x := Q.mem_part hx
    have h1 : fmin (Q.part y) ∈ Q.part y := fmin_mem ⟨y, hyy⟩
    have h2 : fmin (Q.part x) ≤ x := fmin_le hxx
    have hxin : x ∈ Q.part y := hQ _ hpy _ h1 _ hyy x hx (by omega) hxy
    have : Q.part x = Q.part y := Q.part_eq_of_mem hpy hxin
    rw [this] at hlt
    exact hlt le_rfl
  have hstr : ∀ I ∈ P.filter (fun I => ¬ ∃ c ∈ Q.parts, I ⊆ c),
      Straddles (fun x => fmin (Q.part x)) I := by
    intro I hI
    obtain ⟨hIP, hnot⟩ := Finset.mem_filter.mp hI
    obtain ⟨x, hx⟩ := hne I hIP
    have hxA : x ∈ A := hsub I hIP hx
    have hpx : Q.part x ∈ Q.parts := Q.part_mem.mpr hxA
    have hns : ¬ I ⊆ Q.part x := fun h => hnot ⟨_, hpx, h⟩
    obtain ⟨y, hy, hyn⟩ := Finset.not_subset.mp hns
    have hyA : y ∈ A := hsub I hIP hy
    have hpy : Q.part y ∈ Q.parts := Q.part_mem.mpr hyA
    refine ⟨x, hx, y, hy, ?_⟩
    intro heq
    have heq' : fmin (Q.part x) = fmin (Q.part y) := heq
    have h1 : fmin (Q.part x) ∈ Q.part x := fmin_mem ⟨x, Q.mem_part hxA⟩
    have h2 : fmin (Q.part y) ∈ Q.part y := fmin_mem ⟨y, Q.mem_part hyA⟩
    rw [← heq'] at h2
    have : Q.part x = Q.part y :=
      (Q.part_eq_of_mem hpx h1).symm.trans (Q.part_eq_of_mem hpy h2)
    exact hyn (this ▸ Q.mem_part hyA)
  have h := card_straddlers_le A (fun x => fmin (Q.part x)) hmono
    (P.filter (fun I => ¬ ∃ c ∈ Q.parts, I ⊆ c))
    (fun I hI => hsub I (Finset.mem_filter.mp hI).1)
    (fun I hI => hconv I (Finset.mem_filter.mp hI).1)
    (fun I hI J hJ hne => hdisj I (Finset.mem_filter.mp hI).1 J (Finset.mem_filter.mp hJ).1 hne)
    hstr
  have hcard : (A.image (fun x => fmin (Q.part x))).card ≤ Q.parts.card := by
    have hsubset : A.image (fun x => fmin (Q.part x)) ⊆ Q.parts.image fmin := by
      intro k hk
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk
      exact Finset.mem_image_of_mem _ (Q.part_mem.mpr hx)
    exact le_trans (Finset.card_le_card hsubset) Finset.card_image_le
  omega

/-- **Lemma FAIL** (first half): a group inside a cell with `br ≤ b` passes TRY. -/
theorem tryPass_of_subset_cell {b : ℕ} {G c : Finset ℕ} (hGc : G ⊆ c) (hc : br c ≤ b) :
    TryPass b G :=
  tryPass_of_br_le (le_trans (BR_mono hGc) hc)

open Classical in
/-- **Lemma CALLS.** Let the keys `A` be partitioned into `C` cells, each an interval of the
sorted order with `br ≤ b`. In any round (groups = pairwise disjoint nonempty intervals of the
sorted order) at most `C - 1` groups fail TRY. -/
theorem CALLS_try (b : ℕ) (A : Finset ℕ) (Q : Finpartition A)
    (hQ : ∀ c ∈ Q.parts, ConvexIn A c) (hbr : ∀ c ∈ Q.parts, br c ≤ b)
    (P : Finset (Finset ℕ)) (hsub : ∀ I ∈ P, I ⊆ A) (hne : ∀ I ∈ P, I.Nonempty)
    (hconv : ∀ I ∈ P, ConvexIn A I) (hdisj : ∀ I ∈ P, ∀ J ∈ P, I ≠ J → Disjoint I J) :
    (P.filter (fun G => ¬ TryPass b G)).card ≤ Q.parts.card - 1 := by
  refine le_trans (Finset.card_le_card ?_) (CALLS A Q hQ P hsub hne hconv hdisj)
  intro G hG
  obtain ⟨hGP, hfail⟩ := Finset.mem_filter.mp hG
  refine Finset.mem_filter.mpr ⟨hGP, ?_⟩
  rintro ⟨c, hc, hGc⟩
  exact hfail (tryPass_of_subset_cell hGc (hbr c hc))

open Classical in
/-- Second part of Lemma CALLS: if every group of the round has at most `S` keys, the keys in
failing groups number at most `(C - 1) S`. -/
theorem CALLS_failed_keys (b S : ℕ) (A : Finset ℕ) (Q : Finpartition A)
    (hQ : ∀ c ∈ Q.parts, ConvexIn A c) (hbr : ∀ c ∈ Q.parts, br c ≤ b)
    (P : Finset (Finset ℕ)) (hsub : ∀ I ∈ P, I ⊆ A) (hne : ∀ I ∈ P, I.Nonempty)
    (hconv : ∀ I ∈ P, ConvexIn A I) (hdisj : ∀ I ∈ P, ∀ J ∈ P, I ≠ J → Disjoint I J)
    (hsize : ∀ I ∈ P, I.card ≤ S) :
    ∑ G ∈ P.filter (fun G => ¬ TryPass b G), G.card ≤ (Q.parts.card - 1) * S := by
  have hcount := CALLS_try b A Q hQ hbr P hsub hne hconv hdisj
  have hsum := Finset.sum_le_card_nsmul (P.filter (fun G => ¬ TryPass b G))
    (fun I => I.card) S (fun I hI => hsize I (Finset.mem_filter.mp hI).1)
  rw [smul_eq_mul] at hsum
  exact le_trans hsum (Nat.mul_le_mul_right S hcount)

end V64B.HSTCore

#print axioms V64B.HSTCore.BR_mono
#print axioms V64B.HSTCore.BR_mono_of_two_le
#print axioms V64B.HSTCore.ST_count
#print axioms V64B.HSTCore.ST_count_partition
#print axioms V64B.HSTCore.card_straddlers_le
#print axioms V64B.HSTCore.CALLS
#print axioms V64B.HSTCore.CALLS_try
#print axioms V64B.HSTCore.CALLS_failed_keys
#print axioms V64B.HSTCore.tryPass_iff
#print axioms V64B.HSTCore.tryPass_iff_window
#print axioms V64B.HSTCore.try_list_iff
#print axioms V64B.HSTCore.try_p_eq_hi
#print axioms V64B.HSTCore.FD
#print axioms V64B.HSTCore.FD_nested
