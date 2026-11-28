import Mathlib

/-!
# V106, researcher `c_layout`, item CL-4: the counting core of the Model V lower bound

Model V (a restricted indivisibility model, NOT a word-RAM model).

* `Cell` is the finite set of memory cells (`S = Fintype.card Cell`), `C` the finite set of
  contexts (`M = Fintype.card C`); the value token of context `x` is `x` itself.  A
  configuration is `m : Cell → Finset C` (tokens are freely copyable, so a cell holds a SET of
  tokens); `Bounded J m` says every cell holds at most `J` tokens.
* `Step c J m m'`: read `c` cells `rd : Fin c → Cell`, choose a destination `d` and a set `U`
  of at most `J` tokens, every one of which is present in a cell read; `m' = m[d := U]`.
  Which step is taken is unrestricted (free knowledge of the demand, free computation).
* `Run c J init T m`: `m` is obtained from the fixed, demand-independent `init` by exactly
  `T` steps.
* Keys `K` (`n = Fintype.card K`), packets `P`, `pk : K → P`, and `r` fixed demand-independent
  output cells per packet `out : P → Fin r → Cell`.  `Serves out pk m a`: for every key `i`
  the token `a i` is in one of the `r` output cells of the packet of `i`.
* `Servable … T a`: some configuration reachable in at most `T` steps serves demand `a`.
* `Bal q`: the balanced demands, every context requested by exactly `q` keys (`n = q M`).

Main statements (deterministic counting; the probability is a ratio of cardinalities):

* `card_succ_le`  : a bounded configuration has at most `S^(c+1) 2^(cJ)` successors.
* `card_reach_le` : at most `(S^(c+1) 2^(cJ))^T` configurations after exactly `T` steps.
* `card_served_le`: a bounded configuration serves at most `(rJ)^n` demands.
* `card_servable_le`: at most `(S^(c+1) 2^(cJ))^T (rJ)^n` demands are servable in `≤ T` steps
  (padding short runs by a no-op needs `c ≥ 1` and a cell; both hypotheses are explicit).
* `balanced_count_lower`: `M^n ≤ (n+1)^M · #Bal` when `n = q M`.
* `modelV_lower_bound`: if `2 (S^(c+1) 2^(cJ))^T (rJ)^n (n+1)^M ≤ M^n` then at most half of
  the balanced demands are servable within `T` steps.
* `modelV_randomized`: the same for a randomized algorithm (finite seed space `Ω`), as a
  count of (seed, demand) pairs.
* `Tstar_bridge`, `modelV_Tstar`: the logarithmic form.  The hypothesis is
  `T · ((c+1) log2 S + cJ) ≤ n (log2 M − log2 (rJ)) − M log2 (n+1) − 1`, i.e. `T ≤ T*`
  with the division cleared.

Not in this file: the asymptotic readings (`M = B^t`, `S = poly n`, literal values `J = w/h`,
sums over rounds), items (b) and (c) of CL-4 (per-depth step counts, mixed-depth builders,
the adaptive conjecture), and any word-RAM statement.
-/

namespace V106

open Finset Nat

open scoped Classical

noncomputable section

/-! ## Part 1: factorial inequalities -/

lemma fact_add_le (k d : ℕ) : (k + d)! ≤ k ! * (k + d) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 : (k + (d + 1))! = (k + d + 1) * (k + d)! := by
      rw [← Nat.add_assoc, Nat.factorial_succ]
    have h2 : (k + d) ^ d ≤ (k + d + 1) ^ d := Nat.pow_le_pow_left (Nat.le_succ _) d
    calc (k + (d + 1))! = (k + d + 1) * (k + d)! := h1
      _ ≤ (k + d + 1) * (k ! * (k + d) ^ d) := Nat.mul_le_mul_left _ ih
      _ ≤ (k + d + 1) * (k ! * (k + d + 1) ^ d) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2)
      _ = k ! * (k + (d + 1)) ^ (d + 1) := by rw [← Nat.add_assoc]; ring

lemma fact_mul_pow_le (q d : ℕ) : q ! * q ^ d ≤ (q + d)! := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 : (q + (d + 1))! = (q + d + 1) * (q + d)! := by
      rw [← Nat.add_assoc, Nat.factorial_succ]
    calc q ! * q ^ (d + 1) = q * (q ! * q ^ d) := by ring
      _ ≤ (q + d + 1) * (q + d)! := Nat.mul_le_mul (by omega) ih
      _ = (q + (d + 1))! := h1.symm

lemma fact_key (q k : ℕ) : q ! * q ^ k ≤ k ! * q ^ q := by
  rcases le_total q k with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    calc q ! * q ^ (q + d) = (q ! * q ^ d) * q ^ q := by ring
      _ ≤ (q + d)! * q ^ q := Nat.mul_le_mul_right _ (fact_mul_pow_le q d)
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    calc (k + d)! * (k + d) ^ k ≤ (k ! * (k + d) ^ d) * (k + d) ^ k :=
          Nat.mul_le_mul_right _ (fact_add_le k d)
      _ = k ! * (k + d) ^ (k + d) := by ring

/-- If `∑ κ = q · |ι|` then `(q!)^|ι| ≤ ∏ κ_i!`: the balanced type has the smallest
stabilizer. -/
lemma pow_fact_le_prod_fact {ι : Type*} [Fintype ι] (κ : ι → ℕ) (q : ℕ)
    (hsum : ∑ i, κ i = q * Fintype.card ι) :
    (q !) ^ Fintype.card ι ≤ ∏ i, (κ i)! := by
  rcases Nat.eq_zero_or_pos q with hq | hq
  · subst hq
    simp only [Nat.factorial_zero, one_pow]
    exact Nat.one_le_iff_ne_zero.2 (Finset.prod_pos fun i _ => Nat.factorial_pos _).ne'
  · have h1 : ∏ i, (q ! * q ^ κ i) ≤ ∏ i, ((κ i)! * q ^ q) :=
      Finset.prod_le_prod (fun i _ => fact_key q (κ i))
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.prod_pow_eq_pow_sum, hsum, Finset.prod_const, Finset.card_univ, ← pow_mul] at h1
    exact Nat.le_of_mul_le_mul_right h1 (Nat.pow_pos hq)

/-! ## Part 2: the number of balanced demands -/

section Count

variable {K C : Type*} [Fintype K] [Fintype C]

/-- `fib f i` is the number of keys with context `i`. -/
def fib (f : K → C) (i : C) : ℕ := Fintype.card {a // f a = i}

lemma sum_fib (f : K → C) : ∑ i, fib f i = Fintype.card K := by
  unfold fib
  rw [← Fintype.card_sigma]
  exact Fintype.card_congr (Equiv.sigmaFiberEquiv f)

omit [Fintype C] in
lemma fib_le (f : K → C) (i : C) : fib f i ≤ Fintype.card K :=
  Fintype.card_subtype_le _

omit [Fintype C] in
lemma fib_comp (f : K → C) (σ : Equiv.Perm K) : fib (f ∘ σ) = fib f := by
  funext i
  exact Fintype.card_congr (σ.subtypeEquiv fun a => Iff.rfl)

omit [Fintype C] in
lemma exists_perm_of_fib_eq (f g : K → C) (h : fib g = fib f) :
    ∃ σ : Equiv.Perm K, f ∘ σ = g := by
  have es : ∀ i, {a // g a = i} ≃ {a // f a = i} :=
    fun i => Fintype.equivOfCardEq (congrFun h i)
  refine ⟨(Equiv.sigmaFiberEquiv g).symm.trans
    ((Equiv.sigmaCongrRight es).trans (Equiv.sigmaFiberEquiv f)), ?_⟩
  funext a
  exact (es (g a) ⟨a, rfl⟩).2

lemma card_fiber_eq (f g : K → C) (σ₀ : Equiv.Perm K) (h : f ∘ σ₀ = g) :
    #(univ.filter fun σ : Equiv.Perm K => f ∘ σ = g)
      = #(univ.filter fun σ : Equiv.Perm K => f ∘ σ = f) := by
  symm
  refine Finset.card_bij (fun τ _ => τ * σ₀) ?_ ?_ ?_
  · intro τ hτ
    have hτ' : f ∘ τ = f := (mem_filter.1 hτ).2
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, hτ', h]
  · intro τ₁ _ τ₂ _ e
    exact mul_right_cancel e
  · intro σ hσ
    have hσ' : f ∘ σ = g := (mem_filter.1 hσ).2
    refine ⟨σ * σ₀⁻¹, mem_filter.2 ⟨mem_univ _, ?_⟩, inv_mul_cancel_right _ _⟩
    funext a
    have e1 : f (σ (σ₀⁻¹ a)) = g (σ₀⁻¹ a) := congrFun hσ' (σ₀⁻¹ a)
    have e2 : f (σ₀ (σ₀⁻¹ a)) = g (σ₀⁻¹ a) := congrFun h (σ₀⁻¹ a)
    show f (σ (σ₀⁻¹ a)) = f a
    rw [e1, ← e2]
    show f (σ₀ (σ₀.symm a)) = f a
    rw [Equiv.apply_symm_apply]

lemma card_stab (f : K → C) :
    #(univ.filter fun σ : Equiv.Perm K => f ∘ σ = f) = ∏ i, (fib f i)! := by
  rw [← Fintype.card_subtype]
  unfold fib
  convert DomMulAct.stabilizer_card f

/-- Orbit-stabilizer for the type class of `f`:
`#{g : same fibre sizes as f} · ∏ (fibre sizes)! = n!`. -/
lemma class_card (f : K → C) :
    #(univ.filter fun g : K → C => fib g = fib f) * ∏ i, (fib f i)!
      = (Fintype.card K)! := by
  have H := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (Equiv.Perm K)))
    (t := univ.filter fun g : K → C => fib g = fib f)
    (f := fun σ : Equiv.Perm K => f ∘ σ)
    (by intro σ _; simp [fib_comp])
  have hterm : ∀ g ∈ univ.filter (fun g : K → C => fib g = fib f),
      #(univ.filter fun σ : Equiv.Perm K => f ∘ σ = g)
        = #(univ.filter fun σ : Equiv.Perm K => f ∘ σ = f) := by
    intro g hg
    obtain ⟨σ₀, h⟩ := exists_perm_of_fib_eq f g (mem_filter.1 hg).2
    exact card_fiber_eq f g σ₀ h
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, card_stab,
    Finset.card_univ, Fintype.card_perm] at H
  exact H.symm

/-- Balanced demands: every context is requested by exactly `q` keys. -/
def Bal (K C : Type*) [Fintype K] [Fintype C] (q : ℕ) : Finset (K → C) :=
  univ.filter fun a => ∀ i, fib a i = q

lemma exists_balanced (q : ℕ) (hK : Fintype.card K = q * Fintype.card C) :
    ∃ f₀ : K → C, ∀ i, fib f₀ i = q := by
  have e : K ≃ C × Fin q :=
    Fintype.equivOfCardEq (by rw [Fintype.card_prod, Fintype.card_fin, hK, Nat.mul_comm])
  refine ⟨fun a => (e a).1, fun i => ?_⟩
  unfold fib
  have e1 : {a // (e a).1 = i} ≃ {p : C × Fin q // p.1 = i} :=
    e.subtypeEquiv fun _ => Iff.rfl
  have e2 : {p : C × Fin q // p.1 = i} ≃ Fin q :=
    ⟨fun p => p.1.2, fun j => ⟨(i, j), rfl⟩, by rintro ⟨⟨a, b⟩, rfl⟩; rfl, fun _ => rfl⟩
  rw [Fintype.card_congr (e1.trans e2), Fintype.card_fin]

/-- **Number of balanced demands.**  If `n = q M` then `M^n ≤ (n+1)^M · #Bal`. -/
theorem balanced_count_lower (q : ℕ) (hK : Fintype.card K = q * Fintype.card C) :
    Fintype.card C ^ Fintype.card K
      ≤ (Fintype.card K + 1) ^ Fintype.card C * #(Bal K C q) := by
  obtain ⟨f₀, hf₀⟩ := exists_balanced (K := K) (C := C) q hK
  have hBalEq : Bal K C q = univ.filter fun g : K → C => fib g = fib f₀ := by
    ext g
    simp only [Bal, mem_filter, mem_univ, true_and]
    constructor
    · intro h; funext i; rw [h i, hf₀ i]
    · intro h i; rw [h, hf₀ i]
  have hB : #(Bal K C q) * (q !) ^ Fintype.card C = (Fintype.card K)! := by
    have := class_card f₀
    rw [← hBalEq] at this
    simpa [hf₀, Finset.prod_const, Finset.card_univ] using this
  have hle : ∀ f : K → C, #(univ.filter fun g : K → C => fib g = fib f) ≤ #(Bal K C q) := by
    intro f
    have h1 := class_card f
    have h2 : (q !) ^ Fintype.card C ≤ ∏ i, (fib f i)! :=
      pow_fact_le_prod_fact (fib f) q (by rw [sum_fib, hK])
    have hpos : 0 < ∏ i, (fib f i)! := Finset.prod_pos fun i _ => Nat.factorial_pos _
    have h3 : #(univ.filter fun g : K → C => fib g = fib f) * ∏ i, (fib f i)!
        ≤ #(Bal K C q) * ∏ i, (fib f i)! := by
      rw [h1, ← hB]
      exact Nat.mul_le_mul_left _ h2
    exact Nat.le_of_mul_le_mul_right h3 hpos
  -- group all demands by their type
  let typ : (K → C) → (C → Fin (Fintype.card K + 1)) :=
    fun g i => ⟨fib g i, Nat.lt_succ_of_le (fib_le g i)⟩
  have H := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (K → C)))
    (t := (univ : Finset (C → Fin (Fintype.card K + 1)))) (f := typ)
    (by intro g _; simp)
  have hfib : ∀ κ ∈ (univ : Finset (C → Fin (Fintype.card K + 1))),
      #(univ.filter fun g : K → C => typ g = κ) ≤ #(Bal K C q) := by
    intro κ _
    rcases (univ.filter fun g : K → C => typ g = κ).eq_empty_or_nonempty with he | ⟨f, hf⟩
    · rw [he]; simp
    · refine le_trans (Finset.card_le_card ?_) (hle f)
      intro g hg
      have e1 : typ g = κ := (mem_filter.1 hg).2
      have e2 : typ f = κ := (mem_filter.1 hf).2
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      funext i
      have := congrArg Fin.val (congrFun (e1.trans e2.symm) i)
      exact this
  calc Fintype.card C ^ Fintype.card K = #(univ : Finset (K → C)) := by
        rw [Finset.card_univ, Fintype.card_fun]
    _ = ∑ κ ∈ (univ : Finset (C → Fin (Fintype.card K + 1))),
          #(univ.filter fun g : K → C => typ g = κ) := H
    _ ≤ ∑ _κ ∈ (univ : Finset (C → Fin (Fintype.card K + 1))), #(Bal K C q) :=
        Finset.sum_le_sum hfib
    _ = (Fintype.card K + 1) ^ Fintype.card C * #(Bal K C q) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          smul_eq_mul]

end Count

/-! ## Part 3: Model V -/

section Model

variable {Cell C K P : Type*} [Fintype Cell] [Fintype C] [Fintype K]

/-- A configuration: the set of value tokens held by every cell. -/
abbrev Config (Cell C : Type*) := Cell → Finset C

/-- Every cell holds at most `J` tokens. -/
def Bounded (J : ℕ) (m : Config Cell C) : Prop := ∀ x, #(m x) ≤ J

/-- One step: read `c` cells, write one cell with at most `J` of the tokens read. -/
def Step (c J : ℕ) (m m' : Config Cell C) : Prop :=
  ∃ (rd : Fin c → Cell) (d : Cell) (U : Finset C),
    U ⊆ (univ : Finset (Fin c)).biUnion (fun k => m (rd k)) ∧ #U ≤ J ∧
      m' = Function.update m d U

/-- `Run c J init T m`: `m` is reached from `init` by exactly `T` steps. -/
inductive Run (c J : ℕ) (init : Config Cell C) : ℕ → Config Cell C → Prop
  | zero : Run c J init 0 init
  | succ {T : ℕ} {m m' : Config Cell C} :
      Run c J init T m → Step c J m m' → Run c J init (T + 1) m'

/-- Configuration `m` serves demand `a`: the token of every key is in one of the `r` output
cells of its packet. -/
def Serves {r : ℕ} (out : P → Fin r → Cell) (pk : K → P) (m : Config Cell C)
    (a : K → C) : Prop :=
  ∀ i, ∃ j, a i ∈ m (out (pk i) j)

/-- Demand `a` can be served within `T` steps from `init`. -/
def Servable (c J : ℕ) (init : Config Cell C) {r : ℕ} (out : P → Fin r → Cell)
    (pk : K → P) (T : ℕ) (a : K → C) : Prop :=
  ∃ T', T' ≤ T ∧ ∃ m, Run c J init T' m ∧ Serves out pk m a

omit [Fintype Cell] [Fintype C] in
lemma Step.bounded {c J : ℕ} {m m' : Config Cell C} (hb : Bounded J m)
    (h : Step c J m m') : Bounded J m' := by
  obtain ⟨rd, d, U, _, hU, rfl⟩ := h
  intro x
  rw [Function.update_apply]
  split_ifs
  · exact hU
  · exact hb x

omit [Fintype Cell] [Fintype C] in
lemma Run.bounded {c J : ℕ} {init : Config Cell C} (hb : Bounded J init) {T : ℕ}
    {m : Config Cell C} (h : Run c J init T m) : Bounded J m := by
  induction h with
  | zero => exact hb
  | succ _ hs ih => exact hs.bounded ih

omit [Fintype Cell] [Fintype C] in
/-- With `c ≥ 1` the no-op (read a cell and write it back) is a step. -/
lemma Step.noop {c J : ℕ} (hc : 0 < c) (x : Cell) {m : Config Cell C} (hb : Bounded J m) :
    Step c J m m :=
  ⟨fun _ => x, x, m x, fun _ ht => mem_biUnion.2 ⟨⟨0, hc⟩, mem_univ _, ht⟩, hb x,
    (Function.update_eq_self x m).symm⟩

omit [Fintype Cell] [Fintype C] in
lemma Run.pad [Nonempty Cell] {c J : ℕ} (hc : 0 < c) {init : Config Cell C}
    (hb : Bounded J init) {T : ℕ} {m : Config Cell C} (h : Run c J init T m) (d : ℕ) :
    Run c J init (T + d) m := by
  induction d with
  | zero => exact h
  | succ d ih =>
    obtain ⟨x⟩ := ‹Nonempty Cell›
    exact Run.succ ih (Step.noop hc x (ih.bounded hb))

/-- A bounded configuration has at most `S^(c+1) 2^(cJ)` successors. -/
theorem card_succ_le (c J : ℕ) (m : Config Cell C) (hb : Bounded J m) :
    #(univ.filter fun m' : Config Cell C => Step c J m m')
      ≤ Fintype.card Cell ^ (c + 1) * 2 ^ (c * J) := by
  have hU : ∀ rd : Fin c → Cell,
      #((univ : Finset (Fin c)).biUnion fun k => m (rd k)) ≤ c * J := by
    intro rd
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun k _ => hb (rd k)).trans ?_)
    simp
  calc #(univ.filter fun m' : Config Cell C => Step c J m m')
      ≤ #((univ : Finset ((Fin c → Cell) × Cell)).biUnion fun p =>
          (((univ : Finset (Fin c)).biUnion fun k => m (p.1 k)).powerset).image
            fun U => Function.update m p.2 U) := by
        refine Finset.card_le_card ?_
        intro m' hm'
        obtain ⟨rd, d, U, hsub, _, rfl⟩ := (mem_filter.1 hm').2
        exact mem_biUnion.2 ⟨(rd, d), mem_univ _,
          mem_image.2 ⟨U, mem_powerset.2 hsub, rfl⟩⟩
    _ ≤ ∑ p : (Fin c → Cell) × Cell,
          #((((univ : Finset (Fin c)).biUnion fun k => m (p.1 k)).powerset).image
            fun U => Function.update m p.2 U) := Finset.card_biUnion_le
    _ ≤ ∑ _p : (Fin c → Cell) × Cell, 2 ^ (c * J) := by
        refine Finset.sum_le_sum fun p _ => Finset.card_image_le.trans ?_
        rw [Finset.card_powerset]
        exact Nat.pow_le_pow_right (by norm_num) (hU p.1)
    _ = Fintype.card Cell ^ (c + 1) * 2 ^ (c * J) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
          Fintype.card_fin, smul_eq_mul, pow_succ]

/-- At most `(S^(c+1) 2^(cJ))^T` configurations are reachable in exactly `T` steps. -/
theorem card_reach_le (c J : ℕ) (init : Config Cell C) (hb : Bounded J init) (T : ℕ) :
    #(univ.filter fun m : Config Cell C => Run c J init T m)
      ≤ (Fintype.card Cell ^ (c + 1) * 2 ^ (c * J)) ^ T := by
  induction T with
  | zero =>
    have : (univ.filter fun m : Config Cell C => Run c J init 0 m) ⊆ {init} := by
      intro m hm
      have h := (mem_filter.1 hm).2
      cases h
      exact mem_singleton_self _
    simpa using Finset.card_le_card this
  | succ T ih =>
    have hsub : (univ.filter fun m : Config Cell C => Run c J init (T + 1) m) ⊆
        (univ.filter fun m : Config Cell C => Run c J init T m).biUnion
          (fun m => univ.filter fun m' : Config Cell C => Step c J m m') := by
      intro m' hm'
      have h := (mem_filter.1 hm').2
      cases h with
      | succ h1 h2 =>
        exact mem_biUnion.2 ⟨_, mem_filter.2 ⟨mem_univ _, h1⟩, mem_filter.2 ⟨mem_univ _, h2⟩⟩
    calc #(univ.filter fun m : Config Cell C => Run c J init (T + 1) m)
        ≤ #((univ.filter fun m : Config Cell C => Run c J init T m).biUnion
            (fun m => univ.filter fun m' : Config Cell C => Step c J m m')) :=
          Finset.card_le_card hsub
      _ ≤ ∑ m ∈ univ.filter (fun m : Config Cell C => Run c J init T m),
            #(univ.filter fun m' : Config Cell C => Step c J m m') := Finset.card_biUnion_le
      _ ≤ ∑ _m ∈ univ.filter (fun m : Config Cell C => Run c J init T m),
            Fintype.card Cell ^ (c + 1) * 2 ^ (c * J) :=
          Finset.sum_le_sum fun m hm =>
            card_succ_le c J m ((mem_filter.1 hm).2.bounded hb)
      _ = #(univ.filter fun m : Config Cell C => Run c J init T m)
            * (Fintype.card Cell ^ (c + 1) * 2 ^ (c * J)) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (Fintype.card Cell ^ (c + 1) * 2 ^ (c * J)) ^ T
            * (Fintype.card Cell ^ (c + 1) * 2 ^ (c * J)) := Nat.mul_le_mul_right _ ih
      _ = (Fintype.card Cell ^ (c + 1) * 2 ^ (c * J)) ^ (T + 1) := (pow_succ _ _).symm

omit [Fintype Cell] in
/-- A bounded configuration serves at most `(rJ)^n` demands. -/
theorem card_served_le {r : ℕ} (out : P → Fin r → Cell) (pk : K → P) (J : ℕ)
    (m : Config Cell C) (hb : Bounded J m) :
    #(univ.filter fun a : K → C => Serves out pk m a) ≤ (r * J) ^ Fintype.card K := by
  have hsub : (univ.filter fun a : K → C => Serves out pk m a) ⊆
      Fintype.piFinset (fun i : K => (univ : Finset (Fin r)).biUnion
        fun j => m (out (pk i) j)) := by
    intro a ha
    refine Fintype.mem_piFinset.2 fun i => ?_
    obtain ⟨j, hj⟩ := (mem_filter.1 ha).2 i
    exact mem_biUnion.2 ⟨j, mem_univ _, hj⟩
  refine (Finset.card_le_card hsub).trans ?_
  rw [Fintype.card_piFinset]
  refine (Finset.prod_le_pow_card _ _ (r * J) fun i _ => ?_).trans (by rw [Finset.card_univ])
  refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun j _ => hb _).trans ?_)
  simp

/-- At most `(S^(c+1) 2^(cJ))^T (rJ)^n` demands can be served within `T` steps. -/
theorem card_servable_le [Nonempty Cell] {c J : ℕ} (hc : 0 < c) (init : Config Cell C)
    (hb : Bounded J init) {r : ℕ} (out : P → Fin r → Cell) (pk : K → P) (T : ℕ) :
    #(univ.filter fun a : K → C => Servable c J init out pk T a)
      ≤ (Fintype.card Cell ^ (c + 1) * 2 ^ (c * J)) ^ T * (r * J) ^ Fintype.card K := by
  have hsub : (univ.filter fun a : K → C => Servable c J init out pk T a) ⊆
      (univ.filter fun m : Config Cell C => Run c J init T m).biUnion
        (fun m => univ.filter fun a : K → C => Serves out pk m a) := by
    intro a ha
    obtain ⟨T', hT', m, hrun, hserve⟩ := (mem_filter.1 ha).2
    have hrun' : Run c J init T m := by
      have := hrun.pad hc hb (T - T')
      rwa [Nat.add_sub_cancel' hT'] at this
    exact mem_biUnion.2 ⟨m, mem_filter.2 ⟨mem_univ _, hrun'⟩,
      mem_filter.2 ⟨mem_univ _, hserve⟩⟩
  calc #(univ.filter fun a : K → C => Servable c J init out pk T a)
      ≤ ∑ m ∈ univ.filter (fun m : Config Cell C => Run c J init T m),
          #(univ.filter fun a : K → C => Serves out pk m a) :=
        (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _m ∈ univ.filter (fun m : Config Cell C => Run c J init T m),
          (r * J) ^ Fintype.card K :=
        Finset.sum_le_sum fun m hm =>
          card_served_le out pk J m ((mem_filter.1 hm).2.bounded hb)
    _ = #(univ.filter fun m : Config Cell C => Run c J init T m)
          * (r * J) ^ Fintype.card K := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (card_reach_le c J init hb T)

/-- **Model V lower bound, counting form (CL-4 (V)).**  Fixed demand-independent initial
memory `init`, `n = q M` keys.  If
`2 · (S^(c+1) 2^(cJ))^T · (rJ)^n · (n+1)^M ≤ M^n`
then at most half of the balanced demands can be served within `T` steps: a uniformly random
balanced demand needs more than `T` steps with probability at least `1/2`. -/
theorem modelV_lower_bound [Nonempty Cell] {c J : ℕ} (hc : 0 < c) (init : Config Cell C)
    (hb : Bounded J init) {r : ℕ} (out : P → Fin r → Cell) (pk : K → P) (q T : ℕ)
    (hK : Fintype.card K = q * Fintype.card C)
    (hT : 2 * (Fintype.card Cell ^ (c + 1) * 2 ^ (c * J)) ^ T * (r * J) ^ Fintype.card K
            * (Fintype.card K + 1) ^ Fintype.card C
          ≤ Fintype.card C ^ Fintype.card K) :
    2 * #((Bal K C q).filter fun a => Servable c J init out pk T a) ≤ #(Bal K C q) := by
  have h1 : #((Bal K C q).filter fun a => Servable c J init out pk T a)
      ≤ (Fintype.card Cell ^ (c + 1) * 2 ^ (c * J)) ^ T * (r * J) ^ Fintype.card K :=
    (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans
      (card_servable_le hc init hb out pk T)
  have h2 := balanced_count_lower (K := K) (C := C) q hK
  have hD : 0 < (Fintype.card K + 1) ^ Fintype.card C := Nat.pow_pos (Nat.succ_pos _)
  refine Nat.le_of_mul_le_mul_right ?_ hD
  calc 2 * #((Bal K C q).filter fun a => Servable c J init out pk T a)
        * (Fintype.card K + 1) ^ Fintype.card C
      ≤ 2 * ((Fintype.card Cell ^ (c + 1) * 2 ^ (c * J)) ^ T * (r * J) ^ Fintype.card K)
        * (Fintype.card K + 1) ^ Fintype.card C :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1)
    _ = 2 * (Fintype.card Cell ^ (c + 1) * 2 ^ (c * J)) ^ T * (r * J) ^ Fintype.card K
        * (Fintype.card K + 1) ^ Fintype.card C := by ring
    _ ≤ Fintype.card C ^ Fintype.card K := hT
    _ ≤ (Fintype.card K + 1) ^ Fintype.card C * #(Bal K C q) := h2
    _ = #(Bal K C q) * (Fintype.card K + 1) ^ Fintype.card C := Nat.mul_comm _ _

/-- **Randomized algorithms.**  `Ω` is a finite seed space.  For seed `ω` and demand `a` the
algorithm (which knows `a`) performs `time ω a` steps and ends in `fin ω a`.  Under the
hypothesis of `modelV_lower_bound`, at most half of all (seed, balanced demand) pairs succeed
within `T` steps. -/
theorem modelV_randomized [Nonempty Cell] {c J : ℕ} (hc : 0 < c) (init : Config Cell C)
    (hb : Bounded J init) {r : ℕ} (out : P → Fin r → Cell) (pk : K → P) (q T : ℕ)
    (hK : Fintype.card K = q * Fintype.card C)
    (hT : 2 * (Fintype.card Cell ^ (c + 1) * 2 ^ (c * J)) ^ T * (r * J) ^ Fintype.card K
            * (Fintype.card K + 1) ^ Fintype.card C
          ≤ Fintype.card C ^ Fintype.card K)
    {Ω : Type*} [Fintype Ω] (time : Ω → (K → C) → ℕ) (fin : Ω → (K → C) → Config Cell C)
    (hrun : ∀ ω a, Run c J init (time ω a) (fin ω a)) :
    2 * #(((univ : Finset Ω) ×ˢ Bal K C q).filter fun p =>
        time p.1 p.2 ≤ T ∧ Serves out pk (fin p.1 p.2) p.2)
      ≤ Fintype.card Ω * #(Bal K C q) := by
  have hsub : (((univ : Finset Ω) ×ˢ Bal K C q).filter fun p =>
        time p.1 p.2 ≤ T ∧ Serves out pk (fin p.1 p.2) p.2) ⊆
      (univ : Finset Ω) ×ˢ ((Bal K C q).filter fun a => Servable c J init out pk T a) := by
    intro p hp
    obtain ⟨hp1, hp2, hp3⟩ := mem_filter.1 hp
    exact Finset.mem_product.2 ⟨mem_univ _,
      mem_filter.2 ⟨(Finset.mem_product.1 hp1).2, time p.1 p.2, hp2, fin p.1 p.2,
        hrun p.1 p.2, hp3⟩⟩
  have h := modelV_lower_bound hc init hb out pk q T hK hT
  calc 2 * #(((univ : Finset Ω) ×ˢ Bal K C q).filter fun p =>
        time p.1 p.2 ≤ T ∧ Serves out pk (fin p.1 p.2) p.2)
      ≤ 2 * (Fintype.card Ω
          * #((Bal K C q).filter fun a => Servable c J init out pk T a)) := by
        refine Nat.mul_le_mul_left _ ((Finset.card_le_card hsub).trans ?_)
        rw [Finset.card_product, Finset.card_univ]
    _ = Fintype.card Ω
          * (2 * #((Bal K C q).filter fun a => Servable c J init out pk T a)) := by ring
    _ ≤ Fintype.card Ω * #(Bal K C q) := Nat.mul_le_mul_left _ h

end Model

/-! ## Part 4: the logarithmic form `T ≤ T*` -/

lemma real_core (s ρ ν m : ℝ) (hs : 0 < s) (hρ : 0 < ρ) (hν : 0 < ν) (hm : 0 < m)
    (c J T n M : ℕ)
    (h : (T : ℝ) * (((c : ℝ) + 1) * Real.logb 2 s + (c : ℝ) * (J : ℝ))
        ≤ (n : ℝ) * (Real.logb 2 m - Real.logb 2 ρ) - (M : ℝ) * Real.logb 2 ν - 1) :
    2 * (s ^ (c + 1) * 2 ^ (c * J)) ^ T * ρ ^ n * ν ^ M ≤ m ^ n := by
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have e : ∀ x : ℝ, Real.log x = Real.logb 2 x * Real.log 2 := fun x => by
    unfold Real.logb
    exact (div_mul_cancel₀ _ hL.ne').symm
  have a1 : (2 : ℝ) ≠ 0 := by norm_num
  have a5 : s ^ (c + 1) ≠ 0 := by positivity
  have a6 : (2 : ℝ) ^ (c * J) ≠ 0 := by positivity
  have a2 : (s ^ (c + 1) * 2 ^ (c * J)) ^ T ≠ 0 := by positivity
  have a3 : ρ ^ n ≠ 0 := by positivity
  have a4 : ν ^ M ≠ 0 := by positivity
  have hpos : 0 < 2 * (s ^ (c + 1) * 2 ^ (c * J)) ^ T * ρ ^ n * ν ^ M := by positivity
  have hposm : 0 < m ^ n := by positivity
  rw [← Real.log_le_log_iff hpos hposm]
  rw [Real.log_mul (mul_ne_zero (mul_ne_zero a1 a2) a3) a4,
    Real.log_mul (mul_ne_zero a1 a2) a3, Real.log_mul a1 a2]
  simp only [Real.log_pow]
  rw [Real.log_mul a5 a6]
  simp only [Real.log_pow]
  rw [e s, e ρ, e ν, e m]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right h hL.le]

/-- **`T ≤ T*` implies the counting hypothesis.**  With `S, M, rJ ≥ 1`:
if `T ((c+1) log2 S + cJ) ≤ n (log2 M − log2 (rJ)) − M log2 (n+1) − 1` then
`2 (S^(c+1) 2^(cJ))^T (rJ)^n (n+1)^M ≤ M^n`. -/
theorem Tstar_bridge (S c J T r n M : ℕ) (hS : 0 < S) (hrJ : 0 < r * J) (hM : 0 < M)
    (h : (T : ℝ) * (((c : ℝ) + 1) * Real.logb 2 (S : ℝ) + (c : ℝ) * (J : ℝ))
        ≤ (n : ℝ) * (Real.logb 2 (M : ℝ) - Real.logb 2 ((r * J : ℕ) : ℝ))
          - (M : ℝ) * Real.logb 2 ((n + 1 : ℕ) : ℝ) - 1) :
    2 * (S ^ (c + 1) * 2 ^ (c * J)) ^ T * (r * J) ^ n * (n + 1) ^ M ≤ M ^ n := by
  have := real_core (S : ℝ) ((r * J : ℕ) : ℝ) ((n + 1 : ℕ) : ℝ) (M : ℝ)
    (by exact_mod_cast hS) (by exact_mod_cast hrJ) (by exact_mod_cast Nat.succ_pos n)
    (by exact_mod_cast hM) c J T n M h
  exact_mod_cast this

/-- **Model V lower bound, CL-4 (V), logarithmic form.**  `S = #Cell`, `M = #C ≥ 1`,
`n = #K = q M`, `rJ ≥ 1`, `c ≥ 1`, initial memory fixed and bounded.  If
`T · ((c+1) log2 S + cJ) ≤ n (log2 M − log2 (rJ)) − M log2 (n+1) − 1`
(that is `T ≤ T*`), then at most half of the balanced demands are servable within `T`
steps. -/
theorem modelV_Tstar {Cell C K P : Type*} [Fintype Cell] [Fintype C] [Fintype K]
    [Nonempty Cell] {c J : ℕ} (hc : 0 < c) (init : Config Cell C)
    (hb : Bounded J init) {r : ℕ} (out : P → Fin r → Cell) (pk : K → P) (q T : ℕ)
    (hK : Fintype.card K = q * Fintype.card C) (hrJ : 0 < r * J)
    (hM : 0 < Fintype.card C)
    (h : (T : ℝ) * (((c : ℝ) + 1) * Real.logb 2 (Fintype.card Cell : ℝ) + (c : ℝ) * (J : ℝ))
        ≤ (Fintype.card K : ℝ)
            * (Real.logb 2 (Fintype.card C : ℝ) - Real.logb 2 ((r * J : ℕ) : ℝ))
          - (Fintype.card C : ℝ) * Real.logb 2 ((Fintype.card K + 1 : ℕ) : ℝ) - 1) :
    2 * #((Bal K C q).filter fun a => Servable c J init out pk T a) ≤ #(Bal K C q) :=
  modelV_lower_bound hc init hb out pk q T hK
    (Tstar_bridge (Fintype.card Cell) c J T r (Fintype.card K) (Fintype.card C)
      Fintype.card_pos hrJ hM h)

end

end V106

#print axioms V106.balanced_count_lower
#print axioms V106.card_servable_le
#print axioms V106.modelV_lower_bound
#print axioms V106.modelV_randomized
#print axioms V106.Tstar_bridge
#print axioms V106.modelV_Tstar
