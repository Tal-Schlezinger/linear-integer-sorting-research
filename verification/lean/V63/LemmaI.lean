/-
v63 lean_cushion (d): the deterministic core of Lemma I (lb_adaptive/note.md, Section 2):
for a fixed vector of path offsets, the map (band tuple, path fill words) -> range string is a
bijection.

Self-contained; core Lean 4 only. Checked with Lean 4.36.0-rc2.

Model.  omega(0) = 0, omega(s+1) = mu + 2 omega(s)  (so omega(s) = mu (2^s - 1), `om_closed`).
A unit of scale s+1 ("index s") with a path below it is described by
  * pi    = [o_{s+1}, ..., o_2]           path offsets, o_{u} ≤ omega(u-1)   (length s)
  * taus  = [g_{s+1}, ..., g_1]           band values, each a bit string of length mu
  * fills = [F_{s+1}, ..., F_2]           path fill words, F_u of length omega(u-1)
and its range string (most significant position first) is
  enc 0       []        [g]          []        = g
  enc (s+1) (o :: pi) (g :: taus) (F :: fills) = g ++ take o F ++ enc s pi taus fills ++ drop o F,
i.e. the band, then o fill bits above the child, then the child's range (omega(s+1) bits,
its top is mu + o below the parent's top, as in the generator), then the rest of the fill.

Proved (no `sorry`):
  enc_length : valid input  ==>  |enc| = omega(s+1)
  dec_enc    : valid input  ==>  dec (enc ..) = (taus, fills)
  enc_dec    : |z| = omega(s+1) and pi valid  ==>  enc (dec z) = z
  dec_valid  : |z| = omega(s+1) and pi valid  ==>  dec z is a valid input
So for every fixed valid pi, enc is a bijection from valid (taus, fills) onto
{0,1}^omega(s+1).
Second section (fixed full offset assignment O, a function of the path prefix):
  encO_length, decO_encO, encO_decO, decO_valid : the same bijection for every fixed O.  The probabilistic deduction (uniform in, uniform out; Pi independent of tau)
is in the note, and checked exhaustively in `lemmaI_check.py`.
-/

namespace Cushion.LemmaI

def om (mu : Nat) : Nat → Nat
  | 0 => 0
  | s + 1 => mu + 2 * om mu s

theorem om_closed (mu s : Nat) : om mu s = mu * (2 ^ s - 1) := by
  induction s with
  | zero => simp [om]
  | succ s ih =>
    simp only [om, ih]
    have h1 : 1 ≤ 2 ^ s := Nat.one_le_two_pow
    obtain ⟨t, ht⟩ : ∃ t, 2 ^ s = t + 1 := ⟨2 ^ s - 1, by omega⟩
    rw [Nat.pow_succ, ht]
    have : (t + 1) * 2 - 1 = 2 * t + 1 := by omega
    rw [this, show t + 1 - 1 = t by omega, Nat.mul_add, Nat.mul_one, Nat.mul_left_comm]
    omega

variable (mu : Nat)

def enc : Nat → List Nat → List (List Bool) → List (List Bool) → List Bool
  | 0, _, g :: _, _ => g
  | s + 1, o :: pi, g :: taus, F :: fills => g ++ F.take o ++ enc s pi taus fills ++ F.drop o
  | _, _, _, _ => []

def dec : Nat → List Nat → List Bool → List (List Bool) × List (List Bool)
  | 0, _, z => ([z], [])
  | s + 1, o :: pi, z =>
    let g := z.take mu
    let rest := z.drop mu
    let above := rest.take o
    let mid := (rest.drop o).take (om mu (s + 1))
    let below := (rest.drop o).drop (om mu (s + 1))
    let r := dec s pi mid
    (g :: r.1, (above ++ below) :: r.2)
  | _ + 1, [], _ => ([], [])

/-- Valid path offsets for a unit of index `s` (scale `s+1`). -/
def PiOK : Nat → List Nat → Prop
  | 0, pi => pi = []
  | s + 1, pi => ∃ o pi', pi = o :: pi' ∧ o ≤ om mu (s + 1) ∧ PiOK s pi'

/-- Valid inputs. -/
def Valid : Nat → List Nat → List (List Bool) → List (List Bool) → Prop
  | 0, pi, taus, fills => pi = [] ∧ fills = [] ∧ ∃ g, taus = [g] ∧ g.length = mu
  | s + 1, pi, taus, fills =>
    ∃ o pi' g taus' F fills', pi = o :: pi' ∧ taus = g :: taus' ∧ fills = F :: fills' ∧
      o ≤ om mu (s + 1) ∧ g.length = mu ∧ F.length = om mu (s + 1) ∧ Valid s pi' taus' fills'

theorem enc_length : ∀ s pi taus fills, Valid mu s pi taus fills →
    (enc s pi taus fills).length = om mu (s + 1) := by
  intro s
  induction s with
  | zero =>
    intro pi taus fills ⟨_, _, g, hg, hl⟩
    subst hg; simp [enc, om, hl]
  | succ s ih =>
    intro pi taus fills ⟨o, pi', g, taus', F, fills', hpi, htau, hF, ho, hg, hFl, hv⟩
    subst hpi htau hF
    simp only [enc, List.length_append, List.length_take, List.length_drop, ih _ _ _ hv, hg, hFl]
    simp only [om] at *
    omega

theorem dec_enc : ∀ s pi taus fills, Valid mu s pi taus fills →
    dec mu s pi (enc s pi taus fills) = (taus, fills) := by
  intro s
  induction s with
  | zero =>
    intro pi taus fills ⟨hp, hf, g, hg, _⟩
    subst hp hf hg; simp [enc, dec]
  | succ s ih =>
    intro pi taus fills hvalid
    have hlen := enc_length mu (s + 1) pi taus fills hvalid
    obtain ⟨o, pi', g, taus', F, fills', hpi, htau, hF, ho, hg, hFl, hv⟩ := hvalid
    subst hpi htau hF
    have hc := enc_length mu s pi' taus' fills' hv
    have hto : (F.take o).length = o := by simp [List.length_take]; omega
    simp only [enc, dec, List.append_assoc]
    have e1 : (g ++ (F.take o ++ (enc s pi' taus' fills' ++ F.drop o))).take mu = g := by
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have e2 : (g ++ (F.take o ++ (enc s pi' taus' fills' ++ F.drop o))).drop mu
        = F.take o ++ (enc s pi' taus' fills' ++ F.drop o) := by
      rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
        List.nil_append]
    rw [e1, e2]
    have e3 : (F.take o ++ (enc s pi' taus' fills' ++ F.drop o)).take o = F.take o := by
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have e4 : (F.take o ++ (enc s pi' taus' fills' ++ F.drop o)).drop o
        = enc s pi' taus' fills' ++ F.drop o := by
      rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
        List.nil_append]
    rw [e3, e4]
    have e5 : (enc s pi' taus' fills' ++ F.drop o).take (om mu (s + 1)) = enc s pi' taus' fills' := by
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have e6 : (enc s pi' taus' fills' ++ F.drop o).drop (om mu (s + 1)) = F.drop o := by
      rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
        List.nil_append]
    rw [e5, e6, ih _ _ _ hv, List.take_append_drop]

theorem enc_dec : ∀ s pi (z : List Bool), PiOK mu s pi → z.length = om mu (s + 1) →
    enc s pi (dec mu s pi z).1 (dec mu s pi z).2 = z := by
  intro s
  induction s with
  | zero =>
    intro pi z hp _
    simp [dec, enc]
  | succ s ih =>
    intro pi z hp hz
    obtain ⟨o, pi', hpi, ho, hp'⟩ := hp
    subst hpi
    simp only [om] at hz ho
    simp only [dec, enc]
    have hmid : (((z.drop mu).drop o).take (om mu (s + 1))).length = om mu (s + 1) := by
      simp [List.length_take, List.length_drop, om]; omega
    rw [ih _ _ hp' hmid]
    have ha : ((z.drop mu).take o).length = o := by
      simp [List.length_take, List.length_drop]; omega
    have e1 : ∀ B : List Bool, ((z.drop mu).take o ++ B).take o = (z.drop mu).take o := by
      intro B
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have e2 : ∀ B : List Bool, ((z.drop mu).take o ++ B).drop o = B := by
      intro B
      rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
        List.nil_append]
    rw [e1, e2]
    simp only [List.append_assoc, List.take_append_drop]

theorem dec_valid : ∀ s pi (z : List Bool), PiOK mu s pi → z.length = om mu (s + 1) →
    Valid mu s pi (dec mu s pi z).1 (dec mu s pi z).2 := by
  intro s
  induction s with
  | zero =>
    intro pi z hp hz
    simp only [PiOK] at hp
    subst hp
    simp only [om] at hz
    exact ⟨rfl, rfl, z, rfl, by omega⟩
  | succ s ih =>
    intro pi z hp hz
    obtain ⟨o, pi', hpi, ho, hp'⟩ := hp
    subst hpi
    have hz' := hz
    simp only [om] at hz' ho
    have hmid : (((z.drop mu).drop o).take (om mu (s + 1))).length = om mu (s + 1) := by
      simp [List.length_take, List.length_drop, om]; omega
    refine ⟨o, pi', z.take mu, (dec mu s pi' (((z.drop mu).drop o).take (om mu (s + 1)))).1,
      (z.drop mu).take o ++ ((z.drop mu).drop o).drop (om mu (s + 1)),
      (dec mu s pi' (((z.drop mu).drop o).take (om mu (s + 1)))).2,
      rfl, rfl, rfl, ?_, ?_, ?_, ih _ _ hp' hmid⟩
    · simp only [om]; omega
    · simp [List.length_take]; omega
    · simp [List.length_take, List.length_drop, om]; omega

/-! ## Fixed full offset assignment O

Here the offsets are a *function* `O` of the path prefix: the offset under leaf `g` of the unit
reached by the band values `pre` is `O (pre ++ [g])`.  This is a fixed instance of all offsets
in the subtree.  For every such `O`, the map (band tuple, path fill words) -> range string is a
bijection onto `{0,1}^omega(s+1)`: the top band is read first, it fixes the offset, and so on
down the path. -/

def encO (O : List (List Bool) → Nat) :
    Nat → List (List Bool) → List (List Bool) → List (List Bool) → List Bool
  | 0, _, g :: _, _ => g
  | s + 1, pre, g :: taus, F :: fills =>
    g ++ F.take (O (pre ++ [g])) ++ encO O s (pre ++ [g]) taus fills ++ F.drop (O (pre ++ [g]))
  | _, _, _, _ => []

def decO (O : List (List Bool) → Nat) :
    Nat → List (List Bool) → List Bool → List (List Bool) × List (List Bool)
  | 0, _, z => ([z], [])
  | s + 1, pre, z =>
    ((z.take mu) :: (decO O s (pre ++ [z.take mu])
        ((((z.drop mu).drop (O (pre ++ [z.take mu]))).take (om mu (s + 1))))).1,
     ((z.drop mu).take (O (pre ++ [z.take mu])) ++
        ((z.drop mu).drop (O (pre ++ [z.take mu]))).drop (om mu (s + 1))) ::
       (decO O s (pre ++ [z.take mu])
        ((((z.drop mu).drop (O (pre ++ [z.take mu]))).take (om mu (s + 1))))).2)

/-- All offsets in the subtree below prefix `pre` (index `s`) are in range. -/
def OOK (O : List (List Bool) → Nat) : Nat → List (List Bool) → Prop
  | 0, _ => True
  | s + 1, pre => ∀ g : List Bool, g.length = mu →
      O (pre ++ [g]) ≤ om mu (s + 1) ∧ OOK O s (pre ++ [g])

def ValidO : Nat → List (List Bool) → List (List Bool) → Prop
  | 0, taus, fills => fills = [] ∧ ∃ g, taus = [g] ∧ g.length = mu
  | s + 1, taus, fills => ∃ g taus' F fills', taus = g :: taus' ∧ fills = F :: fills' ∧
      g.length = mu ∧ F.length = om mu (s + 1) ∧ ValidO s taus' fills'

theorem encO_length (O : List (List Bool) → Nat) : ∀ s pre taus fills,
    OOK mu O s pre → ValidO mu s taus fills → (encO O s pre taus fills).length = om mu (s + 1) := by
  intro s
  induction s with
  | zero =>
    intro pre taus fills _ ⟨_, g, hg, hl⟩
    subst hg; simp [encO, om, hl]
  | succ s ih =>
    intro pre taus fills hO ⟨g, taus', F, fills', htau, hF, hg, hFl, hv⟩
    subst htau hF
    have ho := (hO g hg).1
    simp only [encO, List.length_append, List.length_take, List.length_drop,
      ih _ _ _ (hO g hg).2 hv, hg, hFl]
    simp only [om] at *
    omega

theorem decO_encO (O : List (List Bool) → Nat) : ∀ s pre taus fills,
    OOK mu O s pre → ValidO mu s taus fills → decO mu O s pre (encO O s pre taus fills) = (taus, fills) := by
  intro s
  induction s with
  | zero =>
    intro pre taus fills _ ⟨hf, g, hg, _⟩
    subst hf hg; simp [encO, decO]
  | succ s ih =>
    intro pre taus fills hO hvalid
    obtain ⟨g, taus', F, fills', htau, hF, hg, hFl, hv⟩ := hvalid
    subst htau hF
    have ho := (hO g hg).1
    have hc := encO_length mu O s (pre ++ [g]) taus' fills' (hO g hg).2 hv
    simp only [encO, decO, List.append_assoc]
    have e1 : ∀ T : List Bool, (g ++ T).take mu = g := by
      intro T; rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have e2 : ∀ T : List Bool, (g ++ T).drop mu = T := by
      intro T; rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
        List.nil_append]
    rw [e1, e2]
    generalize hgo : O (pre ++ [g]) = o at ho
    have hto : (F.take o).length = o := by simp [List.length_take]; omega
    have e3 : (F.take o ++ (encO O s (pre ++ [g]) taus' fills' ++ F.drop o)).take o = F.take o := by
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have e4 : (F.take o ++ (encO O s (pre ++ [g]) taus' fills' ++ F.drop o)).drop o
        = encO O s (pre ++ [g]) taus' fills' ++ F.drop o := by
      rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
        List.nil_append]
    rw [e3, e4]
    have e5 : (encO O s (pre ++ [g]) taus' fills' ++ F.drop o).take (om mu (s + 1))
        = encO O s (pre ++ [g]) taus' fills' := by
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have e6 : (encO O s (pre ++ [g]) taus' fills' ++ F.drop o).drop (om mu (s + 1)) = F.drop o := by
      rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
        List.nil_append]
    rw [e5, e6, ih _ _ _ (hO g hg).2 hv, List.take_append_drop]

theorem encO_decO (O : List (List Bool) → Nat) : ∀ s pre (z : List Bool),
    OOK mu O s pre → z.length = om mu (s + 1) →
    encO O s pre (decO mu O s pre z).1 (decO mu O s pre z).2 = z := by
  intro s
  induction s with
  | zero =>
    intro pre z _ _
    simp [decO, encO]
  | succ s ih =>
    intro pre z hO hz
    have hgl : (z.take mu).length = mu := by
      simp only [om] at hz; simp [List.length_take]; omega
    have ho := (hO _ hgl).1
    simp only [decO, encO]
    generalize hgo : O (pre ++ [z.take mu]) = o at ho
    simp only [om] at hz ho
    have hmid : (((z.drop mu).drop o).take (om mu (s + 1))).length = om mu (s + 1) := by
      simp [List.length_take, List.length_drop, om]; omega
    rw [ih _ _ (hO _ hgl).2 hmid]
    have ha : ((z.drop mu).take o).length = o := by
      simp [List.length_take, List.length_drop]; omega
    have e1 : ∀ B : List Bool, ((z.drop mu).take o ++ B).take o = (z.drop mu).take o := by
      intro B
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have e2 : ∀ B : List Bool, ((z.drop mu).take o ++ B).drop o = B := by
      intro B
      rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
        List.nil_append]
    rw [e1, e2]
    simp only [List.append_assoc, List.take_append_drop]

theorem decO_valid (O : List (List Bool) → Nat) : ∀ s pre (z : List Bool),
    OOK mu O s pre → z.length = om mu (s + 1) →
    ValidO mu s (decO mu O s pre z).1 (decO mu O s pre z).2 := by
  intro s
  induction s with
  | zero =>
    intro pre z _ hz
    simp only [om] at hz
    exact ⟨rfl, z, rfl, by omega⟩
  | succ s ih =>
    intro pre z hO hz
    have hgl : (z.take mu).length = mu := by
      simp only [om] at hz; simp [List.length_take]; omega
    have ho := (hO _ hgl).1
    have hmid : (((z.drop mu).drop (O (pre ++ [z.take mu]))).take (om mu (s + 1))).length
        = om mu (s + 1) := by
      simp only [om] at hz ho; simp [List.length_take, List.length_drop, om]; omega
    refine ⟨z.take mu, _, _, _, rfl, rfl, hgl, ?_, ih _ _ (hO _ hgl).2 hmid⟩
    simp only [om] at hz ho
    simp [List.length_take, List.length_drop, om]; omega

end Cushion.LemmaI

#print axioms Cushion.LemmaI.dec_enc
#print axioms Cushion.LemmaI.enc_dec
#print axioms Cushion.LemmaI.dec_valid
#print axioms Cushion.LemmaI.om_closed
-- mu = 1, scale 2: band [1], offset 1, fill [0], child band [1]  ->  1 0 1   (band, fill above, child)
#eval Cushion.LemmaI.enc 1 [1] [[true], [true]] [[false]]
#eval Cushion.LemmaI.dec 1 1 [1] [true, false, true]
#print axioms Cushion.LemmaI.decO_encO
#print axioms Cushion.LemmaI.encO_decO
#print axioms Cushion.LemmaI.decO_valid
