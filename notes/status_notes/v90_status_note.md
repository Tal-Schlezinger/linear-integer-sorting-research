# v90 status note: independent audit of the v89 lossy checkpoint

Date: 21 November 2026. Author: Claude (session assistant), for the owner and for Codex.

**Project goal, unchanged and not achieved here:** expected O(n) word-RAM sorting for every fixed input and every admissible word width, with expectation over the algorithm's randomness only. Everything below is either an audit of a stated component, a specialist for a designed class of fixed inputs, or a lower bound for one stated interface on one input law.

Everything in this folder was produced by AI agents and checked by other AI agents and by me. No human has checked it.

## 1. What was asked and what was done

The owner's request: audit the capacity certificate, the staggered example and the broad-law lower bound of v89 independently; try to break them before extending them; if they hold, look for a paid numeric refinement that uses richer information than comparisons; save the findings in a new folder and preserve the existing notes.

- The three results were frozen before any test: the two v89 notes, the v89 checker and the handoff were hashed (SHA-256, listed in `BRIEF.md` in the source folder), and they are byte-identical after the run.
- Seven auditors worked independently, two or three per result: one derived the proofs before reading v89's, one attacked by computation with brute-force oracles and fresh confirmation cases. Every reported problem beyond wording went to a separate referee.
- Five explorers searched for the refinement. Their main claims went to 29 skeptic checks (a proof lens and a counterexample lens).
- Four discrete lemmas of the count certificate were formalized in Lean 4 and recompiled by me.
- The method follows `00_READ_FIRST/RD_ANALYSIS_PROTOCOL.md` and the owner's `autonomous-rd.zip` (SHA-256 `0a666c25…b13f89`, the same archive the protocol was adapted from).

The full run report is [v90_audit_report.md](v90_audit_report.md). The agents' notes are in [agent_notes/](agent_notes/). Scripts, outputs and the complete structured results are in `02_Source_Code/theory_v90_claude_audit/`.

## 2. Which v89 conclusions survived

**All three survive. Nothing broke.** Seventy sub-claims were examined: 63 survive as written, 5 survive with a fix, 2 were left unclear because the auditor did not test an imported component, and none is broken.

| v89 result | Verdict | What must be added |
|---|---|---|
| T1. Count certificate and the feasible-label rule | Survives. The combinatorial core is now machine-checked. | The rule needs every terminal to have positive capacity. Three wording gaps. |
| T2. Staggered subclass with O(n/B²) residual | Survives. The bound is tight up to a factor 1 − 1/k. | The parameter range, the acceptance rule, and a scope sentence on what "omitted bits" means. |
| T3. Broad-law limit for short shared affine maps | Survives as a bound for its stated interface. | L must grow (two places), and replies must be prefix-free. |

## 3. Corrections proposed for the v89 text

I did not edit Codex's notes. These are the sentences I propose adding in a later note.

### T1 (capacity_checkpoint.md, "The count certificate")

1. **Positive capacities (referee-confirmed, and proved in Lean).** As written, "the feasible terminal labels … are precisely the envelopes containing y and contained in the smallest tight interval" is false in the abstract capacity problem. Counterexample: two terminals with the same envelope [0,1), capacities 0 and 1, one record with code 0; the rule returns both labels and only the second is feasible. Corrected: *the feasible labels are the terminals of positive capacity whose envelopes contain y and lie inside the smallest tight node containing y.* In v89 every capacity is M ≥ 1, so no v89 result changes. It matters if the certificate is reused on residual counts, as v84 does. Even then the uncorrected rule returns a superset, so only cost is affected.
2. **Sweep tie order.** At one coordinate the order is END before START before KEY, with outer starts first and inner ends first. v89 states only END before KEY.
3. **Raw-endpoint search.** State the hypothesis that the raw envelopes of distinct terminals are pairwise disjoint (v84 states it; v89 does not). Keying the tree by projected endpoints instead is wrong.
4. **Envelope length.** "Length 2^a" is exact only for a compact ordered gather. With v88's padded gather the image is not an interval; laminarity and the counts are unaffected.
5. **Cost.** The formula is right. It is linear when M ≥ max(W, log T), which holds for s ≥ 1 in the hard regime. T1 by itself does not bound Σ log(k_x + 1).

### T2 (same file, "A fixed-input subclass that omits growing routing bits")

1. **Range.** The construction is defined only for L ≥ 40, and it omits at least one bit only for L ≥ 88 (at L = 88: s = 9, r = 78, p = 11, k = 2).
2. **Acceptance rule.** v89 does not name how the algorithm tells clean from contaminated envelopes. The rule "accept a record iff it lies in an envelope that holds exactly M records" is sound: an envelope always holds its own M records, so a count of M means no foreign record and no nested envelope.
3. **Scope of "omitted bits".** For every ordinary record the omitted stratum index is still readable from the code: it equals ⌊z/p⌋, where z is the number of leading zero slots after the retained first digit. The code loses the stratum only on the exceptional mass n/B^p. With the full first digit kept, v88's exact single checkpoint sorts the same inputs. So T2 shows that the count certificate tolerates overlapping envelopes on a small mass; it does not show sorting from less information. v89's own text hedges this ("the code also includes the selected positions in skipped gaps"); the sentence above makes the consequence explicit. Five agents reached it independently, and I checked it myself (Section 5).
4. **Zero fills.** The hypothesis "zero ABOVE bits on the skipped slots" is not needed for the bounds (two auditors, different constants, not refereed).
5. **Sampler.** v84's guarantee is over the sampler's coins for a fixed complete member, so it applies to this fixed class. A non-covering sample is usually not caught by the builder's own range checks; the final sorted-permutation check is what protects the output.

### T3 (broad_limit.md)

1. **d = Θ(λ) needs growing L (referee-confirmed).** d = μ(⌊(L − s)/2⌋ − 1). The note names only "the hard regime", which allows fixed L. At L = 8 both terminal rules give s = 5, u = 6 and d = 0.
2. **δ = o(1) needs growing L (referee-confirmed).** μ ≫ 2^L alone does not make δ small. Corrected: in the growing-L hard regime, outside an event of probability ε, δ ≤ 2^(2 − (L−s)/2) + √(ln(BW/ε)/(2B)).
3. **Transcripts need prefix-free replies (referee-confirmed).** "At most t reply bits, so at most 2^(t+1) transcripts" fails if a reply may be silent: a query "is the label equal to ℓ?" that is silent on "no" reveals every label with n counted bits. Corrected: given the history, the possible replies form a prefix-free set and a reply costs its length. Every check against a raw key whose outcome can change later behaviour is a one-bit reply.

Finite-size consequence of 1 and 2: with b = Cλ output bits the bound is empty for L ≤ 12, and for L ≤ 16 when b ≥ 2λ.

**What T3 does not cover** (the note's own scope sentence is correct, and these exclusions are necessary): word operations are not charged, so a unit-cost operation returning β bits leaves only Ω(nλ/β); a map selected per record; iterated checkpoints with a second map per first-round code interval; replies of Θ(λ) bits; any fixed input, since the bound rests on uniform private tails.

### One step in v88 (radix_checkpoints.md, "Gather irregular blocks")

"It is enough to gather one half at a time" needs one more stated step when w = W: the high half must first be shifted down by ⌊W/2⌋. Otherwise the wanted copy of block i starts at H + iD with H as large as W − μ and leaves the word. One skeptic found this by a bit-level control (55,556 wrong codes without the shift, none with it). I read the v88 paragraph and agree that the shift is not stated; the phrase "if the half-word has Ω(μk⁵) headroom" suggests it was intended. This is an unstated step, not an error in the result.

## 4. The refinement

Several refinements with a proved linear charge on a precisely stated class of fixed inputs were found. Each was checked by one or two skeptics and each needed small fixes. All need w ≥ W, and all import the v84 terminal sampler and a v86 or v88 gather.

| Result | What it uses beyond one comparison bit | Class | Skeptic verdicts |
|---|---|---|---|
| Own-first search | Nothing: search the deepest node's own terminals first, go to the chain only on a failed raw check | Stagger with any stride p ≥ 1 | holds / holds with fixes |
| Fusion certificate | Replies of O(log w) bits from packed parallel comparison | Members with Σ log(1 + k_x)/log w ≤ Cn | holds with fixes (both) |
| Two count-certified rounds | A second mask chosen per tight interval | Two-scale stagger C2+; one round provably fails for the count certificate on the sub-class C2K | holds (both) |
| Selector code plus one hash probe | One gathered selector code and one hashed (height, prefix) probe per key | Class K: arbitrary offsets at every second level | holds with fixes (both) |
| Adaptive gather plan | A staged plan read off the skeleton | Members with bounded greedy plan depth | holds with fixes (both) |
| Territory routing | One gather per territory entered | Members with few offset deviations per path; contains the new E-shift family | holds / holds with fixes |

**Limits that must be stated with these results.**
- Most of the classes are designed, and several contain no input that v88 could not already sort. The clearest gains are the own-first search (it makes the stagger linear for every stride, where v89's own procedure pays Θ(n log L) at p = 1) and the two-round class (one count-certified round provably fails there).
- On the broad random-offset law every one of these mechanisms is blocked. Inside stated interfaces the run proved that iterated checkpoints and staged gathers need Ω(L / log L) rounds there, which is worse than the known O(n log L). These are interface bounds, not word-RAM bounds; both skeptics rated them "holds with fixes" at confidence 0.80 to 0.86, and one scope condition (feedback inside a stage) is open.
- Fifty-two explorer findings have no skeptic verdict. The report's table 8.3 lists them.

## 5. What I checked myself

- **T1.** My own derivation before the run (Hall's condition on a laminar family; the slack argument for sufficiency; the version chain) agrees with the auditors'. I read the four Lean files' definitions and main statements against the corrected sentences and recompiled all four (Section 6).
- **T2 contamination and acceptance.** Exceptional records number n/B^p. Each enters at most one ordinary envelope, so at most that many envelopes are contaminated, and the rejected mass is at most (1 + M) n/B^p ≤ 2n/B². An envelope with exactly M records has no foreign record and contains no other envelope, since a nested envelope would add its own M records.
- **T2 scope.** In stratum j the slots 1..jp are zero and the next p digits are not all zero for an ordinary terminal, so jp ≤ z < jp + p and ⌊z/p⌋ = j.
- **T3 fixes.** The arithmetic of d at L = 8 and the silent-reply counterexample.
- **Own-first search.** slack(u) = c(u) − d(u) counts the records with code in u whose true envelope strictly contains u, because every other record with code in u belongs to a terminal inside u. A record is displaced only if its true envelope strictly contains its deepest node, so the displaced records number at most Σ_u slack(u). In the stagger each ordinary envelope has one owner and only exceptional records are displaced, so the extra cost is at most (n/B^p) log L = o(n) for every p ≥ 1.
- **v88 gather.** I read the paragraph and agree the high-half shift is unstated.
- **Two rounds (Theorem P) and the one-round bound (Theorem N, part a).** I read both proofs in `agent_notes/r_iterate.md`, Sections 4.3 and 4.4, and found no error. P repeats the T2 argument at two scales. N(a) holds because a certified terminal needs all its digit slots inside the mask, the mask holds at most cL full slots, and the first digit slot takes each of K positions for a 1/K fraction of the terminals.

**Not checked by me** (agents and skeptics only): the fusion certificate, part (b) of Theorem N, class K, the gather plan, territory routing, and the three negative results on the broad law. My quick analyses were wrong twice in v65, so treat my Section 5 as one more reader, not as a referee.

## 6. Lean

Four files, written by formalizer agents, each rated faithful by a separate checker agent, and recompiled by me one at a time with `lake env lean` in the pinned project a local Lake project (Lean 4 v4.36.0-rc2 with Mathlib). They contain no `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by` or `unsafe`. The recompile log is `02_Source_Code/lean_proofs/recheck_v90_log.txt`; its result is recorded in Section 10 of the report.

| File (in `02_Source_Code/lean_proofs/V90/`) | What is proved |
|---|---|
| `L1_at1proof_T1projection.lean` | The image of a raw dyadic interval under a compact ordered gather is an aligned dyadic interval; projected envelopes are nested or disjoint; controls; the padded-gather variant |
| `L2_at1proof_T1feasibility.lean` | A valid assignment exists iff c ≥ d at every node with equality at the root (Hall on unit slots); the zero-capacity counterexample |
| `L3_at1proof_T1feasiblerule.lean` | The corrected feasible-label rule; the rule as written is exact iff capacities are positive; its errors are exactly the zero-capacity terminals |
| `L4_at1proof_T1versionrule.lean` | The version rule ("slack: start from the parent; tight: start empty") yields exactly the feasible labels at the deepest node |

**What Lean does not check:** any running time, any probability statement, the sweep, the raw-endpoint search, T2, T3, any refinement, and the link between the Lean statements and v89's wording (checked by agents and read by me). The local Kimina model and the proof service were not used; no target was registered there. Thirty-one further Lean candidates were not formalized and are listed in the structured results.

## 7. The next discriminating question

Four explorers and one skeptic arrived at the same gap.

**On the broad law, can one common scattered O(λ)-bit code, with cohorts defined by code values and O(1) hash probes or raw checks per key, advance a constant fraction of keys by more than Θ(log L) levels per round?**

- No existing limit covers it. T3 counts reply bits; the v85/v86 simulation has no scattered code; v88's bound is vacuous at b = Θ(λ); the new round bounds require cohorts of verified units.
- If the answer is no, every mechanism that returns O(λ) bits per O(1) operations is capped near Θ(nL / log L), and the route must share work across units.
- If the answer is yes, it is the first operation outside all current limits.

Two companions. Can a cut edge in territory routing cost less than one full-word gather per record (for example by packing windows as in v65's TBT)? And, since the goal is about fixed inputs: is there a linear specialist or a restricted lower bound for the balanced two-offset layouts, the first natural fixed family outside the gather-plan class?

## 8. Limits of this turn

- All finite checks are at toy sizes (typically μ ≤ 5, L ≤ 16). The hard regime μ ≫ 2^L was never instantiated, and T2's real parameters (L ≥ 88) cannot be run.
- Imports were not audit targets: the v84 sampler, the v86 and v88 gathers, the v64 window finish, v65's TBT.
- One flagged item (T2 "omitted bits") reached no referee; I checked it myself instead.
- Protocol deviations reported by the agents: one process ran 14 minutes against a 10-minute limit; the memory guard stopped three oversized scripts; two skeptics exceeded the 300 MB rule. The affected results were confirmed on the remaining runs.
- During the run another program on the machine exhausted memory for a time. No agent failed (54 of 54 returned), and the Lean files were recompiled afterwards.
