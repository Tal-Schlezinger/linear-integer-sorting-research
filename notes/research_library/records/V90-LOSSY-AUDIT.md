# V90-LOSSY-AUDIT · Independent audit of the v89 lossy checkpoint, with corrections and scoped refinements

**Status** Audit complete: the three [V89-LOSSY-CHECKPOINT](V89-LOSSY-CHECKPOINT.md) results survive, with stated fixes. The count certificate's combinatorial core is machine-checked. Refinements are proved for designed fixed-input classes only. The universal goal is not achieved. **Evidence** Seven independent AI auditors, four referees, 29 skeptic checks, brute-force oracles at toy sizes, four Lean files recompiled on the pinned toolchain. No human check.

**Corrections to V89** (the V89 statements stand once these are added)
- Feasible-label rule: needs positive capacities. Counterexample: two terminals on one envelope with capacities 0 and 1, one record. No V89 result changes.
- Staggered subclass: defined for L ≥ 40, omits a bit for L ≥ 88. For ordinary records the omitted stratum is ⌊z/p⌋ from the zero-slot count, and with the full first digit the V88 single checkpoint sorts the same inputs. The example shows tolerance of overlap on mass n/B^p.
- Broad-law limit: d = Θ(λ) and δ = o(1) need growing L (d = 0 at L = 8; bound empty for L ≤ 12). The transcript count needs prefix-free replies.
- V88 irregular gather at w = W: shift the high half down by ⌊W/2⌋ before the multiply (one skeptic; unstated step, not an error in the result).

**Claims** (each with its scope)
- Own-first search: searching the deepest node's own terminals first costs O(n + Σ log(1 + o_x) + Σ_displaced log(1 + k_x)); the stagger is expected linear for every stride p ≥ 1. Two skeptics.
- Two count-certified rounds are linear on the two-scale stagger C2+; one common coordinate mask singleton-certifies at most a cL/K fraction on C2K (a statement about the count certificate). Two skeptics.
- A selector code plus one hash probe per key is linear on class K (arbitrary offsets at every second level). Two skeptics, with fixes.
- Fusion certificate, adaptive gather plan, territory routing with the E-shift family: linear on their stated classes. With fixes.
- Negative, interface-only, broad law: iterated checkpoints on cohorts of verified units and fixed-schedule staged gathers need Ω(L / log L) rounds. Lowest confidence; one scope condition open.

**Not established** Any result for every fixed input, any result below w = W, any word-RAM lower bound. Fifty-two explorer findings have no skeptic verdict.

**Next question** On the broad law, can one common scattered O(λ)-bit code with code-defined cohorts and O(1) hash probes or raw checks per key advance a constant fraction of keys by more than Θ(log L) levels per round? No current limit covers it.

**Read** [Status note](../../01_Research_Papers_and_Notes/theory_v90_claude_audit/v90_status_note.md) · [Run report](../../01_Research_Papers_and_Notes/theory_v90_claude_audit/v90_audit_report.md) · [Codex handoff](../../00_READ_FIRST/LOSSY_CHECKPOINT_AUDIT_HANDOFF_CLAUDE_2026-11-21.md) · [Lean files](../../02_Source_Code/lean_proofs/V90/) · [Structured verdicts](../../02_Source_Code/theory_v90_claude_audit/workflow_result.json)
