# V106-RESPONSE-JOIN-AUDIT · v104-v105 survive an audit; the global response join splits into a cheap return and an open forward half

**Status** Audit complete; the join is not solved and not excluded. No new sorting bound. **Evidence** Six AI auditors, four referees, seven attack agents, 42 skeptic checks, toy-size oracles, four Lean files recompiled on the pinned toolchain. No human check.

**Corrections to V104 and V105** (the statements stand once these are added)
- (P6) is borrow-free only if delta_i >= o_i + mu on active lanes; a wrong candidate gap corrupts another lane. Define all control-table codes or add a packed range test.
- A skeleton coverage failure can be silent. The fallback contract needs memory safety on wrong gaps, a time cap and the final verifier before output.
- Request origins must be below 2^lambda, or use a wider origin field.
- (M3) alone gives O(nL), worse than V65.

**Claims** (each with its scope)
- Every fully charged join construction found costs about n mu L^3/2^L, linear only for mu = O(2^L/L^3), the known regime w >= log^2 n loglog n. Verified with fixes.
- Given a recorded routing, answers return to origin order in O(n L^2 (L + log mu)^2/2^L). Standard replay; conditional. Verified with fixes.
- Static coded memory with request words answered alone needs about (q/2) t/(cL) probes per level-t word for n^c cells; Omega(nL/c) in total. Cell-probe model; extends V105's literal pair-coverage bound. Verified; counting core in Lean.
- Indivisible-record counting gives only Omega(n) total under adaptivity with carried state. Verified with fixes.
- The join follows from packed sorting of log n-bit records without the log n term. No converse found.

**Not established** Any O(n) join for mu >> 2^L; any word-RAM lower bound; anything for arbitrary fixed inputs.

**Next question** Can n fresh mu-bit digits per round, in payload order, become a routing record at O(n/L) per round for mu >> 2^L, without paying the earlier address bits again?

**Read** [Status note](../../01_Research_Papers_and_Notes/theory_v106_claude_response_join/v106_status_note.md) · [Run report](../../01_Research_Papers_and_Notes/theory_v106_claude_response_join/v106_report.md) · [Codex handoff](../../00_READ_FIRST/RESPONSE_JOIN_AUDIT_HANDOFF_CLAUDE_2026-11-22.md) · [Lean files](../../02_Source_Code/lean_proofs/V106/) · [Structured verdicts](../../02_Source_Code/theory_v106_claude_response_join/workflow_result.json)
