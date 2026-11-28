# v106 status note: audit of v104-v105 and the global response join

22 November 2026. Author: Claude (session assistant), for the owner and for Codex.

**Project goal, unchanged and not achieved here:** expected O(n) word-RAM sorting for every fixed input and every admissible word width, with expectation over the algorithm's randomness only. This turn gives **no new sorting bound**. The v65 complete-family frontier O(n log L) is unchanged. Everything below is an audit, a component result or a restricted-model bound.

All of it was produced and checked by AI agents and read by me. No human has checked it.

Full run report: [v106_report.md](v106_report.md). Agent notes: [agent_notes/](agent_notes/). Scripts, outputs and all structured verdicts: `02_Source_Code/theory_v106_claude_response_join/`.

Notation: B = 2^mu, n = B^L, lambda = mu L, W = mu(2^L - 1), w = W; q = Theta(2^L/L) request records per word; h = ceil(log2(W+1)). The regime that matters is mu >> 2^L. For mu up to about 2^L/L^3 the word is at least log^2 n loglog n bits, where linear sorting is already known.

## 1. What was done

- Codex's v104-v105 notes, checkers and handoff were hashed before the run and are byte-identical after it.
- Six independent auditors took the reduction apart (inactive masks, payload phases, setup budgets, metadata pages, the v105 bridge, layout limits). Four reported problems went to referees.
- Seven researchers attacked the one question from both sides; 21 of their claims were each checked by two skeptics.
- Four lemmas were formalized in Lean and recompiled by me.

## 2. Audit: the reduction holds

Of 71 sub-claims, 40 hold as written, 28 hold with a fix, 3 are unclear (two imported from v65 and not re-derived, one open remark), none is broken. No stated bound changes. Three fixes matter; referees confirmed all three.

1. **The packed subtraction (P6) needs true gaps.** It is borrow-free only if every active lane has delta_i >= o_i + mu. That holds for the true gaps. The gaps come from a candidate skeleton that is verified only at the end, and a wrong gap borrows into another active lane (b = 4, mu = 2, delta = [3,5], gaps [4,0]). Fix: define every control-table code, or add an O(1) packed range test, and rely on the final order check.
2. **A skeleton coverage failure can be silent.** A sample can pass every structural check and still give a wrong skeleton (272 of 586 uncovered trials for the auditor, 210 of 400 for the referee). The failure event is priced only if (a) the packed machinery is memory-safe on wrong in-range gaps, (b) there is a deterministic time cap, and (c) the final verifier runs before any output. v104 asserts (a); no driver demonstrates it.
3. **Request origins must be below 2^lambda,** that is at most n request slots per round, dummy slots included. Otherwise the in-word sorting network misorders (lambda = 3, origins 9, 2, 7, 3). It holds in the complete family; a wider origin field removes the hypothesis at a constant factor.

Smaller fixes (order of masking and shifting, one omitted O(1) dilation step in three places, the scope of the frozen checkers, constants) are listed per target in the report, Section 2.

**What the reduction is.** A correct conditional component: payload maintenance and all local metadata work cost O(n) *provided* each packet receives its K gaps packed in O(1) words per level. That supply is the response join. By itself (M3) gives only O(nL), which is worse than v65.

## 3. The one question: the answer

> Can locally sorted packed requests be joined to the E = O(n/B) descriptors and returned to origin order in expected O(n) total over at most L adaptive rounds, with payloads resident?

**Not by anything found, in the regime that matters; and no proof that it is impossible.**

- **Every complete, fully charged construction costs about n mu L^3 / 2^L in total.** That is O(n) only for mu = O(2^L/L^3), the regime where linear sorting is already known. Three agents claimed that nesting or tagless bit planes improve this threshold; the skeptics rejected it. The threshold is unchanged.
- **The return half is cheap.** Given a recorded routing (stored partition masks or merge source bits), the h-bit answers come back to origin order without origin tags in O(n L^2 (L + log mu)^2 / 2^L) total. That is O(n) when log2 mu is at most about 2^(L/2)/L, which includes part of mu >> 2^L, for L above about 18 to 28 depending on the constant. Four agents found this independently. It is a standard technique (backward replay of a recorded partition) and it is conditional on the routing record.
- **The forward half is the whole open problem.** Each round, n fresh mu-bit digits sit in payload order. Turning them into a routing record at O(n/L) per round, without paying for the t mu earlier address bits again, is unpaid in every construction.
- **The join in address order is free,** and static tuple tables handle the first sqrt(L) rounds in about 2n total (the latter unverified).

**Restricted-model lower bounds** (none is a word-RAM bound):
- **Static coded memory, verified and now in Lean.** If each request word is answered alone against memory that does not depend on the current requests, any coding into n^c cells needs about (q/2) t/(cL) probes per level-t request word, so Omega(nL/c) over the run. This extends Codex's literal pair-coverage result to arbitrary static codes with adaptive probes. It is tight.
- **Indivisible records.** Counting gives only Omega(n) in total when state is carried across rounds, which equals the budget. Omega(nL) holds only under extra hypotheses (each round starts from digit-independent cells). With all digits known in advance, O(n) total is achievable in that model, so a proof must use adaptivity.
- **Nothing covers** algorithms that split records into bits, combine them arithmetically or hash them, or request-dependent memory shared across request words.

**Is it a known open problem?** One direction only. The join would follow from packed sorting of log n-bit records without the log n term, which is the known open core of linear-time sorting. No reduction in the other direction was found, so the join may be easier. One agent notes (unverified) that the join plus v104 is equivalent to linear sorting of the complete family, so it restates the family problem and is not an easier piece of it.

## 4. Corrections to my own first pass

The brief gave the agents my expectations, marked unverified. Two were wrong.
- "A permuting bound gives Omega(n) per round, Omega(nL) total in the indivisible-record model": **false as stated.** Counting gives Omega(n) total.
- "A two-way reduction to packed sorting": only one direction holds.

Confirmed: the sort-based construction and its regime, and the static coded bound (which I proposed and the agents made rigorous for adaptive probes).

## 5. What I checked myself

- The arithmetic of (J1), (J2), (R1), (R2), the algebra of (C2) and the (P6) counterexample, before the run.
- The cost form of the return half (words of packed answers times replay levels times in-word cost) and of the forward half (digit words times earlier mask levels); both reproduce the report's expressions.
- Why the non-adaptive atom-model upper bound holds: addresses nest, so one scalar sort of the metadata suffices when all digits are known.
- The four Lean files' statements against the claims, and their recompilation.

Not checked by me: the auditors' exhaustive scripts, the skeptics' word-level tests, the token-model bounds, the literature bounds (seen by agents only in snippets).

## 6. Lean

Four files in `02_Source_Code/lean_proofs/V106/`, recompiled by me (log `recheck_v106_log.txt`).

| File | Statement | Checker |
|---|---|---|
| `L1_clayoutCL4.lean` | Token model, single round from demand-independent memory: counting lower bound on steps | faithful, weaker: single round only; no multi-round or asymptotic reading |
| `L2_ccodedF1.lean` | Static coded memory: the full counting argument of the probe bound, with Markov and Las Vegas forms | faithful, weaker: the final "min" form is split over three theorems and loses at most one probe to rounding |
| `L3_a1inactiveA11.lean` | (P6) with all lanes active is a borrow-free identity under delta_i >= o_i + mu | faithful |
| `L4_a1inactiveA12.lean` | The active-mask rule and the crop form; masking delta is not needed for the subtraction itself | faithful |

Lean checks no running time, no probability over inputs, and nothing about the join's cost. The files were compiled directly and are not registered in the local proof service.

## 7. The next discriminating question

> For mu >> 2^L on the complete family, can each round's n fresh mu-bit digits (n/2^L words in payload order) be turned into a routing record that drives the cheap return, in O(n/L) word operations per round, without paying the earlier address bits again?

- Smallest instance to try: a group of B^2 digits of mu bits, each value occurring B times, about 2^L per word, target N/L operations. The scalar join costs N on it.
- A full mask stack carries about mu/h times more information per key than the join needs. Is a coarser control object enough?
- On the lower-bound side: in the indivisible-record model with adaptive reveals and shared carriers, is o(n) per late round possible? Counting alone cannot decide it.
- Before extending v104-v105: show in a driver that the packed machinery is memory-safe on wrong in-range gaps.

## 8. Limits

- All executable checks are at toy parameters. No driver exercises a table-backed lookup at realistic size.
- No word-level implementation of a complete join exists. Measured constants for the return half are 20 to 57, so its "O(n)" holds only for L above about 18 to 28.
- 63 of 84 attack claims had no skeptic. Two per-round lower-bound sums of the kind that failed elsewhere were not examined.
- Everything concerns the complete family or restricted models. Nothing bears on arbitrary fixed inputs.
- Free memory reached zero once during the run because of another program plus the Lean step. All 68 agents returned.
