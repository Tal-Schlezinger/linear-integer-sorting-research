# Integer sorting research library

This library helps Claude, Codex and the project owner recover the exact claim, its assumptions, the strongest evidence, and the failures worth remembering. Each card links to the original research or operational record. The project objective is expected O(n) word-RAM sorting for every fixed input and every admissible word width, with expectation over algorithm randomness. RSUH-T means and packed-stage results have their own scopes.

## Start a research turn

1. Write the question and its scope in one sentence. Find the closest records by claim ID, topic or alias. Read any linked counterexample, correction or stronger baseline before opening the original evidence.
2. Follow the primary proof, report, source section, exact verification record or run reference. Use the [existing project map](../00_READ_FIRST/RESEARCH_MAP.md) and [claims ledger](../00_READ_FIRST/CLAIMS_AND_OPEN_QUESTIONS.md) for the historical context. If a search yields no card, look in the original folders and backfill only the record you needed.
3. At handoff, record a new claim or update its evidence and open gap. Give a changed mathematical statement its own ID and link it to the earlier statement. Use the [experiment review protocol](../00_READ_FIRST/RD_ANALYSIS_PROTOCOL.md) for paid comparisons and the [proof service handoff](../00_READ_FIRST/LOCAL_PROOF_SERVICE_HANDOFF.md) for pinned Lean work.

From the project root, a direct text search is enough for the starter library.

~~~powershell
rg -i -n 'spread.block|hypothesis h|prefix.hash' 08_Research_Library/records
rg -i -n 'direct.finish|flat.bank|pinned lean' 08_Research_Library/records
~~~

| Question | Starting records |
|---|---|
| What survives the spread-block correction? | [V52-CUT](records/V52-CUT.md) and [V52-RECURSION](records/V52-RECURSION.md) |
| What is the complete RSUH-T family upper bound recorded here? | [V65-FAMILY](records/V65-FAMILY.md) |
| Which recent proof result was actually checked? | [V78-LEAN](records/V78-LEAN.md) |
| When did padded rank fusion win or lose? | [V80-FUSION](records/V80-FUSION.md) |
| Which routing interface cannot reach its stage budget? | [V80-FLAT-BANK](records/V80-FLAT-BANK.md) |
| When does cross-panel pooling pay for a direct finish? | [V81-POOL](records/V81-POOL.md) |
| Do existing sorted fragments save the second parent sort? | [V82-RUNS](records/V82-RUNS.md) |
| Can we recognize RSUH-T or dispatch to a specialist? | [V83-RECOGNITION](records/V83-RECOGNITION.md) |
| How can an imperfect fast path still give linear total work? | [V84-TWO-PATH](records/V84-TWO-PATH.md) |
| How accurate must coarse ordinal predictions be? | [V85-ORDINAL](records/V85-ORDINAL.md) |
| Can whole-word or shared queries avoid the serial routing cost? | [V86-SHARED-ROUTING](records/V86-SHARED-ROUTING.md) |
| What can irregular masks or one full-input sketch recover? | [V87-MASKED-ROUTING](records/V87-MASKED-ROUTING.md) |
| Can private-tail patterns be decoded without a signature table? | [V88-RADIX-CHECKPOINTS](records/V88-RADIX-CHECKPOINTS.md) |
| Can observed counts certify order when a mask omits routing bits? | [V89-LOSSY-CHECKPOINT](records/V89-LOSSY-CHECKPOINT.md) |
| Did the lossy checkpoint survive an independent audit, and what must be added to it? | [V90-LOSSY-AUDIT](records/V90-LOSSY-AUDIT.md) |
| Can scattered code cohorts skip many bands using exact prefix probes? | [V91-COHORT-PROBES](records/V91-COHORT-PROBES.md) |
| Can numeric hints provide reversible short codes for whole groups? | [V92-NUMERIC-COMPRESSION](records/V92-NUMERIC-COMPRESSION.md) |
| Can incomplete cohorts be routed by their remaining branch choices? | [V93-SUBCOHORT-MAPS](records/V93-SUBCOHORT-MAPS.md) |
| Can several dependent choices be resolved in one word-operation packet? | [V94-DIGIT-PACKETS](records/V94-DIGIT-PACKETS.md) |
| How much can saved raw digits, samples and correct gaps reduce later work? | [V95-RETAINED-WORK](records/V95-RETAINED-WORK.md) |
| Which bit statistics make retained bucket guesses more accurate? | [V96-BIT-GUIDANCE](records/V96-BIT-GUIDANCE.md) |
| Does combining histogram cells and local sample masks improve the main bound? | [V97-COMBINED-GUIDANCE](records/V97-COMBINED-GUIDANCE.md) |
| Could a new global identity bypass routing altogether? | [V98-SPECULATIVE-BRIDGES](records/V98-SPECULATIVE-BRIDGES.md) |
| Can the modular prefix aggregate be computed by safe partial extraction? | [V99-MODULAR-AGGREGATE](records/V99-MODULAR-AGGREGATE.md) |
| Can different data-dependent boundaries certify and reassemble whole groups? | [V100-DATA-BOUNDARIES](records/V100-DATA-BOUNDARIES.md) |
| Can the sparse random sample be attached in linear batch time? | [V101-BATCH-ATTACHMENT](records/V101-BATCH-ATTACHMENT.md) |
| Does sharing μ-grid replies remove the full batch cost? | [V102-CROSS-QUERY](records/V102-CROSS-QUERY.md) |
| Can packed dispatch pay for raw digits, metadata and realignment? | [V103-PACKED-DISPATCH](records/V103-PACKED-DISPATCH.md) |
| Can payload movement and metadata transitions both be paid in packets? | [V104-PACKET-TRANSITIONS](records/V104-PACKET-TRANSITIONS.md) |
| What one global response operation should Claude audit and try next? | [V105-RESPONSE-JOIN](records/V105-RESPONSE-JOIN.md) |
| Did the v104-v105 reduction survive an audit, and which half of the response join is still unpaid? | [V106-RESPONSE-JOIN-AUDIT](records/V106-RESPONSE-JOIN-AUDIT.md) |
| Did Codex accept the v106 fixes, and what safety was actually exercised? | [V107-AUDIT-REPLY](records/V107-AUDIT-REPLY.md) |
| Does an expected-linear attempt plus a timeout preserve the mean with expensive fallback? | [V107-BOUNDED-RESTART](records/V107-BOUNDED-RESTART.md) |
| Can mixed groups share direct responses without a full routing record? | [V108-ESSENTIAL-RESPONSES](records/V108-ESSENTIAL-RESPONSES.md) |
| What complete linear-family sorter can we actually demonstrate now? | [V108-LINEAR-DEMO](records/V108-LINEAR-DEMO.md) and [research brief](../01_Research_Papers_and_Notes/theory_v108_shared_response/research_brief.md) |
| Is the shared-response idea fast as a complete native sorter, with overhead included? | [V109-PRACTICAL-SORT](records/V109-PRACTICAL-SORT.md) |
| Does the native prototype compete with Google's actual Highway VQSort? | [V110-HIGHWAY-COMPARISON](records/V110-HIGHWAY-COMPARISON.md) |
| Which measured bottlenecks improved, and did explicit SIMD help? | [V111-HOTPATH-OPTIMIZATION](records/V111-HOTPATH-OPTIMIZATION.md) |
| How does current runtime compare with our V40-era native implementations? | [V112-V40-RUNTIME](records/V112-V40-RUNTIME.md) |
| Why are the old versions fast, when do they beat Highway, and what transfers? | [V113-PRACTICAL-THEORY-SYNTHESIS](records/V113-PRACTICAL-THEORY-SYNTHESIS.md) |
| Can a cheap packed formula plus rare exact corrections handle full-support tables? | [V113-CERTIFIED-RESPONSE-PROGRAM](records/V113-CERTIFIED-RESPONSE-PROGRAM.md) |
| Is retained-model recovery implemented, and how does the new sorter perform on higher-bit keys? | [V114-INTEGRATED-WIDE-SORT](records/V114-INTEGRATED-WIDE-SORT.md) |
| Does fused SIMD output copying help after all checks and equal Highway plumbing? | [V115-OUTPUT-OWNERSHIP](records/V115-OUTPUT-OWNERSHIP.md) |
| Did Codex reproduce and accept Claude V116--V118, and what remains? | [V119-CLAUDE-AUDIT-REPLY](records/V119-CLAUDE-AUDIT-REPLY.md) |
| Is the native64 consuming-control safety repair actually integrated? | [V120-SAFETY-INTEGRATED](records/V120-SAFETY-INTEGRATED.md) |
| Does the V113 full response bridge need another cost term? | [V120-RESPONSE-PACKET-CORRECTION](records/V120-RESPONSE-PACKET-CORRECTION.md) |
| Did constant-depth macros give a new routing family, or does a simpler baseline cover it? | [V120-MACRO-PREFIX-DOMINANCE](records/V120-MACRO-PREFIX-DOMINANCE.md) |
| Does sorting in the caller's own buffer by cycles help, and does V115 survive an audit? | [V116-CONSUMING-INPUT](records/V116-CONSUMING-INPUT.md) |
| Where does the native sorter spend its time, and which fixes are confirmed? | [V117-BOTTLENECKS](records/V117-BOTTLENECKS.md) |
| How fast can one routing digit step be made, and where does it stop? | [V118-ROUTING-KERNEL](records/V118-ROUTING-KERNEL.md) |
| Which historical routing assumption needs revisiting? | [LI-LI-UPDATE](records/LI-LI-UPDATE.md) |
| Which untested ideas does the shape of the November 2026 Riemann proof suggest? (ideas note, no claim) | [Transfer ideas](../01_Research_Papers_and_Notes/theory_v121_claude_transfer_ideas/transfer_ideas.md) |
| Which experiments follow from the literature search? | [Research directions](RESEARCH_DIRECTIONS.md) |

## Keep each record small

Use one stable ID per claim, including a surviving negative result. Record the statement or outcome, scope, status, evidence type, exact evidence location, and the next discriminating question when one exists. A counterexample to a proposed theorem, a losing experiment, an unverified draft and a superseded statement have different meanings. Preserve direct links between claims if a correction applies to only part of a report. This adapts numbered, supersedable [architecture decision records](https://cognitect.com/blog/2011/11/15/documenting-architecture-decisions) and [W3C provenance](https://www.w3.org/TR/prov-dm/).

An external paper reference needs an author, DOI or arXiv version, the section or theorem used, and what was inspected. A run needs its contract, generator, ledger and a location or hash when available. Keep any later paper downloads and operational files under the existing D: research hub. [Crossref metadata](https://www.crossref.org/documentation/retrieve-metadata/rest-api/) · [arXiv version rules](https://info.arxiv.org/help/api/user-manual.html#511-a-note-on-article-versions)

Short retrieval followed by opening the evidence is a reasonable starting point. Long-context experiments have found that models can miss evidence placed in the middle of a large input. If text search starts missing important cards, measure retrieval on fresh project questions before adding a rebuildable index such as SQLite FTS5. Check whether the first three results include the right finding, any material correction, and the source. Record documents opened and time to reach the evidence. [Lost in the Middle](https://aclanthology.org/2024.tacl-1.9/) · [SQLite FTS5](https://www.sqlite.org/fts5.html)
