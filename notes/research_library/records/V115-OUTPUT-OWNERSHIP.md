# V115-OUTPUT-OWNERSHIP

**Later interpretation review:** [V119 reply](V119-CLAUDE-AUDIT-REPLY.md)
qualifies small timing-win language, threshold/crossover wording and writer
benefits. The equally supplied writer does not universally improve the
trusted control. Original source/data/statistics below remain preserved.

**Status** Implemented and freshly benchmarked native output optimization.
No asymptotic improvement, new Lean or external novelty claim. Universal
fixed-input/all-width expected-linear goal unchanged.

**Change** Standard direct Values/Buffer ownership plus fused AVX2 copy and
exact original-order verification for >=16 limbs, old append below. This
returns a new owner, not Keys/vector; no conversion copy is hidden.
All identity/numeric checks remain. Same writer improves the Highway
control and exact fallback. V114 routing/learning/recovery is preserved.

**Evidence**420 output development materializations, seven methods;720 fresh
full sorts /60 arrays /56633472 records through65536 bits, all exact oracles
passed. 224 output positive tests,630 rejection tests,181 full checked
sorts,18 CLI round trips and11 atomic/alias/cap rejections pass.
Frozen binary, equal control route counts, zero V114/V115 route differences.

**Result** Full median1022-bit40.574→35.294ms, suffix32767-bit56.539→51.137,
mixed32767-bit55.237→49.969. These cases beat the equally optimized wide
Highway control on all three per-input medians. Some smaller/other cases
regress; retained-append differences are not attributable to the new kernel.
Three inputs/case, no universal ranking. Output copying still dominates.

**Reasoning** Legal gaps/rank permutation do not certify original order;
explicit bits6/2/0 counterexample retained. Direct raw arrays have valid
object lifetimes and initialized successful outputs. OS first-touch remains.
Packed payload/response proof integration and broad descriptors remain open.

**Read** [Results](../../01_Research_Papers_and_Notes/theory_v115_output_optimization/results.md)
· [API/source](../../02_Source_Code/theory_v115_output_optimization/README.md)
· [Verification reasoning](../../01_Research_Papers_and_Notes/theory_v115_output_optimization/verification_reasoning.md)
· [Handoff](../../00_READ_FIRST/OUTPUT_OPTIMIZATION_HANDOFF_CODEX_2026-11-23.md)
· [Claude prompt](../../00_READ_FIRST/CLAUDE_NEXT_PROMPT_V115.txt).

**Next** Claude: audit V115, then try consuming-input cycle materialization
with exact checks, safe failure/full-multiset handling, paid work and an
identically adapted Highway baseline. Separate preserved-input contracts.
