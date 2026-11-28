# V112-V40-RUNTIME: historical native sorters versus current V111

**Status** Requested runtime stage complete; detailed algorithm/code stage
deferred with pinned source pairs. No asymptotic or new Lean claim.
Universal fixed-input/all-width expected-linear goal unchanged.

**Compared** Exact V36 independent, V39 automatic, V40 experimental automatic,
V42-era adaptive_trial_v3 wrapper, current V111 default, direct Highway/std.
All old APIs are uint64-only. No wide truncation or invented adapter.
Official common Highway 1.4/GCC 14.2/native CPU; old policies unchanged.

**Result** Older versions remain much stronger generic64 implementations.
500,000 uniform64 values: current 61.227 ms, V39 6.834, V40 5.867, V42 5.944.
Current matches independent V36 on 65,536 60-bit structured values and beats
it on 262,144 42-bit structured values, but not the old Highway hybrids.
Generic inputs mainly exercise current's std fallback, not its learned route.

**Attribution** Actual untimed call probes distinguish whole-array delegation,
bucket cleanup, and zero-Highway completions. Uniform1m V39/V40/V42 is whole
Highway delegation. Sparse16/lowrange V42 wins use its own exact histogram.
V36 has no Highway dependency. Do not infer paths from imperfect Info flags.

**Evidence** 26 cases,3 seed slots x5 repeats,2,730 complete sorts; exact values
checked. 312 separate untimed probes hash-matched;372 checked test sorts.
Timed headers byte-identical to original archives. All conversion/copy/output
and candidate verifier/fallback costs paid. Operational records on D: hub.

**Read** [Results](../../01_Research_Papers_and_Notes/theory_v112_era_comparison/runtime_results.md)
· [Next code stage](../../01_Research_Papers_and_Notes/theory_v112_era_comparison/code_comparison_start.md)
· [Source](../../02_Source_Code/theory_v112_era_comparison/README.md)
· [Handoff](../../00_READ_FIRST/V40_RUNTIME_COMPARISON_HANDOFF_CODEX_2026-11-23.md).
