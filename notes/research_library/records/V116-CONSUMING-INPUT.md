# V116-CONSUMING-INPUT · V115 audited; in-place cycle output helps wide keys only when the input is given up

**Status** Native engineering result with fresh matched confirmation; no proof or sorting-bound claim. **Evidence** 600 development and 1,080 confirmation sorts with exact value and label oracles, checked self-tests with forced failures, four independent AI reviewers (fuzzing, allocation-failure injection, recomputation). Three inputs per case; noise floor about 15 percent. No human check.

**Audit of [V115-OUTPUT-OWNERSHIP](V115-OUTPUT-OWNERSHIP.md)** No correctness defect; ownership and the fused AVX2 order check are exact; published numbers reproduce. Corrections: two per-input "wins" (suffix 32767 against the control, remote 32767 against V114) are inside the run's own identical-code spread; "same writer improves the Highway control" is false at 16383 and 32767 bits; `words >= 16` is the smallest tested width; the wide control must be labelled our MSD adapter using Highway.

**Claims**
- A consuming-input sorter applies the final ID permutation to the key buffer by cycles with one row plus n bits of scratch, never abandons a cycle, keeps the full multiset on return or throw, composes original labels through rejection, recovery and fallback, and keeps exact permutation and order checks.
- Against V115's preserved-input output it is clearly faster on canonical 16383 bits (0.83), mixed and remote 32767 bits (0.87, 0.82), suffix 510 bits (0.79) and generic 4096 to 65536 bits (0.50 to 0.77); no difference is shown elsewhere. Part of the gain is avoided allocation and first-touch.
- Clone-then-consume is slower than V115 in 18 of 20 cases, up to 1.44 times.
- The Highway-based control gains more from the identical option and, under the consuming contract, is faster than V116 at 4095, 16383 and suffix 32767 bits, level at mixed and remote 32767, slower at 1022 bits. Above 128 bits the control is our MSD adapter using Highway, not stock VQSort.
- No natural input produced a rejected candidate; rejection paths are covered by forced tests and fuzzing only.

**Failures and limits** Two defects found by review and fixed after timing (labels at 65 to 128 bits; a terminating timer destructor). No labels on the native dispatch up to 128 bits. Nothing is consumed up to 64 bits.

**Next question** Can a proved certificate replace the full adjacent-row order check, which is now the largest cost the trusted control does not pay?

**Read** [Results and audit](../../01_Research_Papers_and_Notes/theory_v116_consuming_input/results.md) · [Source](../../02_Source_Code/theory_v116_consuming_input/README.md) · [Codex handoff](../../00_READ_FIRST/CONSUMING_INPUT_HANDOFF_CLAUDE_2026-11-23.md)
