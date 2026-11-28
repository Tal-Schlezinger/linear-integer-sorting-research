# V111-HOTPATH-OPTIMIZATION: memory scheduling improves the native prototype

**Status** Implemented and measured engineering improvement. All routes remain
Theta(nL); model fitting is heuristic, exact verification/fallback is retained.
Universal expected-linear sorting remains open. No new Lean coverage.

**Changes** Conditional crossing loads, compact plans, register/per-block
context/top state, eliminated full-array scratch/passes, copied-row order
verification, portable reserve/insert output. Explicit AVX2 gather and tiny
register-LUT arms measured separately. Fixed default chosen before confirmation:
Block8 for one-limb keys, Block4 otherwise, append output.

**Representative full medians** 262,144 1,022-bit keys: 65.138 to 39.528 ms;
16,384 16,383-bit keys: 22.081 to 15.579 ms. Learning, verification, output and
all failed/fallback work included. Paired median speedup on the first is 1.669.

**Fairness/limits** Same output improvements applied to the exact Highway MSD
control. Wide results are now close, with gains/losses by case; native Highway
still wins native-width comparisons. SIMD/prefetch are not consistent wins.
No tuning followed fresh confirmation. Ordinary O3/libc code may use SIMD.

**Evidence** 20 cases x3 inputs x5 repeats, 5,010 full sorts and 749,460,480
cumulative physical records checked; all acceptance flags match legacy.
Checked suite includes 1,260 complete sorts and 24 output rejections.
CLI33 calls/41,544 values. Peak77.1 MiB. Old source/theorems preserved.

**Read** [Report](../../01_Research_Papers_and_Notes/theory_v111_hotpath/hotpath_results.md)
· [Source/usage](../../02_Source_Code/theory_v111_hotpath/README.md)
· [Handoff](../../00_READ_FIRST/HOTPATH_OPTIMIZATION_HANDOFF_CODEX_2026-11-23.md)
· [Prior Highway comparison](V110-HIGHWAY-COMPARISON.md).

**Operational root** <local run archive, not published>/v111_hotpath.
**Next** Exact SIMD copy/order fusion with unchanged correctness checks;
separate this work from the unresolved universal mathematical bridge.
