# V110-HIGHWAY-COMPARISON: stronger SIMD baseline beats the current prototype

**Status** Fresh same-input full-sort comparison. Official native Highway
has lower medians on all 14 native-width cases; a custom Highway-based MSD
adapter has lower medians on all six wide cases. No universal or asymptotic
claim. The original project goal remains open.

**Evidence** Highway 1.4.0, AVX2, GCC 14.2, Ryzen 5 6600H. 20 cases x 3 inputs
x 5 repeats, 1,410 complete sorts, all exact sorted-value/multiplicity checks
passed. Original v109 source unchanged. Peak 73.5 MiB.

**Representative medians** Ours: 2.576 ms vs native Highway: 0.900 ms for 65,536
60-bit structured keys; 149.677 ms vs 17.138 ms for 1,048,576 uniform64 values.
For 262,144 1,022-bit keys: ours 64.893 ms vs wide adapter 46.799 ms.
All setup/conversion/output and candidate verifier/fallback costs included.

**Scope** Native VQSort supports at most 128-bit integers. The wide adapter
uses exact common-prefix skipping, Highway chunk/ID sorting and small-run
suffix cleanup; it is not native arbitrary-width VQSort. Equal-key ID stability
is not artificially required. Trusted competitors are externally checked;
candidate's required verifier remains timed. Wide margins are smaller/noisier.

**Files** [Report](../../01_Research_Papers_and_Notes/theory_v110_highway_benchmark/highway_comparison.md)
· [Source/reproduction](../../02_Source_Code/theory_v110_highway_benchmark/README.md)
· [Handoff](../../00_READ_FIRST/HIGHWAY_COMPARISON_HANDOFF_CODEX_2026-11-23.md)
· [Prior V109](V109-PRACTICAL-SORT.md).

**Operational root** <local run archive, not published>/v110_highway_benchmark.
Official downloaded source is in the D: hub runtime/highway-1.4.0 folder.
No old Linux ABI shim, theorem alteration or new Lean coverage.

**Next** Judge practical claims against Highway; keep the unresolved linear
payload/math bridge separate from native throughput and any library hybrid.
