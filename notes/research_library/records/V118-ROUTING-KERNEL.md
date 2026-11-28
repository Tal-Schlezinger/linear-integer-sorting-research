# V118-ROUTING-KERNEL · A batched routing kernel halves routing on wide rows; narrow rows sit at a per-step compute floor

**Status** Native engineering result; no proof or sorting-bound claim; the number of digit steps is unchanged (Theta(nL)) and no sorting decision changed. **Evidence** One frozen confirmation of 3,000 sorts plus a re-timing of the same inputs (the first run was disturbed), exact oracles, kernel equivalence tests, two independent AI reviewers (2.4 million kernel comparisons, full recomputation). No human check.

**Claims**
- `fast118::route_batched` returns the identical IDs or the identical exception as V117's routing for every compiled plan. V111's per-step position checks are provably dead for compiled plans and are replaced by one bound check per call.
- Inside a complete sort the routing phase falls to 0.51-0.59 at 16383 and 32767 bits and to 0.72-0.76 at 189 bits, but only to about 0.91-0.93 at 510 and 1022 bits.
- Whole sort against [V117](V117-BOTTLENECKS.md): established at 189 bits (0.84-0.85) and 16383 bits (0.86, 0.91); marginal at 32767 bits; not established at 510, 1022 and 4095 bits. Cumulative against V115: 0.60-0.86 on learned-route cases across both runs.
- With rows in cache a digit step costs about 2-3 ns with either kernel: on rows up to a few hundred bytes routing is bound by computation per step, not memory. Fused loops, forced-scalar loops, prefetching and AVX2 gathers were all the same or slower.

**Failures and limits** The first confirmation run was 1.2-1.8 times slower on eleven cases, cause unrecorded. Intermediate kernel variants were not kept. The kernel's speed depends on GCC's auto-vectorization of one loop. No A/A arm for the recycled and consuming contracts.

**Next question** Routing is 34-40 percent of the time on narrow rows and its step cost did not yield: can the number of digit steps be cut (packed responses), or should the work be split across cores?

**Read** [Results](../../01_Research_Papers_and_Notes/theory_v118_routing/results.md) · [Source](../../02_Source_Code/theory_v118_routing/README.md) · [Codex handoff](../../00_READ_FIRST/ROUTING_KERNEL_HANDOFF_CLAUDE_2026-11-23.md)
