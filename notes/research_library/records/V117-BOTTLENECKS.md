# V117-BOTTLENECKS · Streaming output, cycle prefetch and an exact faster learner cut V115's time by 16 to 30 percent

**Status** Native engineering result with fresh matched confirmation and an A/A arm; no proof or sorting-bound claim; no sorting decision changed. **Evidence** 3,300 confirmation sorts (5 inputs per case) with exact oracles, kernel equivalence self-tests, three independent AI reviewers (about 320,000 output fuzz cases, 138,346 differential learner runs, full recomputation). No human check.

**Bottlenecks found** in [V115](V115-OUTPUT-OWNERSHIP.md) and [V116](V116-CONSUMING-INPUT.md): output copy and check 33 to 77 percent (read-for-ownership, first-touch faults, row-start cache misses); routing 10 to 32 percent; sample sort and model fitting 10 to 25 percent together.

**Claims**
- V117 with a fresh output takes 0.70 to 0.84 of V115's time on every learned-route case, on all 5 inputs. A/A spread on large cases: 0.93 to 1.04.
- A recycled, already mapped output gives a further 0.66 to 0.70 at 32767 bits and 0.83 at 16383 bits; first-touch faults are about a quarter of V115's time at 32767 bits. Not established below 1022 bits.
- The exact-equivalent learner returns the identical model, depth and exception as V114's; the sample sort is about three times faster.
- Against the Highway-based control with the same writer (our MSD adapter above 128 bits), V117 is faster at 189, 1022 and 32767 bits (0.62 to 0.91), equal at 4095 bits, not established at 16383 bits, and 1.07 slower on the failed-model case.
- Consuming contract: 0.73 to 0.92 of V116; ahead of the improved control up to 1022 bits, level at 32767, behind at 4095 and 16383 bits.

**Remaining bottlenecks** Routing (up to 45 percent below about 4096 bits), output memory traffic, first-touch faults without recycling, the exact order check in the consuming path, failed learning attempts.

**Next question** Can routing be cut, by vectorizing the digit walk or by packed responses, now that it is the largest remaining part on narrow rows?

**Read** [Results](../../01_Research_Papers_and_Notes/theory_v117_bottlenecks/results.md) · [Source](../../02_Source_Code/theory_v117_bottlenecks/README.md) · [Codex handoff](../../00_READ_FIRST/BOTTLENECKS_HANDOFF_CLAUDE_2026-11-23.md)
