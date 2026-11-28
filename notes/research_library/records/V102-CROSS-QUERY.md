# V102-CROSS-QUERY · Small shared answers, paid cohort dispatch

**Status** Implemented cross-query lookup and full repair; total linear time
open. Informal structural/failure proofs, no formal Lean coverage or improved
complete-family upper bound.

**Claims** For any fixed fan union and sample S, distinct nonfull grid answers
<=F+s, all answers <=F+2s. The shared extrema/grid-radix method uses at most
F+3s-1 cohort objects and ZERO individual prefix-index probes. Full cost is
O(m+I), I=sum_visited_cohorts|C|. With high probability over the sparse sample,
every fixed complete RSUH-T layout forces I>=m(L-2) for this scalar method.
Memoized balanced search can share no probes even with two final answer nodes.
Variable shell tables admit a global O(m) depth-budgeted allocation; their
query sum remains. Sparse original-order bitmaps can remain fragmented.
These are scoped conclusions, not general word-RAM lower bounds.

**Evidence** 10,112 exact shared answers and 1,792 fully repaired final records;
complete routing/ID-write counters; variable tables, cache and layout controls.
Original every-fixed-input/every-width goal and v65 frontier unchanged.
External novelty unestablished.

**Next question** Collectively paid query dispatch or packed incidence with
all raw-digit access, metadata, realignment, membership and writes included.

**Read** [Shared method](../../01_Research_Papers_and_Notes/theory_v102_cross_query/shared_lookup.md)
· [Other routes and limits](../../01_Research_Papers_and_Notes/theory_v102_cross_query/sharing_limits.md)
· [Evidence](../../01_Research_Papers_and_Notes/theory_v102_cross_query/evidence.md)
· [Claude handoff](../../00_READ_FIRST/CROSS_QUERY_HANDOFF_CODEX_2026-11-22.md)
