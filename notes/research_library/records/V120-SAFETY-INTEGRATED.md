# V120-SAFETY-INTEGRATED

**Status** Requested native-control repair integrated into an actual new
sorter API, not only an isolated adapter. Older sources preserved.

**APIs** integrated120::sort_values,consume120::sort_in_place,
consume120::highway_consume. Native64 phase/path metadata allocated before
byte-order import; nonthrowing guard restores representation on exceptions.
V118 routing/learner/verification/cycle policy and wider behavior unchanged.

**Evidence**255 checks,116 native-control calls,22 bad_alloc throws,
64 full-sort checks,37 label checks,16 forced failure/recovery cases,
assertions/UB traps. Exact reversible source-generation manifest.
Finite evidence, not formal C++ or universal exception-safety certification.

**Read** [API/reproduction](../../02_Source_Code/theory_v120_packed_bridge/README.md)
· [Safety note](../../01_Research_Papers_and_Notes/theory_v120_packed_bridge/native_safety.md)
· [Handoff](../../00_READ_FIRST/PACKED_BRIDGE_HANDOFF_CODEX_2026-11-23.md)
· [Original audit](V119-CLAUDE-AUDIT-REPLY.md).
