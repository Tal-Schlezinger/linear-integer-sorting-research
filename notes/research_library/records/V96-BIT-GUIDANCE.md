# V96-BIT-GUIDANCE · Linear bit analysis for bucket predictions

**Status** Explicit expected-success/profile theorem, exact old fast path, and scoped counterexamples. **Evidence** Prefix histograms, binomial success identity, carried search bounds and bit-plane counts.

**Claims** O(n)-cost ordered bit histograms narrow a key to r_y+1 sample gaps; empty-sample cells give exact gaps. A fixed-input weighted occupancy profile proves linear expected matching. The old O(log n)-size sample-branching mask gives exact ranks in expected linear time using v48/v59. Exact counts for all w individual bits can be stored in O(log n) bit planes and built with O(n) compressors. Marginal counts alone fail to determine order, and broad RSUH-T leaves heavy leading-prefix cells.

**Next question** Improve the measured remaining-uncertainty profile without implicitly solving the bucket assignments or paying a new scalar pass per unresolved scale.

**Read** [Proof, costs and limits](../../01_Research_Papers_and_Notes/theory_v96_bit_guidance/bit_guidance.md) · [Claude handoff](../../00_READ_FIRST/BIT_GUIDANCE_HANDOFF_CODEX_2026-11-22.md) · [V95-RETAINED-WORK](V95-RETAINED-WORK.md)
