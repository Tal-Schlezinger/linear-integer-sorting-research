# V109-PRACTICAL-SORT: complete native adaptation and measured overhead

**Status** Working raw-input-to-physical-output C++ sorter and CLI, checked
against exact IDs/rows. Empirical speed gains on tested structured wide keys.
Payload route is Theta(nL); model fitting is heuristic; no universal linear
bound, proof-faithful packed implementation or new Lean result.

**Algorithm** Raw sample comparison sort; pooled minimum-gap inference and
regularized support search; scalar/native-tuple/GMP shared responses; guarded
rank scatter; original-ID/order verifier; comparison fallback; physical writes.
No generator model, true gaps or supports reach the sorter.

**Evidence** 18 fresh cases x3 inputs x5 repeats x8 arms, 2,160 complete sorts and
200,171,520 cumulative records exactly checked. Native checked tests: 126 sorts;
CLI: 15 round trips. Peak 72.9 MiB. AMD Ryzen 5 6600H/GCC 14.2/GMP 6.3.

**Representative full medians** Scalar 7.087 ms vs trusted std::sort 17.111 ms
for 65,536 510-bit suffix keys; 71.496 ms vs 135.608 ms for 262,144 1,022-bit keys.
All setup/verification/copying included. GMP packing is slower than scalar;
native64 radix is often as fast/faster. Mixed 60-bit learning, independent
gaps, random and duplicate controls fall back and lose time. No general
distribution-average or production-wide superiority is claimed.

**Limits** Strong asymptotic complete sizes are unreachable on this laptop.
Practical profiling is not a proof that L disappeared. V108 remains a scoped
mathematical result with unimplemented full packed payload integration.
Pooled learner is related to existing v64 work; external novelty unestablished.

**Read** [Report](../../01_Research_Papers_and_Notes/theory_v109_practical_sort/practical_results.md)
· [Source/usage](../../02_Source_Code/theory_v109_practical_sort/README.md)
· [Handoff](../../00_READ_FIRST/PRACTICAL_SORT_HANDOFF_CODEX_2026-11-23.md)
· [Predecessor](V108-ESSENTIAL-RESPONSES.md).

**Operational root** <local run archive, not published>/v109_practical_sort.
**Next** Audit automatic pooled recovery or the exact packed payload bridge;
keep practical gains and universal expected-time mathematics separate.
