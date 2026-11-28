# V103-PACKED-DISPATCH · Guarded resident gather and complete raw-access bill

**Status** New paid component and scoped failures; linear complete dispatcher
open. Informal proofs and exact finite checks, no Lean coverage.

**Claims** A guarded ordinary low-word multiply gathers K different mu-bit
offsets from resident payloads. Packed offset fields plus all-vector tables
give O(1) packet access with O(n) global setup when K<=L and
mu>=2ceil(log2(W+1))+4. This does not fetch next descriptors or repack whole
payloads. The implemented digit-plane/packed-ID candidate sorts and supplies
grid answers but retains Theta(nL) setup/scalar work. Global source coalescing
has the exact C2 profile E[R]>=(m-K)/(1+(K-1)C2), a scoped stage-wise original-
layout failure. All-potential-digit full-ID tokens need Omega(mL) words;
the true sparse adaptive transcript can fit O(m). No general packing or
word-RAM impossibility claimed.

**Evidence** Corrected v2: 1,520 resident exchanges, 53,120 plane fields,
5,248 sorted records/grid answers. v1 mask-counter mismatch is preserved
and corrected by hoisting masks; see correction contract.
Original universal goal and v65 complete-family frontier unchanged.
External novelty unestablished.

**Next question** Fully paid child metadata, payload realignment or sparse
request generation; retain all word accesses and destination fragment costs.

**Read** [Kernel](../../01_Research_Papers_and_Notes/theory_v103_packed_dispatch/resident_kernel.md)
· [Full cost and failures](../../01_Research_Papers_and_Notes/theory_v103_packed_dispatch/raw_access_and_dispatch.md)
· [Evidence/correction](../../01_Research_Papers_and_Notes/theory_v103_packed_dispatch/evidence.md)
· [Claude handoff](../../00_READ_FIRST/PACKED_DISPATCH_HANDOFF_CODEX_2026-11-22.md)
