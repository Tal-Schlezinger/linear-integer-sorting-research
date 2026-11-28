# V107-BOUNDED-RESTART: mean runtime, a cap, and expensive fallback

**Statement** For a fixed input, suppose each independent fresh full attempt
is memory-safe and interruptible, is correct on a good event G, has
Pr(not G)<=1/4, and E[T|G]<=an including setup and final verification.
Use a sound permutation/order verifier. Cap each attempt at Cn, C>=4a.
After r=max(1,ceil(log2 lambda)) failures, use an O(n lambda) comparison fallback,
where lambda=ceil(log2 n), n>=2. Expected total work is O(n).

**Proof** One attempt fails with probability at most 1/4+a/C<=1/2. Expected
attempt count is at most 2; all failures probability <=2^(-r)<=1/lambda.
Thus capped work plus final fallback is <=2Cn+O(n lambda)/lambda=O(n).
Worst pre-fallback work is O(n(1+log lambda)), not uniformly O(nL).

**Why needed** A single nL cap, followed by comparison fallback, does not follow
from mean O(n). Runtime 2nL with probability 1/(2L), zero otherwise, has mean n
but incurs order n lambda/L=n mu expected fallback on the complete-family
parameter relation lambda=mu L. Coverage probability does not count this timeout.

**Scope/status** Elementary conditional proposition; informal proof, not Lean
certified or a new sorting algorithm. A full O(n)-mean attempt is still missing.
The complete-family sampling bound can supply the probability premise there;
no such premise has been proved for every arbitrary fixed input.
Fresh randomness, whole-attempt charging, interruption safety and a sound
verifier are essential. Unknown constants must be replaced by proved bounds
before treating this as executable pseudocode.

**Novelty** Standard restart/amplification accounting applied to this project;
no established new mathematical method claimed.

**Source** [v107 reply, Section 5](../../01_Research_Papers_and_Notes/theory_v107_audit_reply/audit_reply.md)
· [Audit card](V107-AUDIT-REPLY.md)
· [Prior two-path contract](V84-TWO-PATH.md).
