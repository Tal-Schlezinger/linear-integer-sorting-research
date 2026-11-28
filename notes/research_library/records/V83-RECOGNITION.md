# V83-RECOGNITION · RSUH-T recognition and certified dispatch

**Status** Proved sorted-input certificate, open unsorted exact linear decision. **Evidence** Endpoint verification, finite support checks, and padding reduction.

**Claim and scope** Exact verification of a proposed ordered permutation takes deterministic O(n) for canonical complete RSUH-T. A linear-time sample can recover a candidate skeleton in the hard-regime parameter range, but matching each key to a bottom unit remains open. A yes/no test would not supply the matching certificate. The exact complement already captures arbitrary sorting by one-marker padding.

**Next question** With ordered prefix intervals, can a linear pass certify rank slots for all but a residual r with E[r log(r+1)]=O(n) on each fixed input in the claimed class? A safe specialist can race the general sorter and verify the answer in linear time.

**Read** [Exact recognition and dispatch proof](../../01_Research_Papers_and_Notes/theory_v83_rsuht_recognition/recognition.md) · [Verifier and checks](../../02_Source_Code/theory_v83_rsuht_recognition/check_certificate.py) · [V65-FAMILY](V65-FAMILY.md)
