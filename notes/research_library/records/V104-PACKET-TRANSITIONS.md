# V104-PACKET-TRANSITIONS · Delayed payload phases and pagewise metadata

**Status** Conditional linear payload-maintenance theorem and implemented
O(1+d) metadata decoder. Complete linear sorting remains open; no new frontier.

**Claims** Sparse-output gather relaxes T>=max source to nonnegative
multiplier exponents. Parity crop preserves payloads, original IDs and contexts;
delayed phase planning makes crop/repitch, global merging, fixed context
compaction, refill and final writes O(n), conditional on packed correct
metadata. Metadata grouping uses word arithmetic and one iteration per
distinct physical page, with duplicate-safe union masks. All selector setup
fits O(n) in the stronger regime. Complete remaining profile is O(n+sum d).
Path-ordered pages under label-independent packet formation can have
E[d]=Theta(K), so the unresolved term remains substantive. Eager halving has
an explicit canonical counterexample. Scope is a complete-family specialist;
the universal goal and v65 frontier are unchanged.

**Evidence** Corrected v2 control-hoisting audit; exact crop/ID, fragment merge,
metadata page and actual-path checks. No formal Lean coverage. External novelty
unestablished.
An additional 1,200-case regression fixes inactive-field subtraction: constants
must use active masks to prevent borrows into live lanes.

**Next question** Jointly linear metadata response/page-aware rearrangement,
without reintroducing an uncharged payload dispatch term.

**Read** [Payload proof](../../01_Research_Papers_and_Notes/theory_v104_packet_transitions/payload_phases.md)
· [Metadata proof/failure](../../01_Research_Papers_and_Notes/theory_v104_packet_transitions/metadata_pages.md)
· [Evidence/correction](../../01_Research_Papers_and_Notes/theory_v104_packet_transitions/evidence.md)
· [Claude handoff](../../00_READ_FIRST/PACKET_TRANSITIONS_HANDOFF_CODEX_2026-11-22.md)
