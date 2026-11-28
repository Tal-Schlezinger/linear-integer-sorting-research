# V108-LINEAR-DEMO: recognizable varying-bit family, real counting radix

**Status** Complete deterministic sorter for its fixed family, comparison
fallback elsewhere; executable and checked. Standard technique, no novelty.

**Family/theorem** For unsigned one-word keys, set V=OR_i(x_i XOR x_0).
For fixed R,C, accept either a varying span of width <=C ceil(log2 n), or
at most R maximal one-runs of V with that total width. Discover in O(n+R),
extract raw fields preserving bit order in O(nR), sort the short codes with
stable counting radix in O(nC), verify original IDs/order and write in O(n).
Thus each fixed member sorts in deterministic O(n) word operations and O(n)
space, regardless of physical word width. No sorting of XOR-flipped codes.

**Evidence** 13 fixtures, 12,676 records, 11 on the linear path, 2 negative
controls on comparison fallback. Three radix passes for separated-field
examples from n64 to4096 at physical width4096. Includes duplicate keys,
common bits, all-equal input, narrow spans and an orientation counterexample.

**Limits** Python bigint costs are width-dependent. Counters are logical
constant-body events, not literal instructions or a CPU-speedup measurement.
Broad private-tail bits normally fail this certificate. This baseline is
useful to demonstrate a correct wide-key linear family, not a new research
algorithm or the original universal result.

**Read** [Source](../../02_Source_Code/theory_v108_shared_response/demo_projection_sort.py)
· [Evidence](../../01_Research_Papers_and_Notes/theory_v108_shared_response/evidence.md)
· [Research brief](../../01_Research_Papers_and_Notes/theory_v108_shared_response/research_brief.md)
· [Research result](V108-ESSENTIAL-RESPONSES.md).
