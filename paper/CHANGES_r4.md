# Changes from revision 3 (v60, 13 November 2026) to revision 4 (v61, 14 November 2026)

Revision 4 changes only the account of related work, the description of the results used without proof, and the note on preparation. No theorem, lemma, proof, algorithm or bound changed. The changes follow the v61 literature search (`01_Research_Papers_and_Notes/theory_v61/v61_literature_report.md`). The session assistant read every source passage below in the texts that the search agents had downloaded. Three AI agents then audited the edits against the sources, and their 21 points were fixed. One more agent rechecked the fixes and found five small problems that the fixes had introduced; these were fixed too.

The paper grew from 97 to 100 pages. The bibliography grew from 83 to 96 entries; all are cited.

## Section 1 (Introduction)

- **1.3, "The compress instruction" (last sentence).** "what Theorem 1.1 adds to known ingredients is halving over branching positions" → "**batched** halving over branching positions". Halving over prefix lengths one query at a time is known (Willard; Waldvogel; z-fast tries).
- **1.5, "Integer sorting".** Han (FAW 2015) is now said to give a deterministic linear-time algorithm for the balanced form of the splitting theorem, not to restate it. "We did not find a journal or full version of its proof" now names the proof in Han–Thorup.
- **1.5, "Ranking against a sample".** New sentence on z-fast tries [BBPV09, BBV10]: one prefix per node of the compressed trie; a binary search over all lengths finds where a query leaves the trie, with O(log w) probes in linear space.
- **1.5, "Adaptive sorting".** New sentence on Dementiev, Kärkkäinen, Mehnert and Sanders [DKMS08, Section 4]: prefix doubling with discarding sorts O(Σ_i log(1 + d_i)) items, d_i the length of the distinguishing prefix of suffix i. Theorem 1.2 has this per-key form, with ρ_x/log n in place of the length.
- **1.5, lower bounds.** "[BAG97, BMM97, FHLS19]" → superlinear lower bounds restrict the instruction set [DO85, BAG97], rest on conjectures [FHLS19], or apply only to sublinear space [BC82]. BMM97's lower bounds concern lsb, reversal and multiplication, not sorting; BMM97 stays cited for compression onto a mask.
- **1.5, "What we did not find".** New sentence listing the known devices that the proofs combine: the per-key charging of prefix doubling with discarding [DKMS08], the doubling algorithm for unbounded search [BY76], sorted batches passed top-down through the van Emde Boas recursion [GMS23], and buckets formed by a trie built from a random sample [SZ05] or by prefixes with bounded counts [PZ07, TK10]. The three "did not find" items stay.

## Section 3 (Batched ranks)

- **Opening.** After "Second, it is organised top-down": sorted batches have been passed top-down through the van Emde Boas recursion for parallel batch insertions, with the smallest key of each new cluster stored as its minimum and not passed down [GMS23, Algorithm 4]; there all bits are halved and no ranks are carried down.
- **After Lemma 3.11.** New paragraph: the spine is the decision tree of Bentley and Yao's doubling algorithm for unbounded search [BY76], started at λ positions and run over R(S) for all words at once; charging every word only for the doubling steps before its distinguishing prefix is resolved is the analysis of prefix doubling with discarding [DKMS08, Section 4]; not found: the charge counted in branching positions and divided by λ, inside a batched halving.

## Section 4

- **Before Corollary 4.4.** Adds [Nil96, Theorem 2.13] next to [AN94, eq. (7)]. The convention for repeated strings is now cited as the definition in [AN94, Section 3.1] and [Nil96, Definition 1.2] (a string that is a prefix of another listed string has the whole string as its distinguishing prefix), instead of "how we read [AN94]".

## Section 5

- **Remark 5.3(b).** New sentence: the closest bound found is Woelfel's [Woe99, Theorem 1(2)]. It covers the same windows under conditions that here read τ ≥ −1 and ℓ ≤ w, and gives collision probability at most 2·2^(−ℓ) for a multiplier uniform modulo 2^(w+τ+ℓ). Our multipliers are a subset of density 2^(−(τ+ℓ+1)) of these residues, so that bound does not pass to them.

## Section 6

- **Opening.** "We did not find splitters chosen from the trie of the sample" is replaced by two sentences:
  - Sinha and Zobel [SZ05, Section 3] build an approximation of the burstsort trie from a random sample.
  - Suffix-tree builders cut the suffixes by variable-length prefixes with bounded counts. The counts are exact in Phoophakdee and Zaki's disk-based algorithm [PZ07] and estimated from a sample in Tsirogiannis and Koudas's in-memory multicore algorithms [TK10].

  The narrowed "did not find" covers the heavy-leaf minima as splitters, a bound in r_m(D), and a statement like Proposition 6.4.
- **After Lemma 6.1.** New sentence: in Cole, Kopelowitz and Lewenstein's suffix trays [CKL15, Definition 2 and Lemma 1], a σ-node is a node of a suffix tree with at least as many leaves below it as the alphabet has letters. Their branching σ-nodes and σ-leaves correspond to the nodes with at least m words on each side and to the heavy leaves, and their number is bounded by a similar argument.

## Section 8

- **Lower bounds.** Same change as in Section 1.5. The sentence before it now says that no superlinear lower bound is known for integer sorting **in linear space** on the word RAM with multiplication, because the time–space tradeoff of Borodin and Cook is superlinear in sublinear space.
- **Per-query bounds.** New sentence: randomized queries with constant error probability do no better with near-linear space [PT07]; by Markov's inequality this covers always-correct queries with expected time t. "by deterministic queries" → "by deterministic or randomized queries".
- **In terms of r.** Adds the z-fast trie (O(log w) probes, linear space).
- **Expert questions.**
  - Q1 now introduces ℓ and points to Woelfel's analysis.
  - Q2 locates the possible dependence on the exponent in the linear term of [HT02, Lemma 14].
  - Q3 says that the charging technique and the spine are known [DKMS08, BY76], and asks whether the charge in branching positions inside a batched halving is known.

## Appendix D.1 (BB1)

- **"The source".** New sentence: Chan and Pătraşcu [CP09, Section 2.2] describe the sorting bounds of [Han04] and [HT02] as independent of U and w. For [HT02] this does not bear on the uniformity of Theorem 7, since the proof of [HT02, Lemma 4] sorts words of at least (log n)³ bits by signature sort.
- **"The word lengths for which BB1 is called".**
  - New sentence: no bound displayed in the proof of [HT02, Lemma 15] depends on c. A dependence could enter only through the additive linear term of [HT02, Lemma 14], which is applied with (log n)^(c−3) fields per word and justified by reference in [HT02, Appendix A.2]. The remark after Lemma 14 indicates that it is meant for arbitrarily long words.
  - The next sentence now names what could not be confirmed (that this term is uniform in c), and which papers use the theorem without a condition on the word length [Tho04, AT15, TZZ19].

## Appendix D.3 (BB3)

- **"The source".** "In its proof the bound ... is derived as O(n/ε)" is followed by "for q > n^(1/2) this derivation needs the reading given below".
- **New paragraph after "Relation to the source".** For q > n^(1/2), which happens only if ε < 1/loglog n:
  - The proof's rounds [PPT04, Lemma 4] use log n/log q fields, a number strictly between one and two. The source does not say how it is rounded, and with one field a round does not shorten the keys.
  - We read the rounds as using max{2, ⌊log n/log q⌋} fields; for q ≤ n^(1/2) this at most doubles the number of rounds.
  - The reduced keys still have O(log n) bits.
  - If w ≥ log q loglog q, at most ⌈2 loglog n⌉ + 1 rounds reach the length w/(log q loglog q), at which the proof finishes each group by packed sorting [AH97].
  - If w < log q loglog q, that length is below one bit. The keys then have fewer than log n loglog n bits, and one radix sort under the group prefixes takes O(n loglog n) time.
  - Since loglog n < 1/ε in this case, the bound stays O(n/ε).
  - Alternatively, every group can be sorted separately in deterministic O(n loglog q) time, as [PPT04, Section 4] notes, citing [Han04].
  - Assumption (b) includes this reading.
- **Assumption (a).** "we have not verified the rest of the proof in this respect" is replaced by: the other steps (the radix sort under group prefixes, the packed sorting of Albers and Hagerup) are deterministic as far as we can see; the source does not say where the check is made for each group.
- **Assumption (b).** Now says "read as above for q > n^(1/2)".

## Note on preparation

It now also says that AI agents ran the literature searches on which the statements on related work rest, and that no human expert has verified those statements.

## Bibliography

Thirteen entries were added, each checked against CrossRef (PT07, which has no DOI, against its Semantic Scholar record and the authors' copy):

| Key | Entry |
|---|---|
| BBPV09 | Belazzougui, Boldi, Pagh, Vigna, SODA 2009 |
| BBV10 | Belazzougui, Boldi, Vigna, SPIRE 2010 |
| BC82 | Borodin, Cook, SICOMP 1982 |
| BY76 | Bentley, Yao, IPL 1976 |
| CKL15 | Cole, Kopelowitz, Lewenstein, Algorithmica 2015 |
| CP09 | Chan, Pătraşcu, SICOMP 2009 |
| DKMS08 | Dementiev, Kärkkäinen, Mehnert, Sanders, JEA 2008; ALENEX 2005 |
| DO85 | Dittert, O'Donnell, IEEE TC 1985, with its 1986 correction |
| GMS23 | Gu, Men, Shen, Sun, Wan, SPAA 2023 |
| PT07 | Pătraşcu, Thorup, SODA 2007 |
| PZ07 | Phoophakdee, Zaki, SIGMOD 2007 |
| SZ05 | Sinha, Zobel, JEA 2005; WEA 2004 |
| TK10 | Tsirogiannis, Koudas, EDBT 2010 |

## Not adopted from the report

The report's optional items are not in the paper. They remain in `references_v61.json` for a later version:

| Group | Keys |
|---|---|
| Related work | FPP06, KMSS24, KS02, CP07, BGM20, Sin04, BE21, BFHM16, KZB23, MASK11 |
| Step B4, exit node from two delimiters | BBPV11 |
| Corollary 4.4 | AN98 |
| Remark 5.3, the diploma thesis of the Woelfel bound | Woe00 |
| Prefix analogue of Proposition 6.4(a) | Fla83 |
| Lower bounds | the Paul–Simon bound, through the Kirkpatrick–Reisch report |
| Appendix D.1 | FMP07; [Tho04, Section 5]; the STOC 2003 remark of Thorup, known only from a citation context |
