# Notes for a reviewer: "Sorting Integers by Their Branching Positions" (draft of 14 November 2026)

**File:** `branching_positions.pdf`, 100 pages:
- main text, pp. 3–48;
- references, pp. 48–54;
- appendices with the complete proofs, pp. 54–100.

The source is the single file `branching_positions.tex`; build it with `latexmk -pdf branching_positions.tex`.

This draft is revision 4. It replaces revision 3 of 13 November 2026 (97 pages). Only the account of related work changed, after a second literature search; no theorem, proof or bound changed. `CHANGES_r4.md` lists every change.

## The claims

For a set A of distinct w-bit words, R(A) = {msb(x XOR y) : x ≠ y in A} is the set of bit positions at which the binary trie of A branches, and r(A) = |R(A)|. These are Fredman and Willard's distinguishing positions, also called significant or distinction bits.

**The model.**
- Word RAM with multiplication (double-word product) and no division.
- The program may hold a fixed number of constants that depend only on w, which the O(1)-time msb of Fredman and Willard uses.
- The input is N words with n distinct values, and w ≥ log N.
- All algorithms are Las Vegas (always correct). The bounds are expected times, and the space is O(N).

**The theorems.**

| Theorem | Expected time | Depends on |
|---|---|---|
| 1.1 | O(N + n(1 + log(1 + r(A)/log n))) | nothing; the proof is complete in the paper |
| 1.2 | O(N + Σ_x log(1 + ρ_x/log n)), where ρ_x counts the branching positions inside the distinguishing prefix of x | nothing |
| 1.3 (MaskSort) | words that are zero outside a known mask of μ positions: O(N + n(1 + √log(1 + μ/log n))), without compressing the words | BB1 and BB2 |
| 1.4 | every array: O(N + n(1 + √log(1 + r(A)/log n))) | BB1 and BB2 |
| 1.5 | O(N + n(1/ε + log(1 + r_m/log n))) for n ≥ n_ε | BB3, and BB2 if w ≥ ⌈log n⌉³ |

More about the theorems:
- Theorem 1.2 implies Theorem 1.1. It also contains Andersson and Nilsson's bound O(n log(B̄/log n + 2)) for one-word keys, up to a factor 3.
- In Theorem 1.5, r_m counts only the trie nodes with at least m words on each side, where m is about 2^((log n)^(1−ε))/(4 log² n).
- Theorem 1.5 is asymptotic only. Its threshold n_ε is 2^15 for ε = 1/10, but 2^441 for ε = 1/2.

**The results used without proof** (Appendix D):
- BB1: Han and Thorup's deterministic splitting theorem (FOCS 2002, Theorem 7).
- BB2: the signature sort of Andersson, Hagerup, Nilsson and Raman.
- BB3: Pagh, Pagh and Thorup's multisorting theorem, in a restricted form and under stated assumptions.

Every algorithm checks the outputs of these results, so correctness never depends on them; only time and space do.

**Scope** (Section 1.3).
- No theorem improves the worst case over all inputs.
- A gain over the best known bounds needs log n ≪ w = o(log² n loglog n), and it is at most a factor O(√(loglog n)).
- Theorems 1.1 and 1.2 gain over the bounds that rest on BB1 only if log(1 + r(A)/log n) is o(√(loglog n)). For Theorem 1.2 the condition is on the average of log(1 + ρ_x/log n).
- On the paper's families (A) and (B):
  - against the bounds that rest on BB1, the gain is a factor Θ(logloglog n);
  - against the bounds that do not, it is a factor Θ(loglog n).

**Prior art** (Sections 1.1, 1.5, 3.6, 5 and 6).
- R(A) and the facts about it are known (Fredman–Willard; Andersson–Miltersen–Thorup; Kwon et al.).
- The rank step is Andersson–Miltersen–Thorup's algorithm, with the tie rule as corrected by Vrba, Halvorsen and Griwodz.
- Ranking all words against a random sample goes back to Raman (1990), Albers–Hagerup and Král.
- Added in this revision:
  - The per-word charging of Lemma 3.11 is the analysis of prefix doubling with discarding for suffix sorting (Dementiev, Kärkkäinen, Mehnert and Sanders, ALENEX 2005 / JEA 2008, Section 4): each suffix is charged only for the iterations before its distinguishing prefix is resolved. The spine of Lemma 3.11 is the decision tree of Bentley and Yao's doubling algorithm for unbounded search (IPL 1976).
  - Sorted batches have been passed top-down through the van Emde Boas recursion, with the smallest key of each new cluster kept out of the lower level, for parallel batch insertions (Gu, Men, Shen, Sun and Wan, SPAA 2023). There all bits are halved and no ranks are carried down.
  - Buckets have been formed by the trie of a random sample (Sinha and Zobel's sampled burstsort, JEA 2005) and by variable-length prefixes with bounded counts (suffix-tree builders: Phoophakdee and Zaki, SIGMOD 2007; Tsirogiannis and Koudas, EDBT 2010). The heavy leaves and the nodes with at least m words on each side correspond to the σ-leaves and branching σ-nodes of Cole, Kopelowitz and Lewenstein's suffix trays.
  - The closest analysis to Lemma 5.2 is Woelfel's (MFCS 1999, Theorem 1(2)): the same windows, but with the multiplier uniform modulo 2^(w+τ+ℓ).
  - The z-fast trie answers one query with O(log w) probes in linear space.

What we believe is new (narrowed in this revision):
- sorting without knowing R(A), in time bounded in terms of r(A), ρ_x or r_m;
- the batched halving over branching positions that carries ranks down through weights, offsets and followers (Proposition 3.9);
- in Lemma 3.11, only the charge counted in branching positions and divided by λ, inside a batched halving; the charging technique and the spine shape are known (above);
- MaskSort, with its window-collision lemma (Lemma 5.2) for multipliers uniform in [2^(w−1), 2^w);
- the heavy-leaf splitters, the bound in r_m and Proposition 6.4.

## Where the proofs are most likely to fail (please check these first)

1. **Proposition 3.9 and Algorithm 3.6: batched ranks by halving over R(S).** The halving works top-down, with weights, offsets and followers. Check:
   - the follower step, which must come after the leaf batch;
   - the claim that a child instance is never larger than its parent (the minimum trick);
   - the space bound.

   Appendix A has the details.
2. **Lemma 3.11, the spine charging with constant 4,** and its use with the random insertion order in the proof of Theorem 1.2. Remark 3.12 shows that no constant below 3.13 works for the procedure.
3. **Lemma 2.8: the rank from the codes on any superset of R(F), plus one msb.** This is the fusion-node rank, with the corrected tie rule.
4. **Lemma 5.2: window collisions.** For ⌊ax/2^(w+τ)⌋ with a uniform in [2^(w−1), 2^w), two different classes agree in an ℓ-bit window with probability at most 8·2^(−ℓ).
   - This is the only new hashing lemma.
   - It was checked exhaustively only for w ≤ 14; the largest value found was 4·2^(−ℓ).
5. **MaskSort** (Section 5 and Appendix B). Check:
   - the window tree;
   - the verification of adjacent words;
   - the failure probability;
   - Lemma 5.5: BB1 is called only on s ≥ 4 words with w < 29³(log s)⁶. So the exponent in Han and Thorup's long-word lemma stays below 33 (Appendix D.1).
6. **Theorem 1.5** (Section 6 and Appendix C). Check:
   - the sample-trie lemmas and the bucket lemma;
   - the use of BB3 with a group bound q that can be as large as n/2 when ε is tiny. Appendix D.3 explains why only the bound n/ε, from the proof of Pagh, Pagh and Thorup's theorem, is used, and not their stated bound. It also explains how we read that proof's rounds when q > √n: their number of fields, log n/log q, then lies between one and two, and we read them with max{2, ⌊log n/log q⌋} fields.
7. **Lemma D.4: the Las Vegas form of BB2,** which simulates BB2 with a step budget and a space budget.

## Questions we would most like answered

1. Is Lemma 5.2 known, perhaps as folklore? The closest analysis we found, Woelfel's, draws the multiplier from a different range (Remark 5.3).
2. Is Han and Thorup's splitting theorem uniform in the word length? As we read the proof of their long-word lemma (Lemma 15), a dependence on its exponent could enter only through the linear term of their deterministic signature sorting (Lemma 14), which they justify by reference to an earlier paper of Han. Our calls stay in a range where the exponent is below 33.
3. Is the batched top-down halving over branching positions (Proposition 3.9) known in some form? Is the charge of Lemma 3.11, counted in branching positions inside a batched halving, known? Its charging technique and its spine are known (Dementiev et al.; Bentley and Yao).
4. Is any sorting bound known in which log U is replaced by the number of branching positions (Theorem 1.4), or by the size of a sparse mask (Theorem 1.3)?
5. Is our reading of Pagh, Pagh and Thorup's Theorem 2 right? We read it as Las Vegas, with a constant that does not depend on ε, and with at least two fields per round when q > √n (assumptions (a)–(e) of Appendix D.3).
6. Is time Ω(n log(1 + k/log n)) necessary, in the worst case over inputs with r(A) ≤ k, in a restricted model that contains halving over positions (Section 8)? We found no lower bound in terms of r(A) or any other trie parameter.

The question of the previous notes on Andersson and Nilsson's convention for repeated strings is answered. Their definition gives a string that is a prefix of another listed string (in particular a repeated string) its whole length as distinguishing prefix: Andersson and Nilsson (FOCS 1994), Section 3.1, and Nilsson's thesis, Definition 1.2. Corollary 4.4 uses this convention, and it holds for the other one as well.

## What has and has not been checked

**Checked:**
- The proofs were written, independently re-implemented and audited with substantial help from AI systems (see the paper's note on preparation).
- Deterministic Python programs, written from the text, tested the lemmas exhaustively for small word sizes and on random cases (Appendix F). This is evidence, not proof. The programs are available on request.
- Related work: AI agents searched the literature on 13 November 2026 (Theorems 1.3 and 1.4, the parameter r(A), the hash lemma) and on 14 November 2026 (per-word and heavy-node bounds, top-down halving, the hash lemma, the results used without proof, lower bounds; about 6,700 records screened, the closest works read in full). The session assistant checked the key passages and the bibliographic data itself.

**Not done:**
- a reading of the proofs by a human expert;
- any implementation at the level of machine words, or any timing;
- a check of the proofs of BB1–BB3;
- a check of the related work by a human expert. The searches were not exhaustive; Google Scholar and DBLP were not used; the bodies of Han (FAW 2015), Hagerup (STACS 1998) and Dietzfelbinger (STACS 1996) were not accessible.

---

*For the owner, not the reviewer:*

**Before sending:**
- Send only `branching_positions.pdf`, and this file if useful.
- Do not send the Han–Thorup PDF in `07_Other_Project_Files/`, which is an institutionally licensed copy.
- Check the author line ("Tal Schlezinger", taken from the 12 November draft) and the date line.
- Check the "Acknowledgements and note on preparation". It says that the results, proofs, checks and literature searches were developed with substantial help from AI systems (Claude, by Anthropic), and that no human expert has verified the proofs or the statements on related work. Revision 4 added the literature searches to this note. Change it in the `.tex` and recompile if you want different wording; many venues require such a disclosure.

**Length.** The paper has 100 pages: the main text is pp. 3–48, and the appendices take 47 pages.
- A total of about 60 pages cannot be reached with complete proofs.
- For a conference version, cut the main text to the five theorems, Sections 3 and 5.2 and an outline of the rest, and move the appendices to a full version. This is an editorial decision for you; it changes no proof.

**Project names in the paper:**

| Project name | In the paper |
|---|---|
| v59 Theorem A | Theorem 1.1 |
| v59 Theorem D | Theorem 1.2 |
| v57 Theorem O (MaskSort) | Theorem 1.3 and Algorithm B.1 |
| v57 Theorem C | Theorem 1.4 |
| v59 Theorem B′ | Theorem 1.5 and Algorithm C.1 |
| Proposition K | Proposition 3.9 |
| Lemmas K2 and K3 | Lemmas 3.10 and 3.11 |
| Proposition T | Proposition 6.4 |
| Lemmas H1 and H2 | Lemmas 5.1 and 5.2 |
| Lemma LV | Lemma D.4 |
| Draft Lemma 6 (rank from codes) | Lemma 2.8 |
| v57's mask size ρ | μ |
| v59's π_x | ρ^S_x |
| q(A), the number of varying positions | \|V(A)\| |

**Provenance and checks.**
- Revision 3 (v60): 20 AI agents wrote and audited the paper (no critical error; 3 major and 105 minor points, all fixed), and the session assistant read all of it and made revision 3. Details: `../paper_v60_branching_positions/v60_status_note.md`.
- Revision 4 (v61): a 44-agent literature search, whose report and 61 audited references are in `../theory_v61/`; the session assistant's own checks of the key passages; the session assistant's edits; an audit of the edits by three AI agents (no error in the mathematics; 3 major and 18 minor points on wording and on the description of sources, all fixed); and a recheck of the fixes by one agent (five small problems introduced by the fixes, also fixed). Details: `../theory_v61/v61_status_note.md`.
- The check programs of the writers and auditors are in `02_Source_Code/theory_v60/`. The earlier C program for Lemma 5.2 (w ≤ 14) is in `02_Source_Code/theory_v57/agent_artifacts/`.
