> **SUPERSEDED on 14 November 2026** by revision 4 in `../paper_v61_branching_positions/` (see its `REVIEW_NOTES.md` and `CHANGES_r4.md`). Do not send this revision.
>
> The list "What we believe is new" below is out of date. The per-word charging of Lemma 3.11 is a published technique (Dementiev et al., prefix doubling with discarding), and its spine is Bentley–Yao's unbounded search. Top-down batches in the van Emde Boas recursion and sample-built bucket tries are also known. See `../theory_v61/v61_status_note.md`.

# Notes for a reviewer: "Sorting Integers by Their Branching Positions" (draft of 13 November 2026)

**File:** `branching_positions.pdf`, 97 pages:
- main text, pp. 3–47;
- references, pp. 47–52;
- appendices with the complete proofs, pp. 52–97.

The source is the single file `branching_positions.tex`; build it with `latexmk -pdf branching_positions.tex`. This draft replaces the 9-page draft of 12 November 2026 with the same title.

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

**Prior art** (Sections 1.1 and 1.5).
- R(A) and the facts about it are known (Fredman–Willard; Andersson–Miltersen–Thorup; Kwon et al.).
- The rank step is Andersson–Miltersen–Thorup's algorithm, with the tie rule as corrected by Vrba, Halvorsen and Griwodz.
- Ranking all words against a random sample goes back to Raman (1990), Albers–Hagerup and Král.

What we believe is new:
- sorting without knowing R(A), in time bounded in terms of r(A), ρ_x or r_m;
- the top-down halving over branching positions (Proposition 3.9);
- the per-word charging (Lemma 3.11);
- MaskSort, with its window-collision lemma (Lemma 5.2).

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
   - the use of BB3 with a group bound q that can be as large as n/2 when ε is tiny. Appendix D.3 explains why only the bound n/ε, from the proof of Pagh, Pagh and Thorup's theorem, is used, and not their stated bound.
7. **Lemma D.4: the Las Vegas form of BB2,** which simulates BB2 with a step budget and a space budget.

## Questions we would most like answered

1. Is Lemma 5.2 known, perhaps as folklore?
2. Is Han and Thorup's splitting theorem uniform in the word length? The proof of their long-word lemma (Lemma 15) does not say so. Our calls stay in a range where its exponent is below 33.
3. Are the top-down halving over branching positions (Proposition 3.9) or the per-word charging (Lemma 3.11) known in some form?
4. Is any sorting bound known in which log U is replaced by the number of branching positions (Theorem 1.4), or by the size of a sparse mask (Theorem 1.3)?
5. Is our reading of Pagh, Pagh and Thorup's Theorem 2 right? We read it as Las Vegas, with a constant that does not depend on ε (assumptions (a)–(e) of Appendix D.3).
6. Does Corollary 4.4 apply Andersson and Nilsson's convention for repeated strings correctly?
7. Is time Ω(n log(1 + k/log n)) necessary, in the worst case over inputs with r(A) ≤ k, in a restricted model that contains halving over positions (Section 8)?

## What has and has not been checked

**Checked:**
- The proofs were written, independently re-implemented and audited with substantial help from AI systems (see the paper's note on preparation).
- Deterministic Python programs, written from the text, tested the lemmas exhaustively for small word sizes and on random cases (Appendix F). This is evidence, not proof. The programs are available on request.

**Not done:**
- a reading of the proofs by a human expert;
- any implementation at the level of machine words, or any timing;
- a check of the proofs of BB1–BB3;
- a literature search for per-word (ρ_x) or heavy-node (r_m) bounds, or for top-down halving over positions. The search of 13 November 2026 covered Theorems 1.3 and 1.4 and the parameter r(A).

---

*For the owner, not the reviewer:*

**Before sending:**
- Send only `branching_positions.pdf`, and this file if useful.
- Do not send the Han–Thorup PDF in `07_Other_Project_Files/`, which is an institutionally licensed copy.
- Check the author line ("Tal Schlezinger", taken from the 12 November draft) and the date line.
- Check the "Acknowledgements and note on preparation". It says that the results, proofs and checks were developed with substantial help from AI systems (Claude, by Anthropic), and that no human expert has verified the proofs. Change it in the `.tex` and recompile if you want different wording; many venues require such a disclosure.

**Length.** The paper has 97 pages: the main text is pp. 3–47, and the appendices take 46 pages.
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

**Provenance and checks.** Full details are in `v60_status_note.md` in this folder. In short:
- 20 AI agents took part: 5 writers, an editor, 12 auditors in three rounds and 2 repairers.
- They found no critical error. They found 3 major points, all fixed in revision 1:
  - an unsupported claim about the space used by Kirkpatrick and Reisch's algorithm;
  - the length;
  - a missing comparison with the best known bounds.
- They found 105 minor points, all fixed or answered.
- The session assistant read the whole paper and made revision 3.
- The check programs of the writers and auditors are in `02_Source_Code/theory_v60/`. The earlier C program for Lemma 5.2 (w ≤ 14) is in `02_Source_Code/theory_v57/agent_artifacts/`.
