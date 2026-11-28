# Adaptive Integer Sorting — v60: the paper, rewritten around Theorems A, D, O, C and B′

**Status (13 November 2026).** The paper draft has been rewritten from scratch around the results of v57 and v59. The new draft is `branching_positions.pdf` / `.tex` in this folder: 97 pages, revision 3, with the title "Sorting Integers by Their Branching Positions".

It replaces the 9-page draft of 12 November 2026. That draft stays, unchanged and on hold, in `../paper_v48_branching_positions/`.

AI agents wrote and audited the new draft in three rounds. The assistant that wrote the brief then read all of it and made revision 3. **No human expert has read it.** `REVIEW_NOTES.md`, in this folder, is the cover note for a reviewer, with a section for the owner at the end.

## 0. Bottom line

**Five theorems in one paper:**

| Theorem | Project name | Expected time | Depends on |
|---|---|---|---|
| 1.1 | v59 Theorem A | O(N + n(1 + log(1 + r/log n))) | nothing |
| 1.2 | v59 Theorem D | O(N + Σ_x log(1 + ρ_x/log n)) | nothing |
| 1.3 | v57 Theorem O, MaskSort | words on a known mask of μ positions: O(N + n(1 + √log(1 + μ/log n))) | BB1 and BB2 |
| 1.4 | v57 Theorem C | O(N + n(1 + √log(1 + r/log n))) | BB1 and BB2 |
| 1.5 | v59 Theorem B′ | O(N + n(1/ε + log(1 + r_m/log n))) for n ≥ n_ε | BB3, and BB2 if w ≥ ⌈log n⌉³ |

- Theorems 1.1 and 1.2 rely on no published result without proof. The proofs of all five theorems are complete in the paper, apart from those three results (BB1–BB3).
- Theorem 1.5 is asymptotic only.
- All algorithms check the outputs of BB1–BB3, so they are always correct; only their time and space depend on BB1–BB3.

**Honest scope and prior art.** The paper states the scope that v58 established:
- no theorem improves the worst case;
- any gain needs log n ≪ w = o(log² n loglog n), and is at most √(loglog n);
- on the paper's families (A) and (B), Theorems 1.1 and 1.2 gain:
  - a factor Θ(loglog n) against the bounds that do not rest on BB1;
  - a factor Θ(logloglog n) against those that do.

It credits the parameter, the rank step and the sampling frame to their sources: Fredman–Willard, Andersson–Miltersen–Thorup with Vrba et al.'s correction, Kwon et al., Raman, Albers–Hagerup and Král. It also answers the PEXT objection (Section 1.3, "The compress instruction").

**Audits.**
- 20 agents worked on the draft. They found no critical error.
- They found 3 major points, all fixed in revision 1 (§3).
- They found 105 minor points: 58, 39 and 8 in the three rounds. All were fixed, or declined with a reason, as listed in §3.
- I read the whole paper and found no mathematical error. Revision 3 is mine: the third round's points and one sentence of the abstract.

**Length.** The paper has 97 pages: the main text is pp. 3–47, the references pp. 47–52 and the appendices pp. 52–97. The brief asked for about 60. That is not reachable with complete proofs, because the appendices alone take 46 pages. Cutting it for a conference is an editorial decision for the owner (see `REVIEW_NOTES.md`).

**Disk.** Drive C: filled up again during the run, to about 0.1 GB free. Nothing was lost (§6).

## 1. What the paper contains

| Pages | Part | Content |
|---|---|---|
| 1–2 | Abstract, contents | |
| 3–11 | 1 Introduction | branching positions and prior work; the five theorems; scope, with Table 1 of known bounds; techniques; related work |
| 11–17 | 2 Preliminaries | model; the facts on R(A); the rank from codes (Lemma 2.8); the doubling framework |
| 17–24 | 3 Batched ranks | Algorithm 3.6, Proposition 3.9; Lemma 3.10 (balanced shape) and Lemma 3.11 (spine shape) |
| 24–27 | 4 Theorems 1.1 and 1.2 | proofs and corollaries (Andersson–Nilsson, linear cases, portfolio) |
| 27–38 | 5 MaskSort and Theorem 1.4 | the monotone hash (Lemmas 5.1, 5.2); where BB1 is called (Lemma 5.5); window tree; outline of MaskSort; analysis; proofs of 1.3 and 1.4 |
| 38–41 | 6 Heavy positions, Theorem 1.5 | R_m; outline of the heavy-leaf algorithm; threshold; corollaries; Proposition 6.4 (no splitters do better) |
| 41–44 | 7 Examples | the GF(2) baseline (Proposition 7.1); families (A)–(D); Table 2; translation (Example 7.5) |
| 44–47 | 8 Discussion | what the results do and do not give; open problems; questions for experts |
| 47 | Acknowledgements | note on preparation: AI assistance disclosed; no human expert has verified the proofs |
| 47–52 | References | 83 entries |
| 52–97 | Appendices A–F | deferred proofs: A for Sections 2–4, B for MaskSort, C for Section 6, D for BB1–BB3 and Lemma D.4, E for Section 7, F machine checks |

## 2. What changed relative to the sources

**Renamings.** The paper uses new names for several project objects:
- v57's mask size ρ is μ;
- v59's π_x is ρ^S_x;
- q(A) is |V(A)|;
- v57's MaskSort and v59's B′ algorithm are Algorithms B.1 and C.1.

`REVIEW_NOTES.md` has the full table.

**Merged.** v57's Lemma LV and the BB1/BB2 statements now share one appendix with BB3 (Appendix D). The model is unified: no division, with Fredman–Willard's word-size constants.

**Corrected from the old draft and from v56's corrected copy:**
- Theorem 10's hypothesis r ≤ √n/loglog n is gone.
- The doubling bound is Σ n_{i+1} < 3n; the old draft's "≤ 2n" was false.
- The random-keys proposition now uses τ = ⌊3 log N⌋. The old per-pair bound n^(−3) fails when 3 log n is not an integer.
- In family (A), every key has a long distinguishing prefix, not "at least half". The gap is "quadratically", not "exponentially", smaller.
- The GF(2) baseline is stated with "expected" time.
- Remark 2.5 covers all three cases of inserting one word.
- The predecessor remark now carries the conditions of Pătraşcu–Thorup 2006.

**Literature claims dropped or narrowed.**
- The claim that Kirkpatrick–Reisch "keeps all levels" (not linear space) was unsupported and is removed; the paper now credits linear space with hashing to Andersson–Nilsson.
- The AFK84 claim, whose source was never read, is left out.

## 3. How it was written and checked

1. **Brief.** I wrote the brief, `02_Source_Code/theory_v60/SPEC.md`. It holds the outline, the authoritative theorem statements, the reserved symbols, the old-draft fixes, the claims policy and the pitfalls.
2. **Writers (5 in parallel).**
   - Core: Sections 2–4 and Appendix A.
   - Mask: Section 5 and Appendices B and D.1–D.2.
   - Heavy: Section 6 and Appendices C and D.3.
   - Examples: Section 7.
   - Intro: the abstract, Sections 1 and 8, and the references.

   Each writer re-derived its part from v57/v59 and ran its own check scripts.
3. **Editor.** It assembled revision 0 (96 pages), harmonised the notation and checked the cross-references.
4. **Audit 1 (8 agents).** Four checked correctness section by section, one checked the literature claims, one gave a referee's reading, and two re-implemented Sections 2–4, 5 and 6 from the text alone.
   - They made 61 findings, 3 of them major:
     - (literature) Section 1.4 and Section 3 said that Kirkpatrick–Reisch's bottom-up recursion "keeps all levels". The sources say the opposite: it runs in linear space with hashing. The claim was removed.
     - (referee) The paper was too long, with 55 pages of main text. Revision 1 cut the main text to 47 pages by moving proofs and the full MaskSort to the appendices.
     - (referee) The paper did not compare Theorems 1.1 and 1.2 with the best known bounds in the window where a gain is possible. Section 1.3, the abstract and Section 8 now state the conditions: o(√(loglog n)) against Han–Thorup, and the BBN14 §6 analogue.
   - Repair 1 made 47 changes covering all 61 findings. It declined parts of 5 of them:
     - the length target of about 30 pages;
     - keeping Theorem 1.5 among the main theorems, which the brief requires;
     - renaming letters that are declared locally;
     - a page range that could not be checked;
     - a simplification of Theorem 1.5 that would change the algorithm.
5. **Audit 2 (3 agents).** A fresh referee, a verifier of revision 1's fixes and a line-by-line proofreader made 39 minor findings. Repair 2 made 27 changes covering them. It declined parts of 3: the length, keeping the proofs of Lemmas 5.1 and 5.2 in the main text as the brief requires, and some local letters.
6. **Audit 3 (1 agent).** It verified revision 2's fixes and found 8 minor points (see `02_Source_Code/theory_v60/paper_source/CHANGES_r3.txt`):
   - two table rows not marked "rests on BB1";
   - a letter clash in Section 1.5 and one in Remark 2.5;
   - κ_x used in Section 6 without a definition there;
   - Section 6 claiming to prove Theorem 1.5;
   - a wording slip about BB2;
   - one label prefix;
   - the length (recorded, not changed).
7. **My reading and revision 3.** I read the whole of revision 2: the main text, all appendices and the machine-check summary.
   - I re-derived or recomputed:
     - the theorem statements against v57/v59, and the scope arithmetic;
     - the balanced-tree example (0.996 and 0.977) and the near-tight spine family;
     - the arithmetic of Lemma 5.2's proof;
     - the MaskSort example;
     - the examples of Section 7 and their proofs in Appendix E (the GF(2) elimination, Lemma 7.2(c), the random-words bound);
     - all of Appendix C:
       - the counting proof of r_m ≤ n/m − 1 and the sample-trie lemma;
       - the parameters, and the threshold lemma with twelve of the thirteen entries of Table 3 recomputed;
       - the splitter, bucket, order and run lemmas, Proposition 6.4(a), and the proof of Theorem 1.5 with its 9-pass radix bound;
     - Appendix D:
       - the BB1 regime arithmetic, including the numbers in Remark D.2;
       - BB2's hypothesis and time bound for w ≥ (log n)³, and Lemma D.4;
       - the two inequalities that relate BB3's form to its source, and the q = 2^39 example.

     I found no mathematical error.
   - The third audit's eight points were right. Revision 3 fixes seven of them and splits the abstract's last sentence; the eighth, the length, is recorded for the owner. No statement changed in substance.
   - Revision 3 compiles with 0 warnings and 0 overfull boxes, and the single-file version builds the same 97-page PDF.
8. **Machine checks** (Appendix F). Deterministic Python programs, written from the text, ran exhaustive checks for small word sizes and random checks. They prove nothing and time nothing. They include:
   - the rank-from-codes lemma on all cases with w ≤ 4;
   - two independent implementations of the halving procedure (8,000 runs);
   - Lemma 5.1 exhaustively for w ≤ 7 and Lemma 5.2 for w ≤ 9 (w ≤ 14 by v57's C program);
   - 5,544 runs of MaskSort;
   - the thresholds n_ε exactly;
   - Lemma 6.1 on all 65,535 sets with w = 4;
   - 700 runs of a scaled-down Algorithm C.1;
   - the example families.

   The scripts are with the agent folders in `02_Source_Code/theory_v60/`.

## 4. Errors the writers found in the sources

None is in a theorem of v57 or v59.

| Source | Point | In v60 |
|---|---|---|
| v56 corrected copy, the remark on inserting a word | stated only for a word between two words of the set | Remark 2.5 covers all three cases |
| Old draft, Proposition 11 (random keys) | the per-pair bound n^(−3) fails when 3 log n is not an integer (n = 5) | fixed with τ = ⌊3 log N⌋ |
| Old draft, family (A) | "at least half" should be "every key"; "exponentially" should be "quadratically" | fixed |
| v56 corrected copy, GF(2) baseline | "expected" missing; a rebuild costs O(2^s) | stated with expected time |
| v58 report, related work | a claim about AFK84, whose text was never read | left out |
| v58 report, related work | "Han–Thorup is the best bound for shorter words", but BBN14 §6 is better in part of the window | Section 1.3 compares with the better of the two |
| v56 corrected copy, predecessor remark | the Θ(loglog n) bound of Pătraşcu–Thorup 2006 was stated without its conditions | qualifiers added (deterministic queries, word length equal to key length) |
| v57, Lemma H1(c1) and a sharpness sentence | "integers" should be "words"; the sharpness example holds for some pairs only | fixed; an explicit pair is named |
| references.json | diacritics missing in two author names | normalised in the bibliography |

## 5. Not verified, and risks

1. **No human has read the paper.** The agents and I share a model family and may share blind spots. Revision 3 was not audited by another agent; its changes are small and listed in `CHANGES_r3.txt`.
2. **BB1–BB3 are not re-proved.**
   - Han–Thorup's Theorem 7 is used for every word length as stated. Our calls stay where its long-word lemma has an exponent below 33.
   - BB2 is converted to Las Vegas form in Lemma D.4.
   - BB3 is used in a restricted form under five stated assumptions (Appendix D.3). Its proof was not checked.
3. **Novelty** is established only as far as v58 searched. v58 searched for C, O and the parameter, but not for per-word or heavy-node bounds, or for top-down halving.
4. **No word-level implementation, and no timing.** The constants in the proofs are large.
5. **Readings beyond v58 that the text hedges:**
   - that BB1 uses no division (Appendix D.1);
   - Andersson–Nilsson's convention for repeated strings (Corollary 4.4).

   Both are among the questions for experts.
6. **One letter reused locally.** Appendix C uses H for two local objects, bucket intervals in C.5 and a trie-node interval in C.6. It is harmless and was not renamed.

## 6. Disk incident during the run

Drive C: fell from 7 GB free to between 16 and 100 MB for most of the 5.7-hour run.

- **Cause.** A check script of the adversarial auditor of Sections 2–4 and 6 (`t7_numeric.py`, kept in `agent_artifacts/audit1_adv_core/`) tried to build an astronomically large integer. It committed about 23–25 GB of memory, and Windows grew its page file on C: (11.2 GB allocated afterwards).
- **Damage.** None to the work: the run's output file is complete. One record is missing from the run's journal.
- **What I did.** I deleted only this session's old scratch folders (about 250 MB). At the end, C: had about 0.37 GB free.
- **Recommendation.** Restart the computer, which shrinks the page file. Moving the page file entirely to D: is the owner's decision.

## 7. Files

**In this folder:**
- `branching_positions.tex`: the paper, revision 3, as a single file. Build it with `latexmk -pdf branching_positions.tex`.
- `branching_positions.pdf`: the compiled paper.
- `REVIEW_NOTES.md`: the cover note for a reviewer, with the owner's section at the end.
- `v60_status_note.md`: this file.

**In `02_Source_Code/theory_v60/`:**
- `SPEC.md`: the brief.
- `paper_v60_workflow.js`: the workflow script.
- `workflow_result.json`: the run's log, and all 20 agents' returned texts.
- `shared/`: the shared preamble and the harness used by the writers.
- `paper_source/`: revision 3 as separate files, with:
  - `tools/flatten.py`, `tools/check_refs.py` and `tools/make_r3.py`;
  - `CHANGES_r3.txt` and `diff_r2_r3.txt`.
- `agent_artifacts/`, preserved as produced and **unreviewed**:
  - `w_core/`, `w_mask/`, `w_heavy/`, `w_examples/`, `w_intro/`: the writers' fragments and check scripts;
  - `paper/`, `paper_r1/`, `paper_r2/`: revisions 0–2, as separate files and single files, with the editor's and repairers' tools, change logs and diffs;
  - `audit1_*`, `audit2_*`, `audit3_fixes/`: the twelve auditors' scripts and outputs.

  PDFs, LaTeX build files and Python caches were not copied.
- `my_checks/`: my scripts and notes:
  - `dump60.py`, `counts60.py` and `majors60.py`, with their outputs (`v60_writers_editor.txt` and `v60_findings.txt` hold all findings, repairs and rejections in compact form);
  - `make_r3.py`;
  - `my_reading_notes.txt`;
  - `save_v60.py` and `update_manifest_v60.py`.
