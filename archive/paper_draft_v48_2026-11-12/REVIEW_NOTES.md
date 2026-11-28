# Notes for a reviewer: "Sorting Integers by Their Branching Positions"

> **SUPERSEDED (v60, 13 November 2026): do not send this draft.** The paper has been rewritten around v59's Theorems A and D (unconditional), v57's Theorems O and C and v59's Theorem B′. The new draft has 97 pages, revision 3. It and its own review notes are in `../paper_v60_branching_positions/` (start with `v60_status_note.md`). This folder is kept unchanged as a record.

> **ON HOLD (v56, 12 November 2026): do not send this draft yet.** An exploration found that (1) the parameter and Lemmas 3–4 are published prior art ("distinction bit positions", Kwon et al., arXiv:2009.11543); (2) the main bound improves from O(n(1 + r/log n)) to O(n(1 + log(1 + r/log n))) and very probably to O(n(1 + √log(1 + r/log n))); (3) the examples and several small statements need correcting. See `../theory_v56/v56_directions_report.md`. Since v57 (13 November 2026) the √log bound has a written, agent-audited proof: `../theory_v57/v57_status_note.md`. The v58 literature search (`../theory_v58/v58_status_note.md`, §3) lists further prior art the draft must cite: Andersson–Miltersen–Thorup's significant bit positions and rank algorithm with its 2014 correction, Raman 1990, Albers–Hagerup 1997, Král 2021, Ferguson's distinction bits and Kwon et al.'s journal version. Since v59 (13 November 2026) the bounds A (log form), D (per key) and B′ (heavy nodes) of v56 have written, agent-audited proofs, with A and D unconditional: `../theory_v59/v59_status_note.md`. The checklist below still refers to the 9-page draft as it stands.

**File:** `branching_positions.pdf` (9 pages); source in `branching_positions.tex`.

## The claim in one paragraph

Let r(A) be the number of distinct bit positions at which the binary trie of the keys branches, i.e. distinct values of msb(x XOR y). On the word RAM with multiplication:
- keys with r(A) ≤ c log n are sorted in expected O(n) time, for any word size;
- in general, sorting takes expected O(n(1 + r(A)/log n)) time when r(A) ≤ √n / log log n.

The algorithm sorts a random n/log n sample by comparisons and inserts the remaining keys in doubling rounds. In each round, every new key's exact rank in the current sorted set S comes from codes on R(S), using the fusion-tree fix-up. The ranks are computed for all new keys together, by radix-sorting the codes. Buckets are finished by insertion sort, and the doubling makes their expected quadratic mass linear.

## Where the proofs are most likely to fail (please check these first)

1. **Lemma 6 (rank via codes on R(S) plus one msb).** This is the Fredman–Willard fusion-node search, applied to an arbitrary set S with P = R(S) exactly. Part (a) uses δ(s, x) = δ(s, b) ∈ P for s outside the interval I. Is that enough when S contains elements on both sides of I?
2. **Lemma 7 (batching).** Codes have at most |P| ≤ w bits, so they fit in a word. The radix digit size is ⌊log₂(N + k)⌋.
3. **Lemma 8 (doubling buckets).** It uses S_i being a uniform k-subset of S_{i+1}, conditional on the set S_{i+1}, and the window bound ∏(N−k−t)/(N−t) ≤ 2^(−g).
4. **Theorem 9.** The digit size satisfies ⌊log₂ n_{i+1}⌋ ≥ ½ log₂ n, because n_{i+1} ≥ n/log₂ n and n ≥ 16.
5. **Theorem 10's hypothesis r(A) ≤ √n/log log n.** It only pays for the extraction tables (b = ½ log₂ n). Is there an extraction primitive that removes it?
6. **Corollary 13.** For r(A) > √n/log log n, it relies on Han–Thorup's Lemma 4 giving linear time when w ≥ (log n)³.

## Questions we would most like answered

- **Novelty.** Is the bound O(n(1 + r/log n)), or the linear-time class r = O(log n), already known in some form? Possible places: folklore around fusion trees, exponential search trees, Hagerup's STACS'98 survey, or string-sorting work on distinguishing prefixes.
- **Lower bound.** Is Ω(n·r/log n) necessary for some natural restricted class of algorithms?
- **Local refinements.** Is a "local r" along a trie decomposition promising? Or does it inevitably reduce to Han–Thorup's splitting?

## What has and has not been checked

- **Checked by a reference implementation** (Python, logic and operation counts only; available on request):
  - the rank lemma, exhaustively at w = 4, plus about 100k random cases;
  - the projection and adjacency lemmas;
  - correctness of the full algorithm on structured families and random inputs;
  - bucket mass (2.3–2.7 per key, against the bound 4).
- **Not done:**
  - an independent proof audit;
  - an exhaustive literature search;
  - any native implementation or benchmark.

---
*For the owner, not the reviewer:* send only `branching_positions.pdf`, and this file if useful. Do not send the Han–Thorup PDF in `07_Other_Project_Files/`, which is an institutionally licensed copy. Fill in the author line in the `.tex` file and recompile with `latexmk -pdf branching_positions.tex` before sending.
