# Linear-time integer sorting on the word RAM: research notes (open problem)

> **This is an open problem. No solution is claimed.**
> This repository records an attempt to make progress on it, including the partial results, the
> many approaches that failed, and why they failed. None of the proofs here has been checked by a
> human expert or refereed. Most of the text, proofs and code were written by AI systems under the
> owner's direction; see [How this was produced](#how-this-was-produced).

## The question

Can n integers, each stored in one w-bit machine word, be sorted in **expected O(n) time** on the
word RAM, **for every input and every word size w ≥ log n**? Here the expectation is over the
algorithm's own random choices only. The input is fixed, possibly adversarial, and no input
distribution is assumed.

**Why it is open.** Linear time is known at the two ends of the word-size range:

- for w = O(log n), radix sort is linear;
- for w = Ω(log² n · log log n), Belazzougui, Brodal and Nielsen [BBN14] give expected linear time,
  improving the threshold w ≥ (log n)^(2+ε) of signature sort [AHNR98].

In between, the best general bound is Han and Thorup's expected O(n √(log log n)) time in linear space
[HT02], more precisely O(n √(log(w / log n))). The best deterministic bound is O(n log log n) [Han04].
No linear-time algorithm and no matching lower bound are known for log n ≪ w = o(log² n log log n).

## The model

- **Word RAM** with word size w ≥ log n. Unit-cost addition, subtraction, multiplication (including
  the double-word product), shifts, bitwise AND/OR/XOR and comparisons, plus random words. Division
  is not used.
- A fixed number of constants depending only on w is allowed, as needed for the O(1)-time most
  significant bit of Fredman and Willard [FW93].
- Space O(n) words. Algorithms are **Las Vegas**: always correct, with expected running time.
- The target is the worst case over inputs of the expected time. The project used random input
  families (RSUH, RSUH-T below) **only as test cases**: a bound on average over a family is not a
  solution and is never reported as one.

## Repository layout

| Path | Contents |
|---|---|
| [`paper/`](paper/) | **Latest paper revision** (revision 4, 14 Nov 2026): "Sorting Integers by Their Branching Positions", 100 pp. (`.tex`, `.pdf`), reviewer notes and change log. These are partial, input-sensitive bounds, not the open problem. |
| [`verification/lean/`](verification/lean/) | 45 Lean 4 files (most use Mathlib) that machine-check deterministic lemmas (bit identities, order and counting facts), with recheck scripts and logs. They check no running time and no probability bound. |
| [`verification/paper_checks_v59/`](verification/paper_checks_v59/) | Python checks for the paper's Theorems 1.1, 1.2 and 1.5 (Proposition K, Lemmas K2/K3, B′, numerics). `run_all_checks.py` runs them all (about 9 min); stored outputs are `out_*.txt`. |
| [`verification/masksort_checks_v57/`](verification/masksort_checks_v57/) | Reference implementation and tests of MaskSort and Theorem 1.4, plus the hash-collision check for Lemma 5.2. |
| [`verification/key_families/`](verification/key_families/) | Generators of the key families used by those tests. |
| [`notes/`](notes/) | Claim library (one card per claim, with status and scope), the claims ledger through v65, and status notes of the main exploration runs. |
| [`archive/`](archive/) | Superseded paper revisions (revision 3 and the 9-page v48 draft). Do not cite them. |

The working archive, about 150 MB, is not published: about 120 dated runs, agent transcripts,
native C++ benchmark code and run logs. Links in `notes/` that point outside this repository refer
to that archive.

## Directions explored, and what happened

The labels used here: **proved here** means a proof was written in this project and checked by AI
reviewers only, with no human check and no refereeing. **Known** means a published result.
**Restricted** means a lower bound that holds only in a stated, limited model of computation, not on
the full word RAM.

### 1. Input-sensitive bounds via branching positions (paper, revisions 1–4)

For a set A of distinct words let R(A) = {msb(x ⊕ y) : x ≠ y ∈ A}, the bit positions where the
binary trie of A branches, and r(A) = |R(A)|. These are Fredman–Willard's distinguishing positions
[FW93, AMT99]; the parameter itself is prior art [Kwon20]. The paper sorts without knowing R(A):

- *Proved here, unconditional:* expected O(N + n(1 + log(1 + r(A)/log n))) time (Thm 1.1), and a
  per-key refinement O(N + Σ_x log(1 + ρ_x/log n)) (Thm 1.2). Thm 1.2 contains Andersson–Nilsson's
  bound [AN94] up to a factor 3.
- *Proved here, conditional on known results* (Han–Thorup's splitting theorem [HT02, Thm 7],
  signature sort [AHNR98] and Pagh–Pagh–Thorup's multisorting [PPT04], used as black boxes):
  O(N + n(1 + √log(1 + r(A)/log n))) for every array (Thm 1.4), MaskSort for words supported on a known
  mask (Thm 1.3), and a heavy-node bound (Thm 1.5, asymptotic only).
- The core is a top-down, linear-space form of Kirkpatrick–Reisch halving [KR84] over the branching
  positions.

**Why this does not solve the problem.** r(A) can be as large as w, and then these bounds are no better
than [HT02]. A gain over known bounds needs log n ≪ w = o(log² n log log n), is at most a factor
O(√(log log n)), and needs the branching positions to be sparse. No theorem improves the worst case.

### 2. "How big is the hard part?" and order-preserving compression (v62, owner's ideas)

- *Proved here:* uniformly random keys are linear for every w, so they have no hard part. w − r(A)
  does not measure hardness.
- *Proved here:* mapping keys monotonically to O(log n)-bit codes with small collision groups is
  **equivalent to sorting** in this setting. It is a reformulation, not a shortcut. It amounts to
  batched predecessor search among splitters, and per-key O(1) predecessor search is impossible in
  the middle range of w [PT06], so the codes cannot be computed key by key.
- Sparse-block sorting makes several structured families linear, but no peeler succeeded on the
  random family RSUH.

### 3. Hard test families: RSUH and RSUH-T (v63–v65)

- *Proved here:* RSUH (random hierarchical offsets with pseudo-random fills) is sortable in expected
  O(n) by four separate algorithms, so it is not a hard witness.
- RSUH-T adds private random bits below each key's deepest band, with L ≈ ½ log log n scales in the
  test regime. *Proved here:* O(n log L) unconditionally, by packed band descent (one multiplication
  gathers a row's band digits, then a shift-and-mask transpose).
- *Restricted:* in a model containing the whole known toolbox (rank splits, signature rounds,
  packed routing priced by its real steps), every algorithm needs about n(log L − log log L) on
  RSUH-T, i.e. Ω(n(log L − log log L)) (Theorem U). The log L factor was not removed.
- *Proved here:* appending private bits to every key preserves order, so "tail-isolated" inputs are
  as hard as all inputs. RSUH-T is probably not a hardest instance: if it were at least as hard as
  every maximum-entropy instance, all of those would sort in O(n log log(w/log n)), which would
  improve [HT02].

### 4. Routing, packed exchanges and shared buffers (v66–v82)

These were attempts to move keys of many units together through packed words, buffers and pages
with all costs paid. Several worked on structured or aligned inputs. **They failed on broad random
shuffles:** scalar admissions or the surviving tail cost nearly one write per record per level.
*Restricted:* a flat-bank lower bound shows that a schedule recreating fixed chronological panels
cannot reach the packed budget.

### 5. Recognition, prediction, checkpoints and compression codes (v83–v101)

- *Proved here:* linear-time specialists for designed fixed-input classes, and a "two-path" lemma: a
  checked fast path plus contraction of the residual gives linear total work.
- *Restricted:* on the broad RSUH-T law, short shared windows, short affine codes and adaptive
  short probes need Ω(nL) queries or Ω(n log n) extra reply bits for constant coverage, each in its
  stated interface. This is why no cheap prediction step was found.
- The owner's reversible per-group compression (v92) and retained-sample (v95) schemes were
  formalized. Both reduce to a missing progress bound on persistent hard residual records.

### 6. Packed dispatch and the global response join (v102–v108, v120–v121)

- *Proved here, conditionally:* payload movement, crops and final writes cost O(n) given packed
  metadata (v104). The problem reduces to a **global packed response join**, in which each record
  obtains its next routing answer in amortized O(1/L) words per round.
- Every fully charged construction found costs about n·μ·L³/2^L (μ is the band width). That is linear
  only where w ≥ log² n log log n, which is the regime already covered by [BBN14].
- *Proved here:* a probability gap. An expected-linear attempt plus a timeout and a comparison-sort
  fallback need not have linear mean.
- v121 proposes, informally, a composition with linear word work for a public-parity subfamily.
  Its full implementation and an independent audit are **missing**.

### 7. Practical engineering (v1–v47, v109–v120)

These are adaptive native sorters with exact verification and fallback. They are useful on structured
wide keys and often slower than Google Highway's VQSort. They have Θ(nL) routing work and give no
asymptotic result. They are not included here.

## Known results used

- [AHNR98] A. Andersson, T. Hagerup, S. Nilsson, R. Raman. Sorting in linear time? *JCSS* 57(1):74–93, 1998.
- [AMT99] A. Andersson, P. B. Miltersen, M. Thorup. Fusion trees can be implemented with AC⁰ instructions only. *TCS* 215:337–344, 1999.
- [AN94] A. Andersson, S. Nilsson. A new efficient radix sort. *FOCS 1994*, 714–721.
- [BBN14] D. Belazzougui, G. S. Brodal, J. S. Nielsen. Expected linear time sorting for word size Ω(log² n log log n). *SWAT 2014*, LNCS 8503, 26–37.
- [FW93] M. L. Fredman, D. E. Willard. Surpassing the information theoretic bound with fusion trees. *JCSS* 47(3):424–436, 1993.
- [Han04] Y. Han. Deterministic sorting in O(n log log n) time and linear space. *J. Algorithms* 50(1):96–105, 2004.
- [HT02] Y. Han, M. Thorup. Integer sorting in O(n √(log log n)) expected time and linear space. *FOCS 2002*, 135–144.
- [KR84] D. Kirkpatrick, S. Reisch. Upper bounds for sorting integers on random access machines. *TCS* 28(3):263–276, 1984.
- [Kwon20] Y. Kwon, C. Ryu, S. K. Cha, A. H. Lee, K. Park, B. Moon. Compressed key sort and fast index reconstruction. arXiv:2009.11543, 2020.
- [PPT04] A. Pagh, R. Pagh, M. Thorup. On adaptive integer sorting. *ESA 2004*, LNCS 3221, 556–567.
- [PT06] M. Pătraşcu, M. Thorup. Time-space trade-offs for predecessor search. *STOC 2006*, 232–240.

The paper's bibliography (`paper/branching_positions.tex`) has the full list, with the theorem
numbers used.

## Open subproblems now targeted

1. **The forward half of the response join.** Turn fresh digits into a routing record at amortized
   O(n/L) word work per round when μ ≫ 2^L. Returning answers along a recorded routing is cheap;
   building the record is the open core.
2. **A large-gap cached bridge without a supplied descriptor table**, with every inactive transport
   and merge paid (open since v120).
3. **Implement and audit the v121 composition** at growing capacity, or find where it fails.
4. **Question NS:** can packed routing gain by putting keys of *different* units in one word? The
   restricted lower bounds above assume it cannot.
5. **Remove the log L factor on RSUH-T**, or prove Θ(n log L) in a model strictly stronger than
   Theorem U's. This is a test case only.
6. Throughout, **keep the universal target**: expected O(n) for every fixed input and every w in
   the gap range log n ≪ w = o(log² n log log n).

## How this was produced

- The **owner (Tal Schlezinger)** set the question and the every-input scope. The owner chose the
  directions and test families, proposed specific ideas (§2, the v92 compression codes, the v95
  retained samples), asked for audits and literature searches, and made the decisions recorded in
  the notes.
- **AI systems wrote essentially all of the text, proofs and code.** That is ChatGPT for v1–v47 and
  Claude (Anthropic) for v48–v65, followed by alternating turns of Claude and Codex (OpenAI), each
  auditing the other.
- AI agents ran the checks, the multi-agent audits and the literature searches. **No human expert has
  verified any proof or any statement on related work.** Error reports and pointers to related work
  are welcome; open an issue.
