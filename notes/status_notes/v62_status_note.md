# v62 status note: how big is the hard part, and can order-preserving compression close the gap? (14 November 2026)

## 1. The request

After paper revision 4 (v61), the owner asked for two explorations before moving on, and for any other ideas, from the paper or new:

1. **Estimate the size of the problematic part.**
   - (a) Under uniform keys, accept that a 1/log n fraction of keys is unexploitable and save the rest; perhaps describe the hard part by the difference between r and w.
   - (b) If the distribution is not uniform, there must be bits to manipulate.
2. **Order-preserving compression.** Map each key to O(log n) bits with x > y ⇒ C(x) ≥ C(y). Collisions are acceptable if (i) each collision group is a closed range and (ii) the keys left in collision groups total about n/log n, which can then be sorted.

## 2. The run

- Workflow `wf_dddda2bc-d71`, 108 AI agents, about 3 h 41 min, no agent failed. Script and full result: `02_Source_Code/theory_v62/`.
- **Ten explorers:** uniform, hardcore, compress, reduction, hybrid, dichotomy, signature, lowerbound, wild_algo, parameter. Each wrote a full note and returned claims with a status (proved, proof_sketch, experimental, conjecture, known_result, refuted_idea).
- **Verification.** About 52 important claims went to one or two skeptics (lenses: proof, counterexample, replicate), each asked to refute.
  - No claim got the verdict "fails".
  - Most got "holds with fixes". Several fixes change constants, regimes or scope.
- **A completeness critic** named three weak points. Three gap explorers (gap_finishing_lemma, gap_rsu_measure, gap_peeler_attack) addressed them, and their claims were verified the same way.
- **A synthesizer** wrote `v62_exploration_report.md`. The 13 explorer notes are in `explorer_notes/`.
- **Rules** (`02_Source_Code/theory_v62/BRIEF.md`):
  - Python only, small sizes (n ≤ 2^16).
  - Web snippets only, no PDF downloads, no owner or paper names in queries.
  - Nothing written under the project folder during the run.
- **Memory.** The machine has 7.2 GB of RAM. Agent scripts twice pushed free memory near zero.
  - The session assistant stopped one script by hand.
  - It then ran a guard (`02_Source_Code/theory_v62/memory_guard.ps1`) that stopped any of this run's Python scripts above 1.5 GB. It stopped seven scripts; see `memory_guard_log.txt`.
  - The agents re-ran smaller versions. No result depends on a stopped script.

## 3. Answers to the owner's ideas

All proofs are AI-written and AI-checked. None has been checked by a human.

### Idea 1(a): uniform keys, r versus w

- **Uniform keys have no hard part to save.** They are linear for every w.
  - The keys whose distinguishing prefix is longer than log n + log log n are at most about 2/log n of the input.
  - Theorem D already pays for them at no extra cost (uniform F3, verified with constant fixes).
- **w − r does not measure hardness. This is proved.** Inserting unused bit positions changes w − r at will and leaves everything else unchanged: r, ρ_x, the bounds of Theorems A, D, C and B′, and the best prefix-cut cost (parameter F3, verified).
- Two inputs can have the same n, w and r, inside the middle regime, while Theorem D costs O(n) on one and Θ(n log(r/log n)) on the other (uniform F4, verified in corrected form).
- On the hard families, no small set of keys carries the difficulty. Padding with easy keys shows that "a constant fraction is cheap" proves nothing; the fraction must hold on every subset that can arise (hardcore F2).
- **Two equivalences (verified, corrected forms).**
  - Sorting i.i.d. draws from every uniform-on-a-set distribution in linear time is equivalent to the goal (uniform F1).
  - Bounded density is equivalent to word length log n + Δ, so the bounded-density problem is the open middle regime again when w = Θ(log n + Δ) (uniform F2).

### Idea 1(b): non-uniform inputs, bits to manipulate

- **This works on every structured family the project had.** New linear-time results:
  - **Sparse-block sorting** (gap_peeler SB with Lemma C′, proved, verified). Keys with at most k nonzero f-bit blocks, with few block patterns (log₂ N_k ≤ λ/3), get an exact order-preserving O(log n)-bit label in O(1) word operations. The tool is a table indexed by the pattern of nonzero blocks plus a two-multiplication gather.
    - Corollary: **RS2, RSU and every zero-fill RS family sort in O(n) unconditionally.**
    - RS2 was the project's main hard example. It is now hard only for prefix-cut recursions (and other restricted classes), not for the word RAM.
  - **Parity gather** (gap_peeler PG, verified). It sorts RS2H, which is RS2 with pseudo-random fills determined by the prefix, in O(n).
  - **Block-OR code** (wild_algo Z0) for the random-block tries RBdet, and **bottom-cut KR** (parameter F2) for aligned tries. Both are linear although r = Θ(w).
- **It fails as a general principle.** On RSUH (random offsets plus pseudo-random fills), the bits that matter move with the key's own higher bits, and everything else looks random.
  - No peeler built in the run works on it.
  - One round of projection onto O(log n) positions, even chosen by an oracle and followed by any function, finishes only a vanishing fraction of the keys (gap_peeler AP1, verified with a fill condition).
  - Best known bounds on RSUH:

    | Method | Bound | Condition |
    |---|---|---|
    | Theorems A and D | Θ(nL) | unconditional |
    | Theorem C | O(n√L) | conditional on BB1 and BB2 |
    | BB1 plus KR | O(n log L) | conditional on BB1; sketch |

    Here L ≈ log(w/log n).

### Idea 2: order-preserving compression

- Condition (i) is automatic: the fibres of any monotone map are intervals.
- Condition (ii) is far stronger than needed:
  - Groups of up to 2^(w^(1/3)) keys can all be finished in linear time.
  - Larger groups may hold any part of the input, as long as each round brings a constant fraction of the keys into small groups.
- **With that slack, computing such a compression on every input in linear time is equivalent to linear-time sorting.**
  - Five explorers proved this independently: compress E, reduction R2/R5/R5p, hardcore F1 (peeling lemma), gap_finishing P.
  - Equivalent forms: rank all keys among a random sample of n/log n of them; or split into ordered classes of at most 2^(w^(1/3)) keys.
- **New: the finishing step is now unconditional in the middle regime** (gap_finishing M1/M, verified).
  - A joint signature multisort sorts all small groups together for w ≤ λ^(5/2), with no division and without Andersson et al.'s signature sort (BB2).
  - It is asymptotic only, with constants valid for n around 2^(2^31). At the top of the middle regime it applies from λ ≈ 2^14.
- So Idea 2 is the cleanest restatement of the open problem. It is not a relaxation: computing such a C is as hard as sorting.

### Other directions

- **Theorem E** (hybrid E, verified, conditional on BB1 and BB2): expected O(N + Σ_x √log(1 + ρ_x/log n)). This is Theorem C's square-root form per key, which answers a question the paper left open. It gains nothing on RS2 or on the paper's worst-case family.
- **Restricted-model lower bounds** (verified; they bound classes of methods, not the word RAM):
  - prefix-cut recursions, even with oracle cuts: Θ(n log(w/log n)) on RS2 and on RSU (dichotomy C1/T2/P3, gap_rsu U, lowerbound LB-main/ThmC-check);
  - signature recursions without splitting: Θ(n log(w/log n)) (signature L, Lmu);
  - the M* toolkit cannot even reach √n-size instances at Han–Thorup's cost (HT-separation).

  Han–Thorup, masks with collisions, hashing with tables and the new SB/PG codes all lie outside these models.

## 4. What is left (the precise target)

**Target T.** Fix w in the middle regime and g* = 2^(w^(1/3)). Find a Las Vegas procedure with this property: on every set of m > g* keys, in expected O(m) time, it splits the set into ordered intervals so that a constant fraction of the keys (in expectation) lands in intervals of size at most g*.

T is equivalent to the goal, unconditionally for w ≤ λ^(5/2) and n beyond an astronomically large threshold (gap_finishing P and M). The concrete first test is RSUH at w ≈ λ^(3/2).

Next steps proposed by the report (§5.5), in order:
1. sort RSUH in O(n), or prove that adaptive projections need Ω(L/log L) rounds;
2. find what SB, PG, Z0 and heavy-pivot codes have in common, and whether it covers role mixing;
3. extend Theorem U to the model M* and to masks;
4. prove or refute Φ_KR = Θ(1 + Λ″);
5. ask whether Pătraşcu–Thorup-type bounds survive when the algorithm may give up on most queries of its choice.

## 5. The session assistant's own checks

- **Before the run**, the session assistant gave the owner a first reading of both ideas, with five conclusions. The run confirmed each one:
  - the peeling lemma (linear-time constant-fraction peeling implies linear sorting);
  - monotone C has interval fibres;
  - monotone C is batched predecessor among splitters;
  - per-key O(1) predecessor is impossible in the middle regime (Pătraşcu–Thorup);
  - the example x = 000, y = 101, P = {0} shows that an order-preserving projection need not contain R(A).
- **Theorem SB, checked line by line** (`explorer_notes/gap_peeler_attack.md`, §2):
  - Lemma F (the nonzero-block flag word): no carries leave a block, so the top bit of block i is set iff the block is nonzero.
  - Lemma C′ (the two-multiplication gather): the k² cross terms land in distinct blocks under condition (D); the second product's map (s, t) ↦ s(q − m) + tm is injective because (k − 1)m < q − m.
  - Lemma SB1 (lexicographic order of the (significance, value) list equals key order).
  - The pattern count in Corollary SB-RS: log₂ N_{2L} ≤ 2L(L + 1) ≤ λ/3 when μ ≥ 6(L + 1).

  No error found. The result is plausible for a simple reason: an RS key has only λ informative bits, in L bands, at 2^O(L²) = n^o(1) possible places, so a table indexed by the place pattern is small. Similar techniques (Fredman–Willard sketches, packed compaction) are classical. Whether SB itself is known was not checked.
- **Not checked by the session assistant:** the proofs of M1/M, AP1, Theorem U, Theorem E and the lower bounds. Only AI skeptics checked them, at confidences 0.72–0.95.

## 6. Limits

- No human has checked any proof.
- Every asymptotic claim needs very large n:
  - n ≥ 2^55 for Theorem U;
  - n ≥ 2^40 for C1;
  - about 2^(2^31) for the clean constant of M.
- Experiments ran at n ≤ 2^16 and mostly outside the theorems' regimes. They check lemmas and trends only.
- SB, PG and Z0 are given or recover the family's parameters. Fully family-oblivious versions are sketches.
- BB1 (Han–Thorup Theorem 7) is still used as stated, with the doubts recorded in v61.
- Web checks were minimal. "Not found" does not mean "not known".

## 7. Files

- `01_Research_Papers_and_Notes/theory_v62/`:
  - `v62_exploration_report.md`, the full report with a claims table (§7) and the list of results that could go into the paper (§6);
  - `explorer_notes/`, the 13 explorers' full notes;
  - this note.
- `02_Source_Code/theory_v62/`:
  - `BRIEF.md`;
  - `v62_exploration_workflow.js`;
  - `workflow_result.json`, every agent's structured return, including all skeptic verdicts;
  - `memory_guard.ps1` and `memory_guard_log.txt`;
  - `agent_artifacts/<label>/`, the agents' scripts, outputs and skeptic notes. Python caches and two .npy arrays were not copied. These scripts were written for the scratch folders: copy one before running it.
