# v65 status note: the log L factor on RSUH-T (15 November 2026)

## 1. The request

After v64 the owner said "Remove the log L". v64's best bound on the witness family RSUH-T was HS-T's O(n log L), conditional on Han–Thorup's splitting theorem (BB1). The aim was an O(n) or o(n log L) algorithm for RSUH-T, or a proof that Θ(n log L) is right for the tools at hand.

## 2. What was run

- **Main run.** Workflow `wf_f66fd980-913`, 107 AI agents, about 7 h 25 min, no agent failed.
  - Eight explorers: ht_internals, packed_bucket, skeleton_split, schedule, lb_moves, bottom_up, wild, literature.
  - Skeptics checked about 46 claims.
  - A critic named three gaps, taken up by gap_mixed_unit_routing, gap_unified_model and gap_ht_deep_split_check.
  - A synthesizer wrote the report; the session assistant added §11 (Lean).
  - A Lean step formalized six verified lemmas.
- **The Han–Thorup paper.** Two explorers and the source skeptics read the owner's copy with the Read tool. Nothing was copied; the notes paraphrase it.
- **Lean backlog from v64.** Workflow `wf_9fe70907-986` (12 agents) formalized six files.
- **The session assistant's starting analysis** was Section 3 of the brief (`02_Source_Code/theory_v65/BRIEF.md`). The run refuted two of its points; see §3.4.
- **Memory.** The guard stopped five agent scripts above 1.5 GB (`02_Source_Code/theory_v65/memory_guard_log.txt`).
- No PDF was fetched from the web.

## 3. Results

AI wrote every proof and AI skeptics checked them. Lean checked the deterministic cores listed in §4. No human has checked any of it.

### 3.1 The log L factor was not removed

No O(n), O(n log log L) or o(n log L) algorithm for RSUH-T was found. The best bound is still O(n(1 + log(L/log L))) = Θ(n log L).

### 3.2 The bound is now unconditional

Three explorers independently found the same mechanism, which needs no BB1, no hashing, no division and no tables. The three versions are BD (packed_bucket), TBT (skeleton_split) and TB (wild). One level, for a unit of scale s:
1. The unit's keys sit as lanes in words, m lanes per row, with m about s.
2. One multiplication gathers the m band values of a row into one integer (Lemma GATHER). The whole row is moved, as one word, to the bucket with that index.
3. All rows of a bucket have the same band values in the same lanes. Transposing m rows by shifts and masks (Lemma TRANSP) gives m rows that each hold keys of one child.
4. An OR-fold finds each child's offset, and the lanes are shifted to the next window.

The cost is about 1/m per key per level, with m up to s − 2. That is a harmonic sum, O(1 + log(L/s*)). A window radix sort finishes, as in HS-T.

- Verdicts: holds, or holds with fixes, for all three. The skeptics re-implemented them and found no counterexample in about a million small runs.
- The fixes concern constants (the explorers undercounted memory operations) and side conditions.
- **The session assistant read Theorem TBT and its lemmas line by line and found no gap.**
- Limits: no run is inside the hypothesis regime, which needs n between 2^24 and 2^65. The fallbacks for off-family inputs are described but not implemented.

### 3.3 Why the log stays (restricted models; not word-RAM bounds)

- **What Han–Thorup's machinery does** (read from the paper).
  - Its cost formulas divide by the logarithm of the set in the current call, not by log n. One band level in a unit of scale s therefore costs about 1/s per key, not 1/L.
  - Its splitting is driven by ranks and costs Θ(1) per key per factor 6/5 of the log-size, on every input (REAL, DEEP-REAL).
  - A cheaper deep split valid for all inputs would improve the paper's own main theorem (DS-IMPL).
- **Theorem U** (gap_unified_model; holds with fixes). In a model containing rank splits, signature rounds, label rounds, bounded chases, finishing steps and packed routing stages priced by their real steps, every algorithm costs at least n(log L − log log L − O(1))/c. It needs two hypotheses (IND and a cap), both shown necessary inside the model. Membership of the real algorithms in the model is a proof sketch.
- **Theorem LBM** (lb_moves; holds with fixes). In the "fixed-field moves" model, label and signature rounds descend only additively; only the split halves. The bound is (1 − o(1)) n (log L − log log L − O(1)). It holds only with a precise rule for which fields are usable; with looser wording it is false.
- **Routing bounds** (LB-LANE, GM-SBD, HYB, MERGE, STAGE). If each word holds keys of at most O(1) units, a level costs about μ/(μ s) per key, which gives the logarithm.
- **Schedule** (schedule; verified). Over the known toolbox the optimum is log L − log log L ± O(1) unit rounds. A sensitivity table shows which single improvement would give O(n).

### 3.4 Corrections to earlier statements

- Brief point 3 ("bucketing packed keys by an l-bit label costs min(1, l/K) per key") is false. The address of a move carries about log N more bits, so the cost is about l/log N + (1 + log K)/K (Theorem UB, verified).
- Brief point 6 holds only with the local set size in the denominator, as above.
- v64's Θ(n√L) for packed table lookups is a theorem about its model PCL only: PCL charges 1 per key for regrouping, and transposition regroups for about 1/m (PCL-GATHER, verified).
- The v55 paraphrase of Han–Thorup's segment-sort cost misplaces a "1 +". It belongs inside the numerator.
- Several per-round lower bounds in the explorers' notes were added up wrongly (under free control they do not add). The skeptics caught this; Theorem U is the correct form.

### 3.5 What is left

One precise question, **NS (mixed-unit routing)**: can packed routing use more than log₂(unit size) address bits per move, by letting words mix keys of different units? Counting does not exclude it; no construction was found; exact small cases show no gain. By Theorem RED, a positive answer at cost 1/L per level would sort RSUH-T in O(n).

Other open forms: a family-specific deep split (§7.3 of the report); computing one "anchor" per key in O(n) (Theorem CM: this is equivalent to sorting RSUH-T).

## 4. Lean

All 12 new files compile with no errors, contain no `sorry`, `admit`, `axiom`, `native_decide` or `unsafe`, and use only Lean's standard axioms. The session assistant recompiled all of them (`recheck_v64b_log.txt`, `recheck_v65_log.txt` in `02_Source_Code/lean_proofs/`).

- **V64B (v64 backlog):**
  - HSTCore: the HS-T lemmas BR-mono, ST-count, CALLS, the TRY criterion and FD;
  - Mate1;
  - PrefixCode: Lemmas A, B and C;
  - Seg;
  - PackedShift: Lemmas DS and CP;
  - PackedCompare: PCS, worst case.
- **V65 (this run):**
  - MV-HOM: the counting bound for group-homogeneous packed splitting;
  - PIG;
  - IND-KNOW-PRE, core only;
  - REAL: the part sizes after one Han–Thorup pass;
  - DEEP-REAL: the pass count of a deep split;
  - L4-P, in part.

What formalizing found:
- Seg: a machine-checked counterexample to a step of the v64 wild note; the corrected proof is formalized.
- MV-HOM: the original "sum over groups" step does not follow from the worst-case lemma; the formal proof uses an averaging form.
- L4-P: one threshold statement is false at L = 1.
- Several implicit hypotheses are now explicit.

**Total machine-checked so far: 37 Lean files** (V62 7, V63 6, V63B 6, V64 6, V64B 6, V65 6). Running-time and probabilistic statements are still not formalized.

## 5. Limits

- No human check.
- No word-RAM lower bound; every lower bound is for a restricted model chosen by the agents.
- No experiment inside the algorithms' regime.
- Three versions of the BB1-free descent exist, with three hypothesis sets and no merged statement.
- Han 2001 and Thorup 2002, which the Han–Thorup paper cites for three lemmas, were not read.
- Many supporting claims are unverified: see the report, §9.2.

## 6. Files

- `01_Research_Papers_and_Notes/theory_v65/`: this note, `v65_log_l_report.md` and `explorer_notes/`.
- `02_Source_Code/theory_v65/`:
  - `BRIEF.md`;
  - the two workflow scripts and their result JSON files;
  - `memory_guard.ps1` and its log;
  - `agent_artifacts/`.
- `02_Source_Code/lean_proofs/V64B/` and `V65/`: the new Lean files.
