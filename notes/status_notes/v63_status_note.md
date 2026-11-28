# v63 status note: the attack on RSUH, and the first Lean proofs (14 November 2026)

## 1. The request

After v62 the owner said: "Attack RSUH, but also, consider using lean for proof for extra cushion (in general, not only now)". RSUH (random offsets plus pseudo-random fills determined by the prefix) was v62's witness: every peeler built in v62 failed on it. The owner approved installing Lean on D: and chose to start with short, discrete lemmas.

## 2. What was run

- **RSUH attack:** workflow `wf_aa900b21-cc0`, 93 AI agents, about 3 h, no agent failed.
  - Nine explorers: pointer_chase, packed_levels, predecessor, lb_adaptive, frontier, shapes, wild, literature, han_thorup_rsuh.
  - Skeptics (proof, counterexample, replicate or source lenses) checked about 45 claims.
  - A critic named three gaps, which three gap explorers took up (gap_witness_crosstest, gap_masked_dictionary_model, gap_lean_cushion). A synthesizer wrote the report.
  - Brief: `02_Source_Code/theory_v63/BRIEF.md`. Report: `v63_rsuh_report.md`. Notes: `explorer_notes/`.
- **Lean:** elan, Lean 4 v4.36.0-rc2 and a Mathlib project were installed in a local folder, about 10 GB. PATH and system settings were not changed.
  - Workflow `wf_d1696f84-70c` (14 agents, about 1 h 20 min) formalized seven lemmas, one file at a time. Each was followed by a faithfulness check.
  - The RSUH run's gap explorer formalized five more cores, in core Lean.
  - The session assistant recompiled all of these files.
  - Sources and a README: `02_Source_Code/lean_proofs/`.
- **Memory.** The guard (`02_Source_Code/theory_v63/memory_guard.ps1`) stopped seven agent scripts above 1.5 GB (log next to it). The agents re-ran smaller versions.
- **One rule breach.** The literature agent fetched one PDF URL by mistake. The file sits in the session's tool-results folder; it was not opened, used or copied into the project.

## 3. Results

AI wrote every proof. AI skeptics checked them, and Lean checked the deterministic cores listed in §4. No human has checked any of it.

### 3.1 RSUH is linear: it is no longer a witness

Four independent linear-time algorithms were found. All are Las Vegas, correct on every input, use no division, and were verified by skeptics.

| Algorithm | Explorer | Needs | Verdicts |
|---|---|---|---|
| **DSC** (dense-subcube completion) | predecessor | only λ; 2^μ ≥ 12λ²; no assumption on fills or offsets | holds / holds |
| **MASKHASH** (group by a random mask, laminar dyadic clustering) | wild | only λ; L ≥ 4, μ ≥ 2.41 log₂ λ; fills i.i.d. for the time bound | holds / holds; correctness core Lean-checked |
| **MD** (masked dictionary) | shapes | μ; λ ≥ 2^10 | holds / holds |
| **UH** (periodic-mask unit fingerprints) | pointer_chase | hole width h = μ | holds with fixes (one probability step of Lemma Learn replaced) |

**DSC, the cleanest.**
1. Sort a 1/λ sample.
2. In the sample's trie, find the maximal nodes whose sample is dense in their bit window.
3. Write out each such node's full cube in increasing order.
4. Look every key up in that list by hashing. Keys that are not found are sorted separately and merged.

It sorts every μ-cell set in expected O(n): a set made of complete μ-bit cubes that are trie nodes. Lemma CELL shows that every RS-type family (RS2, RS2H, RSU, RSUH and others) is such a set. **The session assistant checked Lemmas D1 and D2 and the running-time proof line by line and found no gap.**

**Why RSUH fell.** Its bottom-level units are complete cubes, so a sample determines the whole instance. All keys of a unit also agree outside the unit's bits. Every v62 model excluded whole-key or dense-mask hashing against tables built from a sample, which is exactly what the four algorithms use. The hardness of RSUH came from the models, not from the family.

### 3.2 Lower bounds (restricted models only; none is a word-RAM bound)

- **Theorems A and B** (lb_adaptive; verdicts holds/holds and holds-with-fixes). They prove v62's Conjecture AP-k in a stronger model AP+: position reads, interval equality tests, msb and comparisons against table words. In that model RSUH needs Θ(L/log(cL)) rounds, with the matching upper bound Theorem C. The bound is purely asymptotic: it says nothing for L below about 26.
- **Theorem BT:** an algorithm that uses Han–Thorup's splitting only as a black box needs Θ(n log L) on RSUH (with the constant C′ = max(C, 1)).
- **ADV:** with n^ε bits of shared advice, RSUH is not shape-readable. This holds for ideally random fills only; with the generator's seeded fills, 16 bits of advice suffice.
- **No cell-probe route** (N1, CorN, Proposition 1). Per-key rank for queries from the instance needs only O(1) probes, and every offline problem, sorting included, takes O(n) probes. A cell-probe lower bound for sorting is therefore impossible in this form.

### 3.3 The new witness: RSUH-T

RSUH-T is RSUH plus private random bits for each key on every position below its scale-1 band.
- Lemma TI and TI-tools (verdicts holds with fixes): UH, MD, DSC and MASKHASH all provably fail on it.
- The best known bound is Han–Thorup's O(n√L), which holds for all inputs.
- In a masked-dictionary probe model, O(L/log L) rounds suffice (Theorem MC). The matching lower bound is only a sketch, with verdict "unclear".
- The ingredients of hardness, as a sketch: private tails, dense fills above the band, and band placement that no small set of fixed bits decides. Dropping any one of them gives a family that some known tool sorts.

### 3.4 What is left

Target T (equivalent to the goal) is unchanged and open.

New precise questions:
1. Sort RSUH-T in O(n) at w = λ^(3/2). Or prove an ω(1) round bound in a model that contains DSC, MASKHASH, MD, UH and masked dictionaries. In such a model the bound cannot exceed O(L/log L).
2. The missing Lemma U for RSUH-T.
3. Packed (several keys per word) versions of the masked-dictionary model, where Han–Thorup-type gains live.

## 4. Lean ("extra cushion")

**Recompiled by the session assistant.** All 13 files below (7 V62 files; 6 V63 files, counting the skeptic's extension `UHExactExt.lean`) have no errors and contain no `sorry`, `admit`, `axiom`, `native_decide` or `unsafe`. Every main theorem uses only Lean's standard axioms. The V62 log is `02_Source_Code/lean_proofs/recheck_v62_log.txt`. The V63 files were recompiled with the same toolchain, and the result is recorded here only.

**V62 (with Mathlib), all rated faithful by a checker agent:**
- v48 Lemma 2 (projection onto a superset of R(A) keeps order) and monotone fibres are intervals;
- v48 Lemma 4 (fusion rank);
- v62 Lemma F (flag word);
- Lemma C′ (two-multiplication gather);
- SB1/SB2 (sparse-block code);
- the AP1 counting core;
- padding invariance of R, r and ρ_x.

**V63 (core Lean):**
- MASKHASH correctness core;
- UH Lemmas Cover and Exact;
- DSC Lemma D1;
- the finite core of Lemma I.

DSC D1 and Lemma I were not checked by a skeptic.

**Formalization found no mathematical error.** It made a few implicit hypotheses explicit:
- SB1 needs keys with equal block counts and pairs compared lexicographically;
- SB2's singleton part needs fewer than k nonzero blocks;
- Lemma C′ needs k ≥ 1;
- the AP1 count needs neither monotonicity nor interval units.

**Not formalized:** every running-time bound and every probabilistic lemma. Lean currently backs the deterministic correctness cores only.

**Practice from now on** (recorded in memory):
- For each new `proved` claim that is short and discrete, write a Lean file.
- Require a clean compile and a clean axiom list.
- Have a skeptic check that the Lean statement matches the paper's.
- Compile one file at a time, on D:.

## 5. Limits

- No human check.
- No experiment ran in the proved regimes: n ≤ 2^16, while the theorems need, for example, 2^μ ≥ 12λ².
- The time bounds of MASKHASH, MD and UH assume truly random fills. DSC does not.
- All lower bounds hold in restricted models and are asymptotic.
- Han–Thorup was used only through v55's paraphrase.
- Lean covers only deterministic cores.

## 6. Files

- `01_Research_Papers_and_Notes/theory_v63/`: this note, `v63_rsuh_report.md` (full report; §7 lists the paper candidates, §8 the claims table), and `explorer_notes/` (13 notes).
- `02_Source_Code/theory_v63/`:
  - `BRIEF.md`;
  - `v63_rsuh_workflow.js` and `rsuh_workflow_result.json`;
  - `v63_lean_workflow.js` and `lean_workflow_result.json`;
  - `memory_guard.ps1` and its log;
  - `agent_artifacts/`: scripts, outputs, skeptic notes and agent Lean files. Python caches were not copied.
- `02_Source_Code/lean_proofs/`: the 13 Lean files (V62, V63), the version pins and a README.
