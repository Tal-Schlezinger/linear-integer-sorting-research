# v64 status note: the attack on RSUH-T, and more Lean (14 November 2026)

## 1. The request

After v63 the owner said "Attack RSUH-T". RSUH-T is RSUH plus private random bits for each key below its scale-1 band. v63 proved that every tool known then fails on it.

## 2. What was run

- **RSUH-T attack.** Workflow `wf_1a7134ec-b48`, 105 AI agents, about 2 h 50 min, no agent failed.
  - Eight explorers: lpm, chase_arith, rs2t, bb1_rsuht, lb_dict, universal, wild, literature.
  - Skeptics checked about 45 claims.
  - A critic named three gaps. Three gap explorers took them up: gap_bb_verify, gap_witness_rep and gap_batch_pack.
  - A synthesizer wrote the report.
  - A Lean step then formalized six verified lemmas, each with a faithfulness check.
  - Brief: `02_Source_Code/theory_v64/BRIEF.md`. Report: `v64_rsuh_t_report.md`; the session assistant filled in §10 (Lean). Notes: `explorer_notes/`.
- **Lean backlog from v63.** Workflow `wf_094ff38a-952` (12 agents) formalized six lemmas listed by the v63 report.
- **Memory.** The guard stopped five agent scripts above 1.5 GB (`02_Source_Code/theory_v64/memory_guard_log.txt`). The agents re-ran smaller versions.
- No PDF was fetched in this run.

## 3. Results

AI wrote every proof and AI skeptics checked them. Lean checked only the deterministic cores listed in §4. No human has checked any of it.

### 3.1 RSUH-T is not solved

No expected O(n) algorithm was found for RSUH-T or for its two-slot variant RS2T. No word-RAM lower bound was found either.

**HS-T** (bb1_rsuht; verdicts holds with fixes, both lenses): O(n log L) on RSUH-T, RS2T and RSM-local-T, **conditional on Han–Thorup's Theorem 7 (BB1)**. Before this run the best bound was Han–Thorup's O(n√L).
- The idea: inside a unit, first differences never fall in the tail (Lemma FD). So a window of 4λ bits below a group's top varying bit is an exact order code (Lemma TW).
- HS-T splits with BB1 until groups lie inside units of scale about log L, then radix-sorts the windows. It verifies the result and falls back to a comparison sort, so it is correct on every input.
- The skeptics' fixes:
  - groups that straddle a cell boundary can need up to loglog n extra rounds, costing o(n) in total;
  - the general cost is O(n(k+1)(1 + b/λ)).
- **The session assistant checked Lemmas TW and FD, the TRY/verify step and the round count, and found no gap.**
- HS-T inherits the open question from v61 of whether BB1 holds uniformly in the word length; Han–Thorup's own bound has the same dependency.

**Other algorithms:**
- **GPC** (gap_batch_pack; holds with fixes): O(n√L) with no BB1 and no division. It matches Han–Thorup and does not beat it.
- **RSM-local-T is linear** (chase_arith; holds with fixes). A packed chase computes all band positions with O(1) amortised operations per key. RS2H-T is linear too. v63's hardness ingredient (D) was therefore not enough.
- **The separator** between the unsolved families (RSUH-T, RS2T) and the solved ones is Lemma CS: every unit has its own random offset function. v64's first candidate, Lemma ZI, was refuted by the skeptics.

### 3.2 Reformulations (verified)

Each of the following is equivalent to sorting RSUH-T:
- **MATE-1:** give each key one uniformly random key of its own scale-1 unit, in O(n) total, when 2^(μ/2) ≥ λ;
- **lpm EQ:** batched unique-prefix matching against the unit codewords, when the codewords are given;
- **literature Lemma A:** offline predecessor among the sorted unit endpoints.

### 3.3 Lower bounds (restricted models only)

| Model | Bound | Attained by |
|---|---|---|
| batched prefix/LCP probes with free sharing between keys | Ω(nL) | |
| one masked lookup, in a first-moment model | resolves O(1) levels | |
| per-key masked dictionaries (MD-AP+) | Θ(L/log L) rounds | |
| BB1 as a black box | Θ(n log L) | HS-T |
| packed table lookups (scale-homogeneous words only) | Θ(n√L) | GPC |
| packed rank splitting at cost 1/K per key | Θ(n(1 + log L/K)) | |

Several of these have low skeptic confidence (0.6–0.7) and are vacuous at practical sizes.

### 3.4 Is RSUH-T representative?

Probably not as a hardest instance.
- Tail isolation is no restriction: padding any input with private bits makes every key isolated, without changing the order.
- RSUH-T is exactly the maximum-entropy completion of RSUH.
- Given BB1, RSUH-T is already easier than the best general bound. So "RSUH-T is hardest" would imply an open improvement of Han–Thorup.
- RSUH-T is a necessary witness, not a sufficient one.

### 3.5 What is left

- On RSUH-T, the open problem is to remove HS-T's log L factor.
- The open route is to pack or batch work across the keys of a unit before the unit is identified. A packed BB1 with packing factor log L would give O(n); this is a proof sketch, unverified.
- A better witness would be a maximum-entropy instance on which HS-T, Han–Thorup and all the tools are no better than O(n√L′). A candidate is the "spread skeleton" (gap_bb_verify; unverified).

## 4. Lean

All 12 new files have no errors and contain no `sorry`, `admit`, `axiom`, `native_decide` or `unsafe`. Every theorem uses only Lean's standard axioms. The session assistant recompiled all of them; the logs are `recheck_v63b_log.txt` and `recheck_v64_log.txt` in `02_Source_Code/lean_proofs/`.

- **V63B (v63 backlog):**
  - TailValidity: Proposition V and Lemma T0 for RSUH-T;
  - Cell: DSC's coverage step and size bound;
  - Segmentation: UH Learn;
  - Kraft: Lemma K and the front step of the AP+ lower bound;
  - MaskedDict: MD1–MD3;
  - BranchCount: r(G) ≥ ⌈log₂ m⌉.
- **V64 (this run):** the interval lemma IV; the RS2T game value GEN; the RS2T leaf-position core; HS-T's window lemma TW; the residual-set inclusion RES; the MATE correctness core.

**What the formalization found:**
- UH's greedy segmentation is false in its per-key reading; Lean proves a counterexample. The cumulative rule written in the v63 note is correct.
- Lemma P (shapes) needs complete cubes, contrary to a remark in that note.
- The "residual = isolated keys" claim holds only as an inclusion, as the skeptics also found.

**Total machine-checked so far: 25 Lean files.**
- V62: 7 files.
- V63: 6 files, the 5 cores plus the skeptic's extension.
- V63B: 6 files.
- V64: 6 files.

Each file holds one or more lemmas. Running-time and probabilistic statements are still not formalized.

## 5. Limits

- No human check.
- BB1 is taken from the project's paraphrase and abstract snippets.
- The Pătraşcu–Thorup formula was recalled from memory; OC, EMB and THIN depend on it.
- Most lower bounds are vacuous at L ≤ 12, the test regime.
- Experiments ran at n ≤ 2^16.
- Many supporting claims are unverified: see the report, §8.1.

## 6. Files

- `01_Research_Papers_and_Notes/theory_v64/`: this note, `v64_rsuh_t_report.md` and `explorer_notes/` (11 notes).
- `02_Source_Code/theory_v64/`:
  - `BRIEF.md`;
  - the two workflow scripts and their result JSON files;
  - `memory_guard.ps1` and its log;
  - `agent_artifacts/`.
- `02_Source_Code/lean_proofs/V63B/` and `V64/`: the new Lean files.
