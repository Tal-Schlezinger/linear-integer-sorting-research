# Lean proofs (machine-checked lemmas)

These are Lean 4 formalizations of short, discrete lemmas from the project. They were written by AI agents and recompiled by the session assistant on 14 November 2026. Each file compiles with no errors, contains no `sorry`, `admit`, `axiom` declarations, `native_decide` or `unsafe`, and every main theorem uses only Lean's standard axioms (propext, Classical.choice, Quot.sound, or a subset).

**What Lean checks here.** These are the exact, deterministic statements: bit identities, order lemmas and counting bounds. **What it does not check:** any running-time bound, any probabilistic lemma, or the link between a Lean statement and the paper's wording. For that link, AI checker agents compared every statement with the informal claim and found each one faithful; the remarks are below.

## Setup

- Lean 4 `leanprover/lean4:v4.36.0-rc2` with Mathlib, in a Lake project (called `$LEAN_PROJECT` below) whose library root is `Sortproofs`.
- The copies of `lean-toolchain`, `lakefile.toml` and `lake-manifest.json` in this folder pin the versions. Do not run `lake update`; it would move Mathlib off the pinned commit.
- To compile a V62 file (these import Mathlib), copy it into `$LEAN_PROJECT/Sortproofs/V62/`, then run, with elan's `lake` on PATH:

  ```bash
  cd "$LEAN_PROJECT"; lake env lean Sortproofs/V62/Projection.lean
  ```

- The V63 files use core Lean only:

  ```bash
  lean V63/MaskHash.lean
  ```

- Compile one file at a time. A file that imports Mathlib uses about 1 GB of memory, and the first import takes about 90 s.
- `recheck_v62.sh` and `recheck_v62_log.txt` are the session assistant's recompile (the scripts read `$LEAN_PROJECT`) of the V62 files.

## V62: lemmas from v48 and v62 (with Mathlib)

| File | Statement | Remarks from formalization |
|---|---|---|
| `Projection.lean` | v48 Lemma 2: if P ⊇ R(A), the projection π_P is strictly increasing on A. Also: the top differing bit of x < y is 0 in x and 1 in y; fibres of a monotone map are intervals | The w-bit bound is not needed |
| `FusionRank.lean` | v48 Lemma 4: correctness of the fusion-rank procedure (rank of any word among S from codes and one msb), for any P ⊇ R(S) | No error found |
| `FlagWord.lean` | v62 Lemma F: the flag word marks exactly the nonzero f-bit blocks | B ≥ 1 not needed |
| `Compaction.lean` | v62 Lemma C′: the two-multiplication gather identity | k ≥ 1 is implicit in the note. Not formalized: existence of a good q, and the bit-length bounds |
| `SBCode.lean` | v62 Lemmas SB1, SB2: the sparse-block code is order-preserving and injective, and its truncation is monotone | Needs keys of equal block count, pairs compared lexicographically, and fewer than k nonzero blocks for singleton fibres |
| `AP1Count.lean` | Counting core of v62 Theorem AP1 | Holds for any map C, not only monotone ones, and without interval units |
| `Padding.lean` | v62 parameter F3: inserting unused bit positions leaves R, r and ρ_x unchanged | R is defined over all pairs, not adjacent pairs |

## V63: lemmas from the RSUH run (core Lean)

| File | Statement | Checked by a skeptic |
|---|---|---|
| `MaskHash.lean` | Correctness core of MASKHASH (dyadic laminarity, cluster scan, exact label order) | yes, holds; its hypotheses are not derived from the hash pipeline in one theorem |
| `UHCover.lean` | UH Lemma Cover: at most 9 phases cover every window of width ≤ h | yes, holds |
| `UHExact.lean`, `UHExactExt.lean` | UH Lemma Exact, extended by the skeptic to a finite list of classes | yes, holds with the extension |
| `DSCD1.lean` | DSC Lemma D1(a)(b)(c), with the trie's node property as a hypothesis | no |
| `LemmaI.lean` | Finite core of Lemma I (a bijection between band tuples with path fills and range strings) | no |

## V63B: the v63 backlog (with Mathlib)

Every file below was rated faithful by a checker agent and recompiled by the session assistant (`recheck_v63b_log.txt`).

| File | Statement | Remarks |
|---|---|---|
| `TailValidity.lean` | Proposition V (RS-type key sets, RSUH-T included: key order = path order) and Lemma T0 (tail formula; the parts tile the word) | Needs shared offsets as well as fills; one key per path |
| `Cell.lean` | μ-cell sets; the coverage step of DSC Lemma D2; D1(c) size bound | Needs μ ≥ 1 |
| `Segmentation.lean` | UH Lemma Learn: the cumulative greedy segmentation recovers the units | The per-key reading is false (counterexample proved) |
| `Kraft.lean` | Lemma K and the deterministic front step of the AP+ lower bound | |
| `MaskedDict.lean` | MD1–MD3; the class-in-unit step of Lemma P | MD3 needs coverage; Lemma P needs complete cubes |
| `BranchCount.lean` | r(G) ≥ ⌈log₂ m⌉ | |

## V64: lemmas from the RSUH-T run (with Mathlib)

Recompiled by the session assistant (`recheck_v64_log.txt`).

| File | Statement | Checker |
|---|---|---|
| `L1_lpm_IV.lean` | interval lemma IV (behind Theorem MA) | faithful |
| `L2_rs2t_GEN.lean` | value of the generous game, (d+1)/2 | faithful (Bellman recursion taken as the model) |
| `L3_rs2t_RSS.lean` | RS2T leaf-position and order core | faithful_weaker (no time bound) |
| `L4_bb1rsuht_TW.lean` | HS-T's top-window lemma TW | faithful |
| `L5_universal_RES.lean` | residual ⊇ isolated keys, with a countermodel to "exactly" | faithful |
| `L6_wild_MATE.lean` | MATE deterministic correctness core | faithful_weaker (RSUH-T as hypotheses) |

## V64B: the v64 backlog (with Mathlib)

Every file below was rated faithful by a checker agent and recompiled by the session assistant (`recheck_v64b_log.txt`).

| File | Statement | Remarks |
|---|---|---|
| `HSTCore.lean` | HS-T's deterministic core: BR-mono, ST-count, CALLS, the TRY criterion (a group passes iff br ≤ b), Lemma FD | CALLS needs nonempty groups; the TRY converse needs at least two keys |
| `Mate1.lean` | MATE-1 never outputs a wrong order, for any candidate list | "Accepted groups are exactly the unit's keys with that prefix" is not literally true |
| `PrefixCode.lean` | Lemma A (LPM in a prefix-free code = one predecessor search + one comparison), Lemma B, the prefix-code part of Lemma C | Lemma B's size bound needs m ≥ 1 |
| `Seg.lean` | Lemma SEG and the corrected counting bound n·log₂(W/b₀) | Contains a machine-checked counterexample to a step of the v64 wild note |
| `PackedShift.lean` | Lemmas DS and CP (packed chase) | DS needs only D ≤ b; one hypothesis of CP is redundant |
| `PackedCompare.lean` | Lemma PCS, worst case | The average-case form is not formalized |

## V65: lemmas from the log-L run (with Mathlib)

Recompiled by the session assistant (`recheck_v65_log.txt`).

| File | Statement | Checker |
|---|---|---|
| `L1_htinternals_MVHOM.lean` | Counting bound for packed bucketing and splitting with group-homogeneous words | faithful_weaker (constant slightly weaker; averaging form) |
| `L2_wild_PIG.lean` | Label-oblivious tuples rarely share a label vector | faithful |
| `L3_gapunifiedmodel_INDKNOWPRE.lean` | Core of IND-KNOW-PRE | faithful_weaker (membership of the real algorithms not formalized) |
| `L4_gaphtdeepsplitcheck_REAL.lean` | Part sizes after one Han–Thorup pass | faithful |
| `L5_gaphtdeepsplitcheck_DEEPREAL.lean` | Number of passes of a deep split | faithful |
| `L6_literature_L4P.lean` | Known packed-sorting bounds evaluated on a unit | faithful_weaker (one threshold false at L = 1) |

Still to formalize: Lemmas GATHER, TRANSP and POP behind the BB1-free descent (v65 TBT).

## V90: the count certificate of v89, from the independent audit (with Mathlib)

Written by formalizer agents on 21 November 2026, each rated faithful by a separate checker agent, and recompiled by the session assistant (`recheck_v90_log.txt`: four files, exit code 0, no forbidden tokens, standard axioms only). Each file is self-contained; L3 and L4 repeat the definitions and the Hall argument of L2 instead of importing it. They were compiled directly with `lake env lean` and are **not** registered as targets in the local proof service (`02_Source_Code/research_system`).

| File | Statement | Remarks from formalization |
|---|---|---|
| `L1_at1proof_T1projection.lean` | The image of a raw dyadic interval under a compact ordered gather is an aligned dyadic interval of length 2^a; projected envelopes are nested or disjoint; the padded-gather variant | The increasing order of the positions is needed (control proved). The padded statements need a < m or a ≥ 1 |
| `L2_at1proof_T1feasibility.lean` | A valid assignment exists iff c(I) ≥ d(I) at every envelope node and the number of records equals the total capacity (Hall on unit slots, laminar family) | Also holds with empty, equal or zero-capacity envelopes |
| `L3_at1proof_T1feasiblerule.lean` | The corrected feasible-label rule: feasible labels = positive-capacity terminals whose envelope contains the code and lies inside the smallest tight node | The v89 sentence without "positive capacity" is false (counterexample proved) and exact when every capacity is at least 1. The smallest tight node is always an envelope |
| `L4_at1proof_T1versionrule.lean` | The version rule (slack node: start from the parent's version; tight node: start empty) gives exactly the feasible labels at the deepest node | Needs equal envelopes merged into one node and nonempty envelopes. The search tree itself (balance, cost) is not modelled |

Not formalized from v90: the sweep, the raw-endpoint search, every cost term, the staggered subclass, the broad-law limit and all refinements. Thirty-one further candidates are listed in `02_Source_Code/theory_v90_claude_audit/workflow_result.json` under `lean_not_formalized`.

## V106: lemmas from the audit of v104-v105 and the response-join attack (with Mathlib)

Written by formalizer agents on 22 November 2026, each checked by a separate checker agent, and recompiled by the session assistant (`recheck_v106_log.txt`: four files, exit code 0, no forbidden tokens, standard axioms only). Compiled directly; not registered in the local proof service.

| File | Statement | Checker |
|---|---|---|
| `L1_clayoutCL4.lean` | Token model with copying: from demand-independent memory, at most half of the balanced demands are servable within T steps under an explicit counting inequality | faithful_weaker (single round only; not a multi-round bound) |
| `L2_ccodedF1.lean` | Static coded memory: zero-error adaptive probes answering a random q-subset of a random table satisfy C(M,q) <= 8 S^P C(m,q); Markov, Las Vegas and explicit forms | faithful_weaker (parts not chained in one theorem; rounding loses at most one probe) |
| `L3_a1inactiveA11.lean` | v104 (P6) with all lanes active is a borrow-free packed subtraction when delta_i >= o_i + mu | faithful |
| `L4_a1inactiveA12.lean` | The active-mask rule and the crop form for arbitrary masks; masking delta is not needed for the subtraction | faithful |

To compile a file from V63B, V64, V64B, V65, V90 or V106, copy it into the folder of the same name under `$LEAN_PROJECT/Sortproofs/` and use the `lake env lean` command above.
