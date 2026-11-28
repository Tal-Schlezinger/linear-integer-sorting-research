# Claims ledger, scope, and open problems (through v65)

This is a conservative synthesis of the conversation's reported results; it does **not** independently re-prove every historical lemma.

## Mathematical identities and conditional theorems
- A verified order-preserving partition with buckets of sizes `b_i` can be completed in `O(n + sum_i b_i log(b_i+1))` comparisons/time, given linear-cost partition construction.
- For a fixed integer array, expected linear time follows if randomized model construction+checking costs expected `O(n)` and a **uniform constant** probability of an accepted linear-completion certificate is proved. No such universally successful generator has been established.
- Small expected pair-collision count leads to linear expected quadratic bucket cleanup (universal-hashing-style argument), but ordinary input-independent monotone mappings cannot emulate universal hashing on all large ordered universes.
- Sampled-pivot-only refinement cannot ensure constant-fraction retirement of hard elements for every input. Hard-pair potential may drop geometrically while total element visits remain `Theta(n log n)`.
- Conditional compact-bit completion has a word-RAM cost dependent on how selected bits are extracted and lookup tables built. Real 64-bit `PEXT/PDEP` does not imply constant-time arbitrary-word operations.
- v41's exact histogram runs in `O(n + 2^q)` under fixed-word operations for `q` varying positions. v43 extends some cases with compacted radix passes.
- v47 constructs some ordered partitions by hashing observed prefixes, then sorting the distinct prefixes and groups; this yields conditional linear results when the corresponding construction and local certificates hold.

## v48–v49 additions (12 November 2026; drafts, with full proofs in the notes, not yet independently audited)
- **Branching positions.** R(A) = {msb(x XOR y)}, the bit positions where A's Patricia trie branches; r(A) = |R(A)| ≤ q(A). R(A) can be read off adjacent pairs of the sorted keys, and projecting onto R(A) preserves order exactly (v48 Lemmas 1–2).
- **Batched fusion rank (v48 Lemma 4).** The exact rank of any word among a sorted sample S, computed from the codes on R(S) plus one msb. Many queries are handled together with radix sorts, never one key at a time.
- **v48 Theorem 1.** Every fixed array with r(A) ≤ c·log₂ n is sorted in expected O_c(n) time and O(n) space, for any w. The sort is always correct, and the class test is exact (it never relies on a sample for unseen keys). **Theorem 2:** expected O(n(1 + r(A)/log n)) when r(A) ≤ √n / log log n. **Corollary 2:** the per-group version strictly extends the v43/v47 q-certificate.
- Every explicit counterexample family of v42–v47 has r ≈ log n. Uniform random keys have r ≤ 3·log₂ n with probability ≥ 1 − 1/n.
- **Literature (v48 §9, targeted search, not exhaustive).** No prior statement of the r(A) bound was found. Lemma 4 is the Fredman–Willard fusion-node rank procedure, applied to many keys at once. The nearest adaptive measure is Andersson–Nilsson's distinguishing-prefix length, which is a different parameter.
- **Known result now verified from the paper (Pagh–Pagh–Thorup, ESA 2004, Theorem 2).** Sorting many groups at once, each of at most 2^((log n)^(1−ε)) keys, takes O(n/ε) expected time in total, in the same word-RAM model, for any w. v48 no longer needs it.
- **v49.** The family F_h (every trie node at its own position, w = n − 1) is the generic hard case. In the interval-cut cost model, every algorithm pays at least n·log₂ n / log₂(3·log₂ n) (Theorem A). On F_h, v48 routing, v43 compact radix, the v41 histogram and comparison sort all fit that model (Lemma B), so they are capped at Θ(n log n / log log n) there. v47 prefix hashing escapes the model: recursive depth-halving cuts give O(n log log n) on F_h, given the cuts (Proposition D). BBN sorts F_h in expected O(n).
- **These are method-class limits, not word-RAM lower bounds.**
- **Correction (v50).** v49 §4 claimed that blind KR halving costs O(n log n) on F_h. That is false: with the minimum trick the total size is at most 2n, so F_h is linear for plain KR. v49 Proposition D is superseded; Theorem A, Lemma B and Corollary C stand.
- **v50 Theorem 1 (HR-sort).** Always correct. For every fixed input and every w, expected O(n + total instance size) with at most n keys per depth, and depth O(log(w/log n) + log log n). Linear when r(A) ≤ c log n.
- **v50 Proposition 3.** On the preorder family D_h (w = n − 1), no prefix cut is balanced, and HR-sort has total size Θ(n log n) (measured (log₂ n − 3.2)·n). BBN is linear on D_h because it packs short characters several per word.
- **v51 (small words).** Lemma 1: at prefix cut t, groups are the subtrees below the first edge on each path that crosses t. Theorem 2: HR51 (HR-sort + KR small-width termination + verified contraction cuts) keeps the KR-level worst case up to a factor 4, and is O(n) whenever every non-terminal instance gets a v48 stop or a contraction cut (continuing mass ≤ ¾m). Lemma 3: some cut always finishes ≥ (1 − σ)m/(2W) keys. Measured: HR51 costs 2.1n–2.7n on all small-word families tried; only D_h (w = n) grows. Hypothesis H (constant-fraction contraction cuts always exist in small words) would imply linear sorting there; it is unproved and most likely false, but no counterexample is known. **Superseded by v52: H is false.**
- **v52 (counterexample).** On the spread-block family S(h, k₀, W) (blocks of k₀ consecutive positions at independent random heights; upper nodes one position above their higher child), whp every prefix cut finishes at most (1+o(1))(k₀−1)/(W−h) of the keys for all group sizes up to 2^k₀−1, while r ≈ W. So H (k₀ = 4) and the multisort variant H′ (k₀ ≈ (log n)^(1−ε)) are false in small words. HR51 cost on S measured 2.30 → 3.47 per key for n = 2^10 … 2^16 (Proposition 2: Θ(n log(w/log n)), sketch). S is not shown hard for other methods.
- **v53 (masked cuts).** Lemma 1 (exact, checked on 11,996 random cases): a masked cut is structurally valid (pairs differing on M branch at a position in M) iff the nodes with positions in M are upward closed and every frontier subtree is constant on M. Some masks give correct output only by luck (672 of 11,996). Proposition 2: on spread blocks, every correct mask (lucky included) containing a block position contains all block positions above it, so whp it acts as a prefix cut and v52's bound holds. Proposition 3: on D_h and F_h the peel mask gives total work ≤ 2n (measured 2.0n), but the mask comes from an oracle (the full trie).
- **v54 (per-key cuts).** Batched per-key binary search over cut positions (one hash pass per round) returns each key's exact block cut on spread blocks (Proposition 1, verified n = 2^10 … 2^16) in ⌈log₂(W+1)⌉ rounds; the full sort costs Θ(n log W) (measured 9.1–10.2n vs HR51 2.6–3.4n). Per-key search is a predecessor search, which Pătraşcu–Thorup rule out in O(1) for this regime (qualitative appeal, not a new lower bound). **Status:** in small words every project tool is at the KR/AHNR level Θ(n log log n) on S; Han–Thorup's O(n√log log n) is better asymptotically; linear time remains open.
- **v55 revision (paper read in full).** Han–Thorup Theorem 7: deterministic linear splitting into diverse sets of ≤ √n elements (duplicate sets any size), via (a) splitting over n^(1/3) splitters suffices (Lemma 13), (b) derandomized signature sorting (Lemma 14), (c) packing about q³ reduced keys per word when W ≤ (log n)^5 (Lemma 16), and (d) character-by-character bucketing whose per-key cost O(1 + (log n − log n_c)/log n + 1/q) telescopes to O(1) (Lemmas 17–18). Randomized sort: ⌈√log p⌉ splittings, then ⌈√log p⌉ signature rounds with r = 2^√log p, then bucket sort; p = log U/log n. **Correction to v50/v53/v54:** packing does pay in small words for signature-reduced keys; only linear-time packed sorting needs w ≳ log² n log log n. Measured: the v48 test inside Han–Thorup's splitting only succeeds on hard families once groups are about 11 keys, so it adds nothing there; on easy inputs it succeeds before any splitting (portfolio/pre-filter).
- **v56 (exploration before expert review; outlines with independent implementations, no written proofs).** (1) **Prior art:** Definition 1 and Lemmas 3–4 of the paper are "distinction bit positions" in Kwon et al., arXiv:2009.11543 (text read and confirmed); also Fredman–Willard §4 and Pătraşcu–Thorup 2014. The paper's novelty claim must shrink to: sorting without knowing the positions, with a time bound in their number. (2) **Stronger bounds:** A: O(n(1 + log(1 + r/log n))) for every input (three independent implementations); D: O(n + Σ_x log(1 + ρ_x/log n)), containing A and Andersson–Nilsson for one-word keys; B′: O(n(1/ε + log(1 + r_m/log n))) with r_m the positions of nodes having ≥ m keys on each side; C/E: O(n(1 + √log(1 + r/log n))), containing Han–Thorup's Theorem 3, conditional on their Theorem 7 as a black box. (3) **Paper fixes:** Theorem 10 needs no hypothesis; r ≤ ρ ≤ min(q, n−1) with ρ the GF(2) rank of the XOR differences, and a Gaussian-elimination baseline handles most of Table 1; r is not translation invariant; small errors listed in the audit. (4) **Correction:** v52 Proposition 2 and the S column of v54 §4 are wrong; S is not a barrier for prefix-hashing recursions (re-run by `02_Source_Code/theory_v56/jb_check.py`). (5) Model lower bound J(a): the paper's O(n·r/log n) is tight for certified position reading. Details and confidence levels: `theory_v56/v56_directions_report.md`; all agent reports: `02_Source_Code/theory_v56/workflow_result.json`.
- **v57 (written proof; audited by AI agents only; conditional).** Theorem O (MaskSort): n words that are zero outside a mask of ρ positions are sorted by an always-correct randomized algorithm in expected O(n(1 + √log(1 + ρ/log n))) time and O(n) space, for every w ≥ log n. Theorem C: every array is sorted in expected O(n(1 + √log(1 + r(A)/log n))) time and O(n) space. Proved in `theory_v57/masksort.tex` from two black boxes (Han–Thorup FOCS 2002 Theorem 7, called only on sets of s ≥ 4 words with w < 29³(log s)⁶; Andersson–Hagerup–Nilsson–Raman for w ≥ ⌈log n⌉³, converted in the note to an always-correct form) and Lemmas 2, 3, 4, 6, 8 of the paper draft. New lemmas: β_t(x) = ⌊ax/2^(w+t)⌋ is order-preserving with nested classes (H1), and a window of ℓ bits separates two classes except with probability ≤ 8·2^(−ℓ) (H2; machine-checked exhaustively for w ≤ 14, largest observed value 4·2^(−ℓ)). Theorem C gives Han–Thorup's bound when log U ≥ (1+ε)·log n but is not an independent proof of it. One audit round by five agents found no critical or major error; 16 distinct minor findings were repaired. **Not verified:** the proof of Han–Thorup's Theorem 7, novelty, and anything by a human reader.
- **v58 (literature search; AI agents plus the session assistant's checks; no human review).** No paper found states Theorem C, Theorem O, Lemma H2 for multipliers in [2^(w−1), 2^w), or signature sort with fields holding equal numbers of positions; each is **partly known**. Prior art that must be cited: R(A) is Fredman–Willard's B(S), Andersson–Miltersen–Thorup's significant bit positions and Kwon et al.'s distinction bits; the rank step is Andersson–Miltersen–Thorup's Algorithm D (its printed tie rule is wrong, corrected by Vrba–Halvorsen–Griwodz 2014; the project's lemma already uses the correct rule); ranking all keys in a random sample is in Raman 1990, Albers–Hagerup 1997 and Král 2021. **Scope:** Belazzougui–Brodal–Nielsen sort in linear time for w = Ω(log² n loglog n), so the theorems can beat known bounds only for log n ≪ w = o(log² n loglog n), by at most √(loglog n); and Han–Thorup on the keys stripped above their highest branching position (or shifted to the mask's span) already gives O(n√log(D/log n)), so a gain needs positions sparse within their span. No journal version or erratum of Han–Thorup's Theorem 7 exists in the sources searched; no theorem states Andersson et al. in always-correct form with O(n) space. C5–C8 and C10–C12 partly known; C9 not found (few searches). "Not found" means not found in the searches listed in `theory_v58/v58_literature_report.md` §5. Details: `theory_v58/v58_status_note.md`.
- **v59 (written proofs of v56's A, D, B′; audited by AI agents only).** In `theory_v59/branching_halving.tex` (revision 3), on the word RAM with multiplication and no division, with Fredman–Willard's word-size constants for O(1) msb. **Theorem A:** every array of N words (n distinct) is sorted by an always-correct algorithm in expected O(N + n(1 + log(1 + r(A)/log n))) time and O(N) space, for every w ≥ log N. **Theorem D:** expected O(N + Σ_x log(1 + ρ_x(D)/log n)), where ρ_x counts the branching positions at or above x's distinguishing position; D implies A and contains Andersson–Nilsson's O(n log(B̄/log n + 2)) for one-word keys, with or without repeated keys (factor 3). **A and D use no black box**: only hashing, radix sort, mergesort, msb and the paper's Lemmas D2, D3, D4, D8, which the note's appendix proves. **Theorem B′** (rational ε = a/b, n ≥ n_ε): expected O(N + n(1/ε + log(1 + r_m(D)/log n))) with a constant independent of ε, where r_m counts trie nodes with ≥ m keys on each side, m = ⌊2^⌊⌊log n⌋^(1−ε)⌋/(4⌈log n⌉²)⌋. It is conditional on Pagh–Pagh–Thorup ESA 2004 Theorem 2 (restricted form, five stated assumptions; proof not checked) and, for w ≥ ⌈log n⌉³, on Andersson et al. via v57's Lemma LV. It is asymptotic only: n_ε = max{b⁴, 2^(ℓ*+1)} ≥ 2^12, e.g. 2^441 for ε = 1/2. Core: Proposition K (top-down halving over R(S), children never larger than the parent, linear space), Lemma K2 (balanced trees: |X|(2 + 2 log(1 + ρ/λ))), Lemma K3 (spine charging: Σ_x(4 + 3 log(1 + π_x/λ)); no constant below 3.13 can replace 4). Corrected: the draft's Σ n_{i+1} ≤ 2n is false (< 3n, and 3 is tight). Proposition T: for the msb-bucket rule any splitters with buckets ≤ q contain R_{q+1}(D). Three audit rounds (14 agents) found no critical or major error (29 + 9 + 4 minor, all fixed); the session assistant read all of revision 2 and made revision 3. **Not verified:** the proofs of the two black boxes, anything by a human reader, novelty. Details: `theory_v59/v59_status_note.md`.
- **v60 (paper; written and audited by AI agents, read in full by the session assistant; no human review).** `paper_v60_branching_positions/branching_positions.tex` (97 pp., revision 3) contains:
  - v59's A and D as Theorems 1.1 and 1.2, unconditional;
  - v57's O and C as Theorems 1.3 and 1.4, conditional on BB1 (Han–Thorup's Theorem 7) and BB2 (Andersson et al., through Lemma D.4);
  - v59's B′ as Theorem 1.5, conditional on BB3 (Pagh–Pagh–Thorup's Theorem 2, in restricted form under five stated assumptions) and on BB2 for w ≥ ⌈log n⌉³; asymptotic only.

  **No claim beyond v57 and v59 is added.**

  New in the text:
  - the scope comparison: A and D beat Han–Thorup's O(n√loglog n) only if log(1 + r/log n) = o(√loglog n). On families (A) and (B) the gain is Θ(loglog n) against the bounds not resting on BB1, and Θ(logloglog n) against those that do (BBN14 §6);
  - the answer to the PEXT objection;
  - the BB1 regime note: in all calls, the exponent of Han–Thorup's long-word Lemma 15 stays below 33.

  Corrections carried in:
  - inserting one word covers all three cases (Remark 2.5);
  - the random-keys bound uses τ = ⌊3 log N⌋;
  - the wording of family (A);
  - the unsupported claim that Kirkpatrick–Reisch is not linear-space is removed; with hashing it is linear-space (Andersson–Nilsson §5.1.2).

  Audits: 20 agents found 0 critical points, 3 major (the KR space claim, the length, and the missing comparison with the best known bounds; all fixed) and 105 minor.

  **Not verified:** a human reading; the proofs of BB1–BB3; the novelty of per-word and heavy-node bounds and of top-down halving.

  Details: `paper_v60_branching_positions/v60_status_note.md`.
- **v61 (second literature search by AI agents, and revision 4 of the paper; no human review).** The search covered the gaps v58 left: about 6,700 records screened, 22 works verified, 61 new audited references (`theory_v61/v61_literature_report.md`, `references_v61.json`).
  - **Partly known:**
    - The per-word charging of Lemma 3.11 is the analysis of prefix doubling with discarding for suffix sorting (Dementiev, Kärkkäinen, Mehnert, Sanders, ALENEX 2005 / JEA 2008, §4): O(Σ_i log(1 + d_i)) items, d_i the length of the distinguishing prefix.
    - The spine of Lemma 3.11 is the decision tree of Bentley–Yao's doubling algorithm for unbounded search.
    - Sorted batches have been passed top-down through the van Emde Boas recursion, for insertions, over all bits and without ranks (Gu et al., SPAA 2023).
    - Buckets have been formed by the trie of a random sample (Sinha–Zobel, JEA 2005) and by count-bounded prefixes (Trellis, SIGMOD 2007; PreCache, EDBT 2010).
    - Heavy leaves correspond to the σ-leaves of suffix trays (Cole–Kopelowitz–Lewenstein).
  - **Not found** (in the searches listed in the report, §4):
    - a sorting bound in r(A), ρ_x or r_m;
    - the batched halving over branching positions (Proposition 3.9);
    - the charge of Lemma 3.11 counted in branching positions, divided by λ;
    - Lemma 5.2 (H2), as a statement or as folklore; the closest is Woelfel MFCS 1999, Theorem 1(2), with the multiplier uniform modulo 2^(w+τ+ℓ), whose bound does not pass to [2^(w−1), 2^w);
    - heavy-leaf minima as splitters, a bound in r_m, Proposition 6.4;
    - lower bounds in r(A) or any other trie parameter.
  - **Imported results:**
    - The Andersson–Nilsson convention for repeated strings is confirmed (AN94 §3.1; Nilsson's thesis, Definition 1.2), so Corollary 4.4 is right.
    - Pagh–Pagh–Thorup's proof uses log n/log q fields per round, a number between one and two when q > √n, which Theorem 1.5 allows only for ε < 1/loglog n. Read with max{2, ⌊log n/log q⌋} fields, the bound stays O(n/ε); Appendix D.3 now states this reading inside assumption (b).
    - Han–Thorup Theorem 7: no full version, erratum or re-proof; Han FAW 2015's body was inaccessible. A dependence on the word-length exponent could hide only in the linear term of HT Lemma 14.
    - The paper had cited Brodnik–Miltersen–Munro for sorting lower bounds, which it does not contain; replaced by Dittert–O'Donnell and Borodin–Cook.
  - **Revision 4** (`paper_v61_branching_positions/`, 100 pp., `CHANGES_r4.md`): citations and narrowed novelty claims; the D.1 and D.3 readings; the note on preparation now discloses that AI agents ran the literature searches. **No theorem, proof or bound changed.**
  - **Audits:** three AI agents audited the edits (no mathematical error; 3 major and 18 minor points on wording and sources, all fixed), and one rechecked the fixes (5 small problems, fixed).
  - **Not verified:** a human reading of the proofs or of the related work; the bodies of Han 2015, Hagerup 1998 and Dietzfelbinger 1996.

  Details: `theory_v61/v61_status_note.md`.
- **v62 (exploration of the owner's two ideas; 108 AI agents; AI skeptics on about 52 claims; no human review).** The full report is `theory_v62/v62_exploration_report.md`; corrected forms are in its §7.
  - **Proved and verified (with fixes):**
    - Uniform keys: E r = min(w, 2 log N) ± O(1). Theorem D's sum is ≤ 2N + √N log N. Keys with a prefix longer than λ + loglog n are at most about 2/log n of the input (uniform F3).
    - **w − r is not a hardness parameter:** padding with unused positions changes it at will and changes no bound (parameter F3). Equal (n, w, r) inside the middle regime can give Theorem D cost O(n) or Θ(n log(r/log n)) (uniform F4).
    - Sorting i.i.d. draws from every Unif(T) in linear time and space is equivalent to the goal (uniform F1). Bounded density with deficiency Δ is equivalent to word length log n + Δ (uniform F2; the middle regime only when w is itself in it).
    - **Sparse-block sorting (gap_peeler SB, Lemma C′):** keys with ≤ k nonzero f-bit blocks and log₂ N_k ≤ λ/3 sort in O(n + nkmf/λ). Hence RS2, RSU and every zero-fill RS family (μ ≥ 6(L+1)) are linear, unconditionally. The parity gather PG does the same for RS2H with prefix-determined fills. Z0 (block-OR code) does the same for RBdet. The session assistant checked SB line by line.
    - **Compression equivalence:** for a monotone map, collision groups are intervals. Computing, on every input in linear time, a split with a constant fraction of keys in groups of ≤ 2^(w^(1/3)) keys is equivalent to linear sorting (compress E; reduction R2, R5, R5p; hardcore F1; gap_finishing P). The finishing step is unconditional for w ≤ λ^(5/2) by a joint signature multisort (gap_finishing M1/M), asymptotically, for n around 2^(2^31).
    - Theorem E, conditional on BB1 and BB2: O(N + Σ_x √log(1 + ρ_x/log n)) (hybrid E).
    - One round of projection onto ≤ cλ positions (any P, any function) finishes a vanishing fraction of RSU/RSUH (gap_peeler AP1, restricted class).
  - **Restricted-model lower bounds (verified; not word-RAM bounds):** prefix-cut recursions with any cut rule, including an oracle, cost Θ(n log(w/log n)) on RS2 (dichotomy C1, lowerbound LB-main, ThmC-check) and on RSU (gap_rsu U). On the two-offset families, the prefix-cut cost is Θ(n(1 + Σ_{j>j0} β_j)) (dichotomy T2, P3). Signature recursions without splitting cost Θ(n log p) (signature L, Lmu). In M*, reaching √n-size instances on RS2 costs Ω(nL/log L) (HT-separation).
  - **Witness:** RSUH (random offsets plus pseudo-random prefix-determined fills). Theorems A and D cost Θ(nL) on it; Theorem C, conditional, O(n√L); BB1 plus KR, a sketch, O(n log L). No linear peeler is known.
  - **Not verified:** a human reading; the novelty of SB, PG and the joint multisort; many supporting claims (listed in report §7).

  Details: `theory_v62/v62_status_note.md`.
- **v63 (attack on RSUH; Lean proofs; AI agents; no human review).** The full report is `theory_v63/v63_rsuh_report.md`; corrected forms are in its §8.
  - **RSUH is linear**, by four Las Vegas O(n) algorithms verified by skeptics:
    - **DSC** (predecessor explorer; holds/holds). Sort a 1/λ sample, output the full cubes of dense sample-trie nodes in order, then hash every key into them. It sorts every μ-cell set (complete μ-bit cubes that are trie nodes) in expected O(n) when 2^μ ≥ 12λ², with no parameter and no assumption on fills. Lemma CELL: every RS-type family with per-(unit, leaf) offsets and complete scale-1 cubes is a μ-cell set. The session assistant checked D1, D2 and the time proof.
    - **MASKHASH** (holds/holds; correctness core Lean-checked).
    - **MD** (holds/holds).
    - **UH** (holds with fixes).
  - v62's conjecture that no O(1)-operation code compresses RSUH is false.
  - **Restricted lower bounds:**
    - Theorems A/B prove v62's Conjecture AP-k in the stronger model AP+: Θ(L/log(cL)) rounds, asymptotic, L ≥ 26–29.
    - Theorem BT: black-box Han–Thorup plus KR needs Θ(n log L) on RSUH.
    - ADV: RSUH is not shape-readable with n^ε advice, for ideal random fills only.
    - N1/CorN/Proposition 1: per-key rank of instance queries takes O(1) cell probes, and offline problems take O(n) probes, so no cell-probe lower bound for sorting exists in this form.
  - **New witness RSUH-T** (private random bits below each key's scale-1 band): DSC, MASKHASH, MD and UH provably fail on it (Lemma TI, TI-tools; holds with fixes). In a masked-dictionary model, O(L/log L) rounds suffice (MC); the lower bound is a sketch with verdict unclear.
  - **Lean** (`02_Source_Code/lean_proofs/`): 13 deterministic lemmas machine-checked with standard axioms only, and recompiled by the session assistant:
    - v48 Lemmas 2 and 4;
    - v62 Lemma F, Lemma C′ (main identity), SB1/SB2, the AP1 count and padding invariance;
    - the correctness cores of MASKHASH, UH (Cover, Exact) and DSC (D1), and the finite core of Lemma I.

    Formalizing found no mathematical error and made a few implicit hypotheses explicit.
  - **Not verified:** a human reading; running-time and probabilistic statements in Lean; the novelty of DSC, MASKHASH and MD.

  Details: `theory_v63/v63_status_note.md`.
- **v64 (attack on RSUH-T; Lean; AI agents; no human review).** The full report is `theory_v64/v64_rsuh_t_report.md`; corrections are in its §8.
  - **HS-T** (holds with fixes): O(n log L) on RSUH-T, RS2T and RSM-local-T, **conditional on BB1**. The session assistant checked Lemmas FD and TW, the window test and the round count. The general form is O(n(k+1)(1 + b/λ)).
  - **GPC** (holds with fixes): O(n√L) without BB1 or division.
  - **RSM-local-T and RS2H-T are linear** (chase_arith RSM-T, PC, SL; holds with fixes).
  - **Separator:** Lemma ZI does not separate solved from unsolved families; Lemma CS (per-unit offset functions) does.
  - **Equivalences** (verified): MATE-1, lpm EQ with codewords given, literature Lemmas A/B/C.
  - **Restricted lower bounds:**
    - BPP in B(c), Ω(nL);
    - MA in FM;
    - LB-T/Theta in MD-AP+, Θ(L/log L) rounds (confidence 0.6–0.7);
    - BT-T in BB-TW, Θ(n log L);
    - BK in BB-TW(K);
    - PCL-LB in PCL_hom, Θ(n√L) (confidence 0.6).
  - **Representativeness:**
    - universal EQ: tail isolation is no restriction;
    - THETA: RSUH-T = Θ(RSUH);
    - RES: the residual contains the isolated keys, not "exactly" them;
    - KNOWN and OC: RSUH-T is easier than the general bound, given BB1 or Pătraşcu–Thorup.
  - **Lean:** V63B (6 files) and V64 (6 files), all recompiled clean.
  - **Not verified:** a human reading; BB1's uniformity; PK-T(K) (packed BB1 would give O(n)); many supporting claims.

  Details: `theory_v64/v64_status_note.md`.
- **v65 (the log L factor on RSUH-T; Lean; AI agents; no human review).** The full report is `theory_v65/v65_log_l_report.md`; corrected forms are in its §9.
  - **Not achieved:** any o(n log L) bound for RSUH-T.
  - **Unconditional O(n(1 + log(L/log L)))** for RSUH-T and RS-type families with complete units: BD, TBT and TB (all hold, or hold with fixes). Deterministic; no BB1, hashing, division or tables. The session assistant checked Theorem TBT (Lemmas GATHER, TRANSP, FOLD, POP). Not exercised in its regime; fallbacks not implemented.
  - **Theorem UB** (holds with fixes): packed bucketing by an l-bit label costs O(l/log N + (1 + log K)/K) per key for K ≤ N^(1−ε); matching LANE bound LB-LANE.
  - **Han–Thorup, read in full:**
    - cost formulas are normalised by the size of the current set (READ-LAW, NO-GLOBAL);
    - after one pass every part has between 2n^(5/6) − 1 and 4n^(5/6) keys or is a one-key median part (REAL; Lean);
    - a deep split to parts of m^ε keys takes Θ(1 + log(1/ε)) passes (DEEP-REAL; Lean);
    - a cheaper general deep split would improve their main theorem (DS-IMPL).
  - **Restricted lower bounds:**
    - Theorem U: n(log L − log log L − O(1))/c in model U, under hypotheses IND and cap, both necessary in the model;
    - Theorem LBM, in FSM, with the formal DEAD rule;
    - GM-SBD, HYB, MERGE, STAGE (LANE routing);
    - MV-HOM (one round with group-homogeneous words; Lean);
    - SCHED-LB and OPT (schedule models G and H).
  - **Reformulations** (verified): Theorem CM and Corollaries EQ, AI (anchors); Proposition ZK; Theorem RED.
  - **Corrections:**
    - the v65 brief's point 3 is false, and point 6 holds only with the local set size;
    - v64's PCL bound Θ(n√L) is model-specific;
    - the v55 paraphrase of Han–Thorup Lemma 17 misplaces "1 +";
    - per-round lower bounds do not add under free control.
  - **Lean:** V64B (6 files) and V65 (6 files), all recompiled clean.
  - **Not verified:** a human reading; membership of the real algorithms in model U (MEM); many supporting claims (report §9.2).

  Details: `theory_v65/v65_status_note.md`.
- **Paper draft (v48 write-up, polished for review; ON HOLD since v56; superseded by v60).** `paper_v48_branching_positions/branching_positions.tex` (9 pp.) with `REVIEW_NOTES.md`: v48 Theorems 1–2 with proofs (now Theorems 9–10), Proposition 5 (r ≤ longest distinguishing prefix), exact definitions of the example families, and Corollary 13 (portfolio with Han–Thorup): expected O(n·min{1 + r(A)/log n, 1 + √log(log U/log n)}) for every input. Unreviewed draft; novelty search not exhaustive. v58 §3 lists the citations it must add.
- **v55 (first version, superseded by the revision above).** Han–Thorup paper not accessible at first. From sources read in full: Belazzougui–Brodal–Nielsen §6 uses Han–Thorup's O(n) ordered splitting into O(√n)-sized sets; Pagh–Pagh–Thorup Lemma 4 (ideas from Han–Thorup) reduces key length by (log n)/(log q) per linear pass for groups of size ≤ q. Balancing s splitting levels with ≈ L/s reduction passes (L = log log n) gives O(n√L). Portfolio (HR51 interleaved with Han–Thorup): O(n·min(1 + a(A), √log log n)) for every input.

## Experimental evidence (not theorems)
- v25–v40 contain repeated C++ performance measurements vs NumPy, scalar radix and Google's Highway on specific CPU hardware and distributions.
- v39 was selected as a practical hybrid benchmark baseline after v40 gave non-uniform benefits. v41's user-supplied exact histogram improved selected sparse-bit and narrow-range cases.
- Historical benchmark numbers and reported test counts are from individual experimental reports; preserve provenance, CPU, compiler, flags, sample seeds and versions before comparing.

## Important research gaps
1. **Uniform success probability:** for each fixed input, construct+verify a cheap ordered partition with constant probability in expected linear word work.
2. **Amortized unresolved mass:** bound sum of unfinished element visits across rejected and accepted refinements; hard-pair reductions alone are insufficient.
3. **Computational model:** formalize word size `w`, allowed operations (msb, multiplication, shifts, hashing), word-width-independent constants and preprocessing.
4. **Sampling selection bias:** use independent samples for training and auditing; account for repetitions, failure events, and all rejections.
5. **Prefix selection:** v47 certifies some two-level partitions, but finding a suitable one for every array in expected `O(n)` remains unproved.
6. **Proof review:** independently audit every proposed expected-time bound and benchmark before submitting as a research result; historical notes may contain unverified implementation/model assumptions.
7. **Cut selection with hashing (after v49; partly done in v50):** v50 HR-sort uses verified sample cuts with a blind-halving fallback and proves a KR-level worst case. Open: a cut rule that provably beats KR on a well-described class, beyond the r-compact inputs and F_h.
8. **Intermediate regime (v49 Conjecture E):** prove or refute that, for log n < w < log² n / log log n, the position-reading tools need Ω(n·w/log n) on random-block tries.
9. **Novelty of v48:** ask an expert in word-RAM sorting whether the O(n(1 + r/log n)) bound is already known. Hagerup's STACS 1998 survey has not been read.
10. **Han–Thorup split lemma:** ordered subsets of size ≤ √n in linear time (deterministic; uses multiplication). Paper now read (v55 revision): the model is the standard word RAM with multiplication (used only for hashing); the proof is summarised in v55 §3.
11. **Hashing recursions in the intermediate regime (after v50):** find a test family like D_h that still works when w is small (positions must repeat), and prove a hashing-model lower bound or an algorithm with geometric per-level savings without packing.
12. **Certified masked hashing (v50 §6; analysed in v53):** valid masks are characterised exactly and split D_h by depth (O(n) with oracle masks). Open: find and certify masks from samples without the oracle.
13. **Hypothesis H (v51 §5):** resolved negatively in v52 (spread blocks). Remaining: masked cuts (v53) and per-key cuts (v54) do not escape S at linear cost; is S sortable in linear time by other means (e.g. Han–Thorup-style splitting adapted)? **Corrected in v56:** S is not a barrier for prefix-hashing recursions (blind KR stays at about 3.2n–3.6n); v52 Proposition 2 is withdrawn. A candidate replacement family (recursively spread bands, RS2) has an unaudited proof outline.

## Do not conflate
- The varying-bit count q(A) (v41/v43) with the branching-position count r(A) (v48); r ≤ q, and they can differ enormously.
- A lower bound for a method class in a stated cost model (v49) with a lower bound for word-RAM sorting.
- `O(n)` for 64-bit integers with the universal word-RAM `O(n)` target when `w` grows with `n`.
- A cost certificate with an algorithm that can always find such a certificate cheaply.
- Expected time over a *chosen input distribution* with expected time over *algorithm randomness for every fixed input*.
- Correctness tests and runtime benchmarks with full correctness and asymptotic proofs.
14. **Written proofs for v56:** C/E is written and agent-audited in v57; it still needs a human reader, and it rests on Han–Thorup's Theorem 7, whose proof was not checked (v58: no later version or erratum found; the agents disagree on whether its written proof is uniform in the word length, and v57's calls are covered either way). A, D and B′ were still outlines after v57. **Written in v59:** A and D unconditionally, B′ conditional on Pagh–Pagh–Thorup's Theorem 2 and asymptotic only; three agent audit rounds and the session assistant's reading (`theory_v59/v59_status_note.md`). All four (C/E, A, D, B′) still need a human reader. **v60** puts all of them into one paper draft (`paper_v60_branching_positions/`, with `REVIEW_NOTES.md` for a reviewer). **v61** ran the missing literature search for per-key (ρ_x) and heavy-node (r_m) bounds and for top-down halving, and made revision 4 of the paper (`paper_v61_branching_positions/`). It still has no human reader.
15. **Literature searches (v56, v57): run in v58; the gaps v58 left were searched in v61.** Remaining gaps:
    - The bodies of Han FAW 2015 (Theorem 7 in balanced form), Hagerup's STACS 1998 survey and Dietzfelbinger STACS 1996 (whether H2 is folklore) are still unread: not accessible in either search.
    - Thorup's STOC 2003 wording on the word length is known only from a citation context.
    - Google Scholar and DBLP were not used.
    - Most second-level citations were not followed (`theory_v61/v61_literature_report.md` §4–5).

    Questions for an expert:
    - Is H2 folklore?
    - Is Han–Thorup's Theorem 7 uniform in the word length? The doubt is now located in the linear term of their Lemma 14.
    - Are the batched halving over branching positions, or the charge of Lemma 3.11 in branching positions, known?

    See `theory_v58/v58_status_note.md` §4–5 and `theory_v61/v61_status_note.md` §3 and §7.
16. **The reformulated target (v62).** On every set, in expected linear time, split into ordered intervals with a constant fraction of keys in intervals of ≤ 2^(w^(1/3)) keys. Equivalently, rank all keys among a random n/log n sample in linear time. This is equivalent to the goal in the middle regime. First test case: RSUH at w ≈ λ^(3/2). Also open: a common generalisation of the SB/PG/Z0 codes that covers role mixing; the conjecture Φ_KR = Θ(1 + Λ″); partial batched predecessor lower bounds (`theory_v62/v62_status_note.md` §4).
17. **RSUH-T (v63).** Sort RSUH-T in expected O(n) at w = λ^(3/2). Or prove an ω(1) round bound in a model that contains DSC, MASKHASH, MD, UH and masked dictionaries; by Theorem MC such a bound cannot exceed O(L/log L). The missing piece is Lemma U for RSUH-T (`theory_v63/v63_status_note.md` §3.4).
18. **Lean coverage (v63).** Formalize further short lemmas (the list is in `theory_v63/v63_rsuh_report.md` §7.2). The running-time and probabilistic statements would need a word-RAM model and probability tools in Lean.
19. **Remove HS-T's log L factor on RSUH-T (v64).** Or find a packed BB1 with packing factor log L (PK-T(K), sketch), or one random unit-mate per key in O(n) (MATE-1). Also find a better maximum-entropy witness on which HS-T and Han–Thorup are both no better than O(n√L′) (candidate: the spread skeleton) (`theory_v64/v64_status_note.md` §3.5).
20. **Question NS (v65).** r groups of N atoms, independent balanced l-bit labellings, K ≤ log N lanes per word: is there a LANE(K) algorithm with expected cost o(r l N/(log N + K)), by letting words mix keys of different groups? A "yes" with word-RAM operations at cost 1/L per level sorts RSUH-T in O(n) (Theorem RED). Also open: a family-specific deep split; one anchor per key in O(n); a model that prices reading and movement together; formalizing GATHER, TRANSP and POP in Lean (`theory_v65/v65_status_note.md` §3.5).
