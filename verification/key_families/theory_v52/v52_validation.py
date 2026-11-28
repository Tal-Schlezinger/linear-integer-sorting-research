#!/usr/bin/env python3
"""v52 validation: a counterexample family to Hypothesis H (v51 §5): spread blocks.

S(h, k0, W): n = 2^h keys, a complete binary trie of depth h.
  * The bottom k0 levels form 2^(h-k0) blocks (complete subtrees of 2^k0 keys). A block whose
    root sits at height y uses positions y, y-1, ..., y-k0+1 (one per level, consecutive).
  * Block heights y are independent and uniform in [k0-1, W-1-(h-k0)].
  * Every node above the blocks branches one position above its higher child.
Keys carry only turn bits, so the Patricia trie is exactly this structure.
Prediction (v52 Prop. 1): at every prefix cut, at most about (k0-1)/(W-h) of the keys finish
(groups of size 2..2^k0 - 1 lie inside one block's span).
Outputs v52_results.csv.
"""
import csv
import math
import random
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
for sub in ("theory_v48", "theory_v49", "theory_v50", "theory_v51"):
    sys.path.insert(0, str(ROOT.parent / sub))
import v51_validation as v51  # noqa: E402
from v48_validation import r_of  # noqa: E402


def fam_spread_blocks(h, k0, W, rng):
    B = 1 << (h - k0)
    ylo, yhi = k0 - 1, W - 1 - (h - k0)
    assert ylo < yhi
    ys = [rng.randint(ylo, yhi) for _ in range(B)]
    keys_by_block = []
    for y in ys:
        blk = []
        for i in range(1 << k0):
            blk.append(sum(((i >> (k0 - 1 - j)) & 1) << (y - j) for j in range(k0)))
        keys_by_block.append(blk)
    # upper trie over blocks: node position = 1 + max(children positions); add turn bits
    # level arrays: (position, list of (block index range))
    pos = list(ys)  # positions of current level's nodes (block roots)
    upper_bits = [0] * B
    width = 1  # blocks per node at current level
    while len(pos) > 1:
        nxt = []
        for a in range(0, len(pos), 2):
            p = 1 + max(pos[a], pos[a + 1])
            nxt.append(p)
            # right child's blocks get a 1 at p
            first_right = (a + 1) * width
            for b in range(first_right, first_right + width):
                upper_bits[b] |= 1 << p
        pos = nxt
        width *= 2
    keys = [upper_bits[b] | x for b in range(B) for x in keys_by_block[b]]
    assert keys == sorted(keys) and len(set(keys)) == len(keys)
    assert max(keys).bit_length() <= W
    return keys, ys


def contraction_profile(A, max_small):
    """For every cut t: fraction of keys in groups of size 2..max_small (they finish at once)."""
    M = 0
    for x in A:
        M |= x ^ A[0]
    lo, hi = (M & -M).bit_length() - 1, M.bit_length()
    best = 0.0
    m = len(A)
    for t in range(lo + 1, hi + 1):
        g = {}
        for x in A:
            k = x >> t
            g[k] = g.get(k, 0) + 1
        dying = sum(c - 1 for c in g.values() if 2 <= c <= max_small)
        best = max(best, dying / m)
    return best


def main():
    rng = random.Random(52)
    rows = []
    for h in (10, 12, 14, 16):
        W = h * h
        for k0 in (4,):
            A, ys = fam_spread_blocks(h, k0, W, rng)
            n = len(A)
            L = (W - 1 - (h - k0)) - (k0 - 1) + 1
            pred = (k0 - 1) / L
            best_m0 = contraction_profile(A, v51.M0 + 1)       # H: groups up to M0+1 = 9 finish
            best_blk = contraction_profile(A, (1 << k0) - 1)   # any proper sub-block group finishes
            best_big = contraction_profile(A, 1 << (k0 + 2))   # H'-style: groups up to 4 blocks finish
            row = dict(h=h, n=n, W=W, k0=k0, r=r_of(A), predicted_max_fraction=round(pred, 4),
                       best_cut_M0=round(best_m0, 4), best_cut_subblock=round(best_blk, 4),
                       best_cut_upto_4_blocks=round(best_big, 4))
            for label, flags in (("hr51", (True, True, True)), ("hr50", (False, True, True)),
                                 ("kr_only", (False, False, False))):
                out, st = v51.hr51(A, *flags, rng=random.Random(h))
                assert out == sorted(A)
                row[f"{label}_mass"] = round(st.mass / n, 2)
                row[f"{label}_levels"] = len(st.levels)
                if label == "hr51":
                    row["hr51_contractions"] = st.contractions
                    row["hr51_v48_stops"] = st.v48
                    row["hr51_batch_stops"] = st.batch
            row["kr_bound_1_plus_log2_W_over_h"] = round(1 + math.log2(W / h), 2)
            rows.append(row)
            print(row)
    with (ROOT / "v52_results.csv").open("w", newline="") as f:
        wr = csv.DictWriter(f, fieldnames=list(rows[0]))
        wr.writeheader()
        wr.writerows(rows)


def large_blocks():
    """H'-regime check: blocks of 2^k0 keys, groups up to 2^k0 - 1 allowed to finish."""
    lines = []
    for h, k0 in ((14, 6), (16, 6), (16, 7)):
        W = h * h
        A, _ = fam_spread_blocks(h, k0, W, random.Random(h + k0))
        L = (W - 1 - (h - k0)) - (k0 - 1) + 1
        d = dict(h=h, k0=k0, W=W, allowed_group=(1 << k0) - 1, pred=round((k0 - 1) / L, 4),
                 best=round(contraction_profile(A, (1 << k0) - 1), 4))
        print(d)
        lines.append(str(d))
    (ROOT / "v52_large_blocks.txt").write_text("\n".join(lines) + "\n", encoding="utf-8")


if __name__ == "__main__":
    if "--large" in sys.argv:
        large_blocks()
    else:
        main()
