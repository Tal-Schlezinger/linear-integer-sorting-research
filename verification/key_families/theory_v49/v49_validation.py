#!/usr/bin/env python3
"""v49 validation: the 'fresh-position' hard family F_h and the limits of projection tools.

Reference checks only (Python big integers; timings meaningless). Checks:
  1. F_h construction: keys sorted by leaf order, delta(x,y) = position of LCA, r = q = n-1.
  2. Lemma B: v48 routing against any sample S on F_h has r(S) = |S|-1 and makes <= 2|S|+1 pieces.
  3. Projections that omit an ancestor's position can mis-order F_h (why certification is needed).
  4. Cost-model accounting: layered v48 routing on F_h costs ~ n log n / log log n
     and never beats the Theorem A lower bound n log2 n / log2(lambda).
  5. Escape: recursive v47 prefix hashing (cuts at half the remaining trie depth) sorts F_h
     with work ~ n log log n.
Outputs v49_results.csv next to this file.
"""
import csv
import math
import random
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT.parent / "theory_v48"))
from v48_validation import delta, fusion_ranks, r_of, q_of, make_projection  # noqa: E402


# ---------------------------------------------------------------- family F_h
def build_F(h):
    """Balanced trie of depth h; internal node with BFS index i (root 0) branches at
    position w-1-i, w = 2^h - 1. Key of leaf b_1..b_h has a 1 exactly at the positions
    of the nodes where its path turns right."""
    n = 1 << h
    w = n - 1
    keys = []
    for leaf in range(n):
        x, node = 0, 0
        for j in range(h):
            bit = (leaf >> (h - 1 - j)) & 1
            if bit:
                x |= 1 << (w - 1 - node)
            node = 2 * node + 1 + bit
        keys.append(x)
    return keys, w


def lca_position(a, b, h, w):
    """Position of the LCA of leaves a != b (BFS-numbered tree)."""
    j = 0
    while ((a >> (h - 1 - j)) & 1) == ((b >> (h - 1 - j)) & 1):
        j += 1
    prefix = a >> (h - j)
    return w - 1 - ((1 << j) - 1 + prefix)


def check_family(rng):
    rows = []
    for h in range(2, 11):
        keys, w = build_F(h)
        n = len(keys)
        assert keys == sorted(keys) and len(set(keys)) == n
        for _ in range(300):
            a, b = rng.sample(range(n), 2)
            assert delta(keys[a], keys[b]) == lca_position(a, b, h, w)
        assert r_of(keys) == n - 1 and q_of(keys) == n - 1
        rows.append((h, n, w))
    return rows


# ---------------------------------------------------------------- Lemma B
def check_routing_pieces(rng):
    checks = 0
    for h in (6, 8, 10):
        keys, w = build_F(h)
        n = len(keys)
        for _ in range(40):
            lo = rng.randrange(n - 4)
            hi = rng.randrange(lo + 4, n + 1)
            G = keys[lo:hi]
            s = rng.randint(1, min(len(G), 3 * h))
            S = sorted(rng.sample(G, s))
            assert r_of(S) == len(S) - 1  # all branching positions distinct
            ranks, member, rbits, _ = fusion_ranks(S, G, n)
            assert rbits == len(S) - 1
            # pieces: sample keys themselves + non-empty gaps
            gaps = {rk for rk, m in zip(ranks, member) if not m}
            pieces = len(S) + len(gaps)
            assert pieces <= 2 * len(S) + 1
            checks += 1
    return checks


def check_unsafe_projection():
    """Projecting F_3 onto a position that is not an ancestor's mis-orders an adjacent pair."""
    keys, w = build_F(3)
    # node BFS 3 = left-left child at depth 2; its position separates keys 0,1 only,
    # but node BFS 4 (left-right) position: key 3 (path L,R,R) has it set, key 4 (R,L,L) not.
    proj, _ = make_projection(1 << (w - 1 - 4))
    codes = [proj(x) for x in keys]
    violated = any(codes[i] > codes[i + 1] for i in range(len(keys) - 1))
    assert violated
    return codes


# ---------------------------------------------------------------- cost model runs
def layered_routing_cost(keys, rng, s_of_m):
    """Recursive v48-style routing on intervals of sorted keys; cost per step m*(1 + r(S)/log2 n)."""
    n = len(keys)
    lg = math.log2(n)
    cost = 0.0
    stack = [list(keys)]
    steps = 0
    while stack:
        G = stack.pop()
        m = len(G)
        if m <= 2:
            cost += m  # finish trivially
            continue
        s = min(m, s_of_m(m, n))
        S = sorted(rng.sample(G, s))
        ranks, member, rbits, _ = fusion_ranks(S, G, n)
        cost += m * (1 + rbits / lg)
        steps += 1
        buckets = {}
        for x, rk, mem in zip(G, ranks, member):
            if not mem:
                buckets.setdefault(rk, []).append(x)
        for b in buckets.values():
            if len(b) > 1:
                stack.append(b)
    return cost, steps


def prefix_hash_recursive(keys, d0, d1, w, offset, work):
    """Sort an F-subinstance whose nodes have absolute depths in [d0, d1).
    Cut at dm = mid depth: positions of nodes at depth < dm are all >= w - (2^dm - 1).
    'offset' = how far the current integers are shifted right relative to the original words."""
    work[0] += len(keys)
    if len(keys) <= 2 or d1 - d0 <= 1:
        return sorted(keys)  # <= 2 keys, or one trie level: constant-size base case
    dm = (d0 + d1) // 2
    t = (w - ((1 << dm) - 1)) - offset  # cut position in current coordinates
    groups = {}
    for x in keys:  # hash grouping by prefix: O(1) per key in the word RAM
        groups.setdefault(x >> t, []).append(x & ((1 << t) - 1))
    prefixes = prefix_hash_recursive(list(groups), d0, dm, w, offset + t, work)
    out = []
    for p in prefixes:
        low = prefix_hash_recursive(groups[p], dm, d1, w, offset, work)
        out.extend((p << t) | y for y in low)
    return out


def main():
    rng = random.Random(49)
    fam = check_family(rng)
    print("F_h construction checks for h=2..10: OK", fam[-1])
    print("Lemma B routing checks (r(S)=|S|-1, pieces<=2|S|+1):", check_routing_pieces(rng), "OK")
    print("unsafe projection mis-orders F_3, codes:", check_unsafe_projection())

    rows = []
    for h in range(6, 13):
        keys, w = build_F(h)
        n = len(keys)
        lg = math.log2(n)
        lam = 3 * lg  # lambda = a log2 n with a = 3 (Lemma B constant)
        lower = n * lg / math.log2(lam)
        cost_log, steps_log = layered_routing_cost(keys, random.Random(h), lambda m, n: max(2, int(math.log2(n))))
        cost_sqrt, _ = layered_routing_cost(keys, random.Random(h + 100), lambda m, n: max(2, int(math.isqrt(m))))
        work = [0]
        shuffled = keys[:]
        rng.shuffle(shuffled)
        out = prefix_hash_recursive(shuffled, 0, h, w, 0, work)
        assert out == keys
        row = dict(h=h, n=n, w=w,
                   lower_bound_over_n=round(lower / n, 2),
                   routing_s_logn_over_n=round(cost_log / n, 2),
                   routing_s_sqrt_over_n=round(cost_sqrt / n, 2),
                   nlogn_over_loglogn_over_n=round(lg / math.log2(lg), 2),
                   prefix_hash_work_over_n=round(work[0] / n, 2),
                   log2log2n=round(math.log2(lg), 2))
        assert cost_log >= lower and cost_sqrt >= lower
        rows.append(row)
        print(row)
    with (ROOT / "v49_results.csv").open("w", newline="") as f:
        wr = csv.DictWriter(f, fieldnames=list(rows[0]))
        wr.writeheader()
        wr.writerows(rows)


if __name__ == "__main__":
    main()
