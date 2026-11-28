#!/usr/bin/env python3
"""v48 validation: sorting by Patricia branching positions ("branching-mask bootstrap sort").

Reference implementation only. Python big integers and per-bit loops are used for the
projection; wall-clock time here says nothing about the unit-cost word-RAM claims.
What this script checks:
  1. Lemma 1  - R(A) equals the set of msb(x XOR y) over sorted-adjacent pairs (exhaustive, small w).
  2. Lemma 2  - projection onto R(A) is strictly order preserving on A.
  3. Lemma 4  - the batched fusion rank procedure returns the exact rank of ANY query word
                (exhaustive for w=4 over all sets S, random for larger w).
  4. Theorem 1 - the full algorithm sorts correctly on every family (incl. duplicates),
                completes when r(A) <= kappa, and its work proxies stay O(n).
  5. r(A) versus q(A) for the counterexample families of v42-v47.
Outputs: v48_families.csv, v48_scaling.csv next to this file.
"""
import bisect
import csv
import itertools
import math
import random
from pathlib import Path

ROOT = Path(__file__).resolve().parent


# ---------------------------------------------------------------- primitives
def msb(z):
    return z.bit_length() - 1


def delta(x, y):
    """Position of the most significant bit where x and y differ (x != y)."""
    return msb(x ^ y)


def popcount(m):
    return bin(m).count("1")


def varying_mask(vals):
    """v41/v43 mask: every bit that varies anywhere in the set (q = popcount)."""
    m = 0
    for x in vals:
        m |= x ^ vals[0]
    return m


def branching_mask_sorted(sorted_distinct):
    """M(S) = OR of 2^msb(s_j XOR s_{j+1}) over adjacent sorted pairs (Lemma 1)."""
    m = 0
    for a, b in zip(sorted_distinct, sorted_distinct[1:]):
        m |= 1 << delta(a, b)
    return m


def branching_mask_allpairs(vals):
    """Definition of M(A): OR of 2^delta(x,y) over all distinct pairs."""
    m = 0
    for x, y in itertools.combinations(set(vals), 2):
        m |= 1 << delta(x, y)
    return m


def r_of(vals):
    return popcount(branching_mask_sorted(sorted(set(vals))))


def q_of(vals):
    return popcount(varying_mask(list(vals)))


def positions_desc(mask):
    out = []
    while mask:
        p = msb(mask)
        out.append(p)
        mask ^= 1 << p
    return out


def make_projection(mask):
    """pi_R(x): bits of x at positions of R, most significant first.
    (Word-RAM version: O(1 + r/log n) static-table lookups, v43 Theorem 1.)"""
    pos = positions_desc(mask)

    def proj(x):
        c = 0
        for p in pos:
            c = (c << 1) | ((x >> p) & 1)
        return c

    return proj, len(pos)


def radix_sort_pairs(pairs, code_bits, n_ref):
    """Stable LSD radix sort of (code, payload) by code; digit size floor(log2 n_ref).
    Returns sorted list and number of passes (the word-RAM cost proxy)."""
    if not pairs or code_bits == 0:
        return list(pairs), 0
    d = max(1, int(math.log2(max(2, n_ref))))
    base = 1 << d
    items = list(pairs)
    passes = 0
    for shift in range(0, code_bits, d):
        counts = [0] * base
        for c, _ in items:
            counts[(c >> shift) & (base - 1)] += 1
        start, run = [0] * base, 0
        for i, k in enumerate(counts):
            start[i] = run
            run += k
        out = [None] * len(items)
        for c, v in items:
            key = (c >> shift) & (base - 1)
            out[start[key]] = (c, v)
            start[key] += 1
        items = out
        passes += 1
    return items, passes


# ---------------------------------------------------------------- Lemma 4
def fusion_ranks(S_sorted, queries, n_ref):
    """Batched exact rank of every query word among sorted distinct S.
    rank(x) = #{s in S : s < x}; also returns whether x is in S.
    Uses only: projection onto R(S), two radix sorts + merges, one msb per query."""
    k = len(S_sorted)
    mask = branching_mask_sorted(S_sorted)
    proj, rbits = make_projection(mask)
    codes = [proj(s) for s in S_sorted]
    assert all(a < b for a, b in zip(codes, codes[1:])), "Lemma 2 violated"
    passes = 0

    # step 1: code-neighbours via radix sort of query codes + merge with sample codes
    qc = [(proj(x), i) for i, x in enumerate(queries)]
    qs, p1 = radix_sort_pairs(qc, rbits, n_ref)
    passes += p1
    le = [0] * len(queries)  # le[i] = #{t : codes[t] <= proj(x_i)}
    t = 0
    for c, i in qs:
        while t < k and codes[t] <= c:
            t += 1
        le[i] = t

    # step 2: d = min delta to the (at most two) code neighbours; build e(x)
    ecodes, member, upper = [], [False] * len(queries), [False] * len(queries)
    for i, x in enumerate(queries):
        j = le[i]
        cands = []
        if j >= 1:
            cands.append(S_sorted[j - 1])
        if j < k:
            cands.append(S_sorted[j])
        if x in cands:
            member[i] = True
            ecodes.append((0, i))  # unused
            continue
        d = min(delta(x, y) for y in cands)
        hi = (x >> (d + 1)) << (d + 1)
        if (x >> d) & 1:  # x_d = 1: B lies in the 0-half; e1 = prefix 0 1...1
            e = hi | ((1 << d) - 1)
            upper[i] = True
        else:  # x_d = 0: B lies in the 1-half; e0 = prefix 1 0...0
            e = hi | (1 << d)
        ecodes.append((proj(e), i))

    # step 3: count sample codes <= / < code(e) by a second radix sort + merge
    es, p2 = radix_sort_pairs(ecodes, rbits, n_ref)
    passes += p2
    rank = [0] * len(queries)
    t_le = t_lt = 0
    for c, i in es:
        while t_le < k and codes[t_le] <= c:
            t_le += 1
        while t_lt < k and codes[t_lt] < c:
            t_lt += 1
        if member[i]:
            rank[i] = le[i] - 1
        else:
            rank[i] = t_le if upper[i] else t_lt
    return rank, member, rbits, passes


# ---------------------------------------------------------------- Theorem 1
def insertion_sort(b):
    b = list(b)
    for i in range(1, len(b)):
        x, j = b[i], i - 1
        while j >= 0 and b[j] > x:
            b[j + 1] = b[j]
            j -= 1
        b[j + 1] = x
    return b


def bootstrap_sort(A, c=3.0, kappa=None, rng=None):
    """Always-correct sorter. Expected O(n) word-RAM work whenever r(A) <= kappa (= c log2 n)."""
    rng = rng or random.Random(0)
    stats = dict(n=len(A), distinct=0, rounds=0, aborted=0, kappa=0, max_r_used=0,
                 sumsq_over_n=0.0, radix_passes_x_items_over_n=0.0, init_sort_over_n=0.0,
                 total_proxy_over_n=0.0)
    counts = {}
    for x in A:  # dedupe by hashing: expected O(n)
        counts[x] = counts.get(x, 0) + 1
    D = list(counts)
    n = len(D)
    stats["distinct"] = n
    if n <= 16:
        out = []
        for v in sorted(D):
            out.extend([v] * counts[v])
        return out, stats
    lg = math.log2(n)
    kappa = int(c * math.ceil(lg)) if kappa is None else kappa
    stats["kappa"] = kappa
    rng.shuffle(D)  # uniformly random insertion order
    n0 = max(2, math.ceil(n / lg))
    S = sorted(D[:n0])  # comparison sort of n/log n keys: O(n)
    work = n0 * math.log2(n0)
    stats["init_sort_over_n"] = n0 * math.log2(n0) / n
    ni, sumsq, radix_work = n0, 0, 0
    while ni < n:
        nxt = min(2 * ni, n)
        mask = branching_mask_sorted(S)
        r = popcount(mask)  # word-RAM: capped count, stops after kappa+1 bits
        if r > kappa:
            stats["aborted"] = 1
            out = []
            for v in sorted(D):  # fallback (comparison sort); correctness unaffected
                out.extend([v] * counts[v])
            stats["max_r_used"] = max(stats["max_r_used"], r)
            return out, stats
        stats["max_r_used"] = max(stats["max_r_used"], r)
        new = D[ni:nxt]
        ranks, member, rbits, passes = fusion_ranks(S, new, nxt)
        assert not any(member)
        radix_work += passes * (len(new) + nxt)
        buckets = [[] for _ in range(len(S) + 1)]
        for x, g in zip(new, ranks):
            buckets[g].append(x)
        merged = []
        for g in range(len(S) + 1):
            if g > 0:
                merged.append(S[g - 1])
            b = buckets[g]
            sumsq += len(b) ** 2
            merged.extend(insertion_sort(b))
        S, ni = merged, nxt
        stats["rounds"] += 1
        work += 6 * nxt  # mask, projections, merges, bucketing: constant per item
    out = []
    for v in S:
        out.extend([v] * counts[v])
    stats["sumsq_over_n"] = sumsq / n
    stats["radix_passes_x_items_over_n"] = radix_work / n
    stats["total_proxy_over_n"] = (work + sumsq + radix_work) / n
    return out, stats


# ---------------------------------------------------------------- families
def fam_repeated_digit(h, L):
    return [sum((((i >> j) & 1) * ((1 << L) - 1)) << (L * j) for j in range(h)) for i in range(1 << h)]


def fam_rank_parity(h, L):
    return [(i << L) | (((1 << L) - 1) if i & 1 else 0) for i in range(1 << h)]


def fam_two_populations(h):
    n, lg = 1 << h, h
    e = n // lg
    H = sum(1 << i for i in range(lg + 1, 4 * lg + 1))
    return list(range(n - e)) + [H + i for i in range(e)]


def fam_outliers(h, rng):
    n = 1 << h
    return [1 << (169 - k) for k in range(h)] + [rng.getrandbits(120) for _ in range(n - h)]


def fam_recursive(size, top, rng):
    """Hard family: every subtree branches at its own freshly chosen position."""
    out = []

    def rec(prefix, size, top):
        if size == 1:
            out.append(prefix)
            return
        d = rng.randrange(top // 2, top)
        half = size // 2
        rec(prefix, half, d)
        rec(prefix | (1 << d), size - half, d)

    rec(0, size, top)
    return out


def families(h, rng):
    n = 1 << h
    L = 3 * h
    return {
        "uniform_64": [rng.getrandbits(64) for _ in range(n)],
        "uniform_256": [rng.getrandbits(256) for _ in range(n)],
        "uniform_4096": [rng.getrandbits(4096) for _ in range(n)],
        "sorted_256": sorted(rng.getrandbits(256) for _ in range(n)),
        "duplicates_9_values": [rng.choice([rng.getrandbits(200) for _ in range(9)]) for _ in range(n)],
        "repeated_digit_v46_v47": fam_repeated_digit(h, L),
        "rank_parity_v46": fam_rank_parity(h, L),
        "two_populations_v45": fam_two_populations(h),
        "outliers_wide_v42": fam_outliers(h, rng),
        "recursive_subtree_positions": fam_recursive(n, 4 * n, rng),
    }


# ---------------------------------------------------------------- checks
def check_lemma1_lemma2(rng):
    checks = 0
    for w in (3, 4, 5):
        for _ in range(4000):
            k = rng.randint(2, min(12, 1 << w))
            S = rng.sample(range(1 << w), k)
            ss = sorted(S)
            assert branching_mask_sorted(ss) == branching_mask_allpairs(S)
            proj, _ = make_projection(branching_mask_sorted(ss))
            codes = [proj(s) for s in ss]
            assert all(a < b for a, b in zip(codes, codes[1:]))
            checks += 1
    return checks


def check_lemma4_exhaustive_w4():
    w, checks = 4, 0
    universe = list(range(1 << w))
    for bits in range(1, 1 << (1 << w)):
        S = [v for v in universe if (bits >> v) & 1]
        ranks, member, _, _ = fusion_ranks(S, universe, 16)
        for x, rk, mem in zip(universe, ranks, member):
            assert rk == bisect.bisect_left(S, x), (S, x, rk)
            assert mem == (x in S)
            checks += 1
    return checks


def check_lemma4_random(rng):
    checks = 0
    for w in (8, 16, 64, 200):
        for _ in range(300):
            k = rng.randint(1, 60)
            # structured sets: shared prefixes and few branching positions, plus pure random
            if rng.random() < 0.5:
                pos = rng.sample(range(w), min(w, rng.randint(1, 8)))
                base = rng.getrandbits(w)
                S = set()
                for _ in range(k):
                    v = base
                    for p in pos:
                        if rng.random() < 0.5:
                            v ^= 1 << p
                    S.add(v)
                S = sorted(S)
            else:
                S = sorted(set(rng.getrandbits(w) for _ in range(k)))
            Q = [rng.getrandbits(w) for _ in range(40)] + [s ^ (1 << rng.randrange(w)) for s in S] + S
            ranks, member, _, _ = fusion_ranks(S, Q, 64)
            for x, rk, mem in zip(Q, ranks, member):
                assert rk == bisect.bisect_left(S, x)
                assert mem == (x in set(S))
                checks += 1
    return checks


def main():
    rng = random.Random(48)
    print("Lemma 1+2 random sets:", check_lemma1_lemma2(rng), "OK")
    print("Lemma 4 exhaustive w=4 (all 65535 sets x 16 queries):", check_lemma4_exhaustive_w4(), "OK")
    print("Lemma 4 random w in {8,16,64,200}:", check_lemma4_random(rng), "OK")

    # correctness on many small arrays, including duplicates and tiny kappa (forces fallback)
    small = 0
    for n in range(0, 300, 7):
        for case in range(4):
            wbits = rng.choice([4, 8, 64, 130])
            A = [rng.getrandbits(wbits) for _ in range(n)]
            for kap in (None, 2):
                out, _ = bootstrap_sort(A, kappa=kap, rng=random.Random(case))
                assert out == sorted(A)
                small += 1
    print("small-array correctness (incl. forced fallback):", small, "OK")

    rows = []
    h = 12
    for name, A in families(h, rng).items():
        out, st = bootstrap_sort(A, rng=random.Random(1))
        assert out == sorted(A)
        row = dict(family=name, n=len(A), log2n=h, q=q_of(A), r=r_of(A), **{k: (round(v, 3) if isinstance(v, float) else v) for k, v in st.items() if k not in ("n",)})
        rows.append(row)
        print(f"{name:28s} q={row['q']:6d} r={row['r']:5d} kappa={row['kappa']} aborted={row['aborted']} "
              f"rounds={row['rounds']} sumsq/n={row['sumsq_over_n']} total/n={row['total_proxy_over_n']}")
    with (ROOT / "v48_families.csv").open("w", newline="") as f:
        wr = csv.DictWriter(f, fieldnames=list(rows[0]))
        wr.writeheader()
        wr.writerows(rows)

    # scaling: work proxies per key should stay bounded as n grows
    srows = []
    for h in range(8, 16):
        for name in ("uniform_256", "repeated_digit_v46_v47", "rank_parity_v46"):
            n = 1 << h
            A = (fam_repeated_digit(h, 3 * h) if name.startswith("repeated") else
                 fam_rank_parity(h, 3 * h) if name.startswith("rank") else
                 [rng.getrandbits(256) for _ in range(n)])
            out, st = bootstrap_sort(A, rng=random.Random(h))
            assert out == sorted(A)
            srows.append(dict(family=name, n=n, r=r_of(A), rounds=st["rounds"], aborted=st["aborted"],
                              sumsq_over_n=round(st["sumsq_over_n"], 3),
                              radix_over_n=round(st["radix_passes_x_items_over_n"], 3),
                              total_over_n=round(st["total_proxy_over_n"], 3)))
    with (ROOT / "v48_scaling.csv").open("w", newline="") as f:
        wr = csv.DictWriter(f, fieldnames=list(srows[0]))
        wr.writeheader()
        wr.writerows(srows)
    for s in srows:
        print(s)

    # random keys: Pr[r(A) > 3 log2 n] <= 1/n (proof in note); empirical check
    viol = trials = 0
    for h in (8, 10, 12):
        for _ in range(40):
            A = [rng.getrandbits(256) for _ in range(1 << h)]
            trials += 1
            viol += r_of(A) > 3 * h
    print(f"random 256-bit keys with r > 3 log2 n: {viol}/{trials}")


if __name__ == "__main__":
    main()
