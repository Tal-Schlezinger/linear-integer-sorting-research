"""Theorem C of SPEC.md (v57): the rank step (paper Lemma 6 done with two MASKSORTs and one msb
per key) inside the draft paper's doubling algorithm (Section 5 of branching_positions.tex).

Reference implementation: logic only.  BB2 (w >= (log n)^3) is not implemented; the doubling
algorithm is run for every word size (it is correct for every word size).
"""
import math
import random

from masksort import MaskSort, Params, mergesort, msb


def branching_mask(S_sorted):
    """Mask of R(S) for a sorted list of distinct words (paper Lemma 3: adjacent pairs suffice)."""
    m = 0
    for x, y in zip(S_sorted, S_sorted[1:]):
        m |= 1 << msb(x ^ y)
    return m


def rank_step(S, N, w, params=None, rng=None, stats=None, a=None, share_tables=False):
    """S: sorted distinct words.  N: words not in S (need not be distinct).
    Returns rank_S(x) = #{s in S : s < x} for every x in N, computed as in SPEC "Theorem C from
    Theorem O": P = R(S), mask M_S;
      1. MASKSORT the multiset {x AND M_S : x in S union N}; read off for every x in N its code
         neighbours y-, y+ among S (merge of the sorted list with the sorted S-codes);
      2. one msb: d = msb(min(x xor y-, x xor y+)); e(x) as in Lemma 6;
      3. MASKSORT {e(x) AND M_S} union {s AND M_S}; read off #{t : c_t <= code(e)} or #{t : c_t < code(e)}.
    Masked words stand for codes: x -> x AND M_S and x -> pi_P(x) induce the same order."""
    k = len(S)
    assert k >= 1
    MS = branching_mask(S)
    sm = [s & MS for s in S]
    assert all(u < v for u, v in zip(sm, sm[1:])), "paper Lemma 4 violated"
    rng = rng or random.Random(0)
    # ---- first MASKSORT
    ms1 = MaskSort(MS, w, params, rng, a, share_tables)
    out1 = ms1.sort(sm + [x & MS for x in N])
    le = {}
    t = 0
    prev = None
    for v in out1:                       # merge with the sorted codes of S
        if v == prev:
            continue
        prev = v
        while t < k and sm[t] <= v:
            t += 1
        le[v] = t                        # number of sample codes <= v
    E = []
    upper = []
    for x in N:
        j = le[x & MS]                   # y- = S[j-1] (largest code <= code(x)), y+ = S[j]
        if 1 <= j < k:
            z = min(x ^ S[j - 1], x ^ S[j])
        elif j >= 1:
            z = x ^ S[j - 1]
        else:
            z = x ^ S[j]
        assert z != 0, "a query word lies in S"
        d = msb(z)                       # the ONE msb: d = min(delta(x, y-), delta(x, y+))
        h = (x >> (d + 1)) << (d + 1)
        if (x >> d) & 1:
            e = h + (1 << d) - 1
            upper.append(True)
        else:
            e = h + (1 << d)
            upper.append(False)
        E.append(e & MS)
    # ---- second MASKSORT
    ms2 = MaskSort(MS, w, params, rng, a, share_tables)
    out2 = ms2.sort(E + sm)
    le2 = {}
    lt2 = {}
    t_le = t_lt = 0
    prev = None
    for v in out2:
        if v == prev:
            continue
        prev = v
        while t_le < k and sm[t_le] <= v:
            t_le += 1
        while t_lt < k and sm[t_lt] < v:
            t_lt += 1
        le2[v] = t_le
        lt2[v] = t_lt
    ranks = [le2[e] if up else lt2[e] for e, up in zip(E, upper)]
    if stats is not None:
        stats.setdefault("masksorts", []).append(ms1.st)
        stats["masksorts"].append(ms2.st)
        stats["rho_max"] = max(stats.get("rho_max", 0), MS.bit_count())
    return ranks


def insertion_sort(b):
    b = list(b)
    for i in range(1, len(b)):
        x, j = b[i], i - 1
        while j >= 0 and b[j] > x:
            b[j + 1] = b[j]
            j -= 1
        b[j + 1] = x
    return b


def doubling_sort(A, w, params=None, rng=None, stats=None, rank_check=None, share_tables=False):
    """The draft paper's doubling algorithm with the rank step of Theorem C.
    rank_check: optional callback (S, N, ranks) called in every round (used by the tests to compare
    with brute force)."""
    rng = rng or random.Random(0)
    st = stats if stats is not None else {}
    counts = {}
    for x in A:                                    # 1. deduplicate, keep multiplicities
        counts[x] = counts.get(x, 0) + 1
    D = list(counts)
    n = len(D)
    st["n"] = n
    st["rounds"] = 0
    st["sumsq"] = 0
    if n < 16:
        out = mergesort(D)
    else:
        lg = math.log2(n)
        st["bb2_condition_w"] = (w >= lg ** 3)     # SPEC: use BB2 here; not implemented, we go on
        rng.shuffle(D)                             # 2. uniformly random order
        n0 = math.ceil(n / lg)
        S = mergesort(D[:n0])                      # 3. seed
        ni = n0
        while ni < n:                              # 4. rounds, n_(i+1) = min(2 n_i, n)
            nxt = min(2 * ni, n)
            N = D[ni:nxt]
            ranks = rank_step(S, N, w, params, rng, st, share_tables=share_tables)
            if rank_check is not None:
                rank_check(S, N, ranks)
            k = len(S)
            # (d) buckets by rank (counting sort), insertion sort, interleave with S
            cnt = [0] * (k + 2)
            for r in ranks:
                cnt[r + 1] += 1
            for i in range(1, k + 2):
                cnt[i] += cnt[i - 1]
            slots = [None] * len(N)
            fill = cnt[:]
            for x, r in zip(N, ranks):
                slots[fill[r]] = x
                fill[r] += 1
            merged = []
            for gidx in range(k + 1):
                if gidx > 0:
                    merged.append(S[gidx - 1])
                b = slots[cnt[gidx]:cnt[gidx + 1]]
                st["sumsq"] += len(b) ** 2
                merged.extend(insertion_sort(b) if len(b) > 1 else b)
            S, ni = merged, nxt
            st["rounds"] += 1
        out = S
    res = []
    for v in out:                                  # 5. restore multiplicities
        res.extend([v] * counts[v])
    return res
