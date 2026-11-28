"""check_bprime.py -- machine check of Section 8 (Theorem B'), scaled down.

The threshold m is given directly (m >= 2), the sample size s is given, and the black box BB3
is replaced by Python's sorted() on every bucket.  Asserted:
  Lemma 8.1  (R_m facts): R_m computed from the definition (all z, all p) equals R_m computed
             from the Patricia nodes; R_1 = R; R_(m+1) subset R_m; R_m(I) subset R_m(D);
             r_m <= max(0, n/m - 1); D = D0 + E with |E| < m implies R_m(D) subset R(D0).
  Lemma 8.2  (sample trie): unique maxima; Y_j = words agreeing with y_j above delta_j, sides
             have bit 0 / bit 1; Y_j nested or disjoint, disjoint intervals not adjacent,
             proper subsets inside one side; prefix sets = Y_k; the Y_j are the Patricia nodes.
  Lemma B1:  heavy-leaf sets disjoint, S' increasing; for consecutive splitters the node k of
             delta(s'_i, s'_(i+1)) has >= m sample words on both sides; R(S') subset R_m(D).
  Lemma B2:  every bucket equals D cap H for the dyadic interval H of the lemma, lies strictly
             between its splitters, has <= m-1 sample words and <= (m-1) + m*Gamma words.
  Lemma B3:  the key order of step B4 is the order of the words; the output equals sorted(D).
  Ranks of step B3 by Procedure K (shape A) are compared with bisect.
  Proposition T: for arbitrary non-empty splitter sets, R_(q*+1)(D) subset R(S'), where q* is
             the largest bucket of the step-B4 rule.
Deterministic (fixed seeds).
"""
import bisect
import math
import random
import sys
import time

sys.dont_write_bytecode = True
from propk_ref import Stats, prop_k, msb, delta, R_set, branching_desc


# ---------------------------------------------------------------- heavy positions
def patricia_nodes(a):
    """a sorted distinct. Nodes (p, lo, mid, hi): a[lo:hi] agree above p, a[lo:mid] bit p = 0."""
    out = []
    stack = [(0, len(a))]
    while stack:
        lo, hi = stack.pop()
        if hi - lo < 2:
            continue
        p = delta(a[lo], a[hi - 1])
        l, r = lo, hi - 1
        while l < r:
            md = (l + r) // 2
            if (a[md] >> p) & 1:
                r = md
            else:
                l = md + 1
        out.append((p, lo, l, hi))
        stack.append((lo, l))
        stack.append((l, hi))
    return out


def R_m_nodes(a, m, nodes=None):
    nodes = patricia_nodes(a) if nodes is None else nodes
    return {p for (p, lo, mid, hi) in nodes if mid - lo >= m and hi - mid >= m}


def R_m_def(D, m, w):
    """Directly from the definition: some z in D, position p, >= m words of C_p(z) on each side."""
    res = set()
    for z in D:
        for p in range(w):
            c0 = c1 = 0
            for y in D:
                if (y >> (p + 1)) == (z >> (p + 1)):
                    if (y >> p) & 1:
                        c1 += 1
                    else:
                        c0 += 1
            if c0 >= m and c1 >= m:
                res.add(p)
    return res


# ---------------------------------------------------------------- sample trie
def cart_intervals(dl):
    """dl[1..s-1] (index 0 unused). a_j, b_j via nearest strictly larger values."""
    s1 = len(dl) - 1
    a = [0] * (s1 + 1)
    b = [0] * (s1 + 1)
    st = []
    for j in range(1, s1 + 1):
        while st and dl[st[-1]] <= dl[j]:
            st.pop()
        a[j] = st[-1] + 1 if st else 1
        st.append(j)
    st = []
    for j in range(s1, 0, -1):
        while st and dl[st[-1]] <= dl[j]:
            st.pop()
        b[j] = st[-1] - 1 if st else s1
        st.append(j)
    return a, b


def check_cart(y, rng, stats):
    """Lemma 8.2 on the sorted sample y[1..s] (index 0 unused)."""
    s = len(y) - 1
    dl = [None] + [delta(y[j], y[j + 1]) for j in range(1, s)]
    a, b = cart_intervals(dl)
    # (a) unique maxima, formula
    for _ in range(min(200, s * s)):
        i = rng.randint(1, s - 1)
        i2 = rng.randint(i + 1, s)
        seg = dl[i:i2]
        mx = max(seg)
        assert seg.count(mx) == 1
        assert delta(y[i], y[i2]) == mx
    Ys = {}
    for j in range(1, s):
        Y = set(y[a[j]:b[j] + 2])
        agree = {t for t in y[1:] if (t >> (dl[j] + 1)) == (y[j] >> (dl[j] + 1))}
        assert Y == agree, "Y_j"
        assert all(((t >> dl[j]) & 1) == 0 for t in y[a[j]:j + 1])
        assert all(((t >> dl[j]) & 1) == 1 for t in y[j + 1:b[j] + 2])
        assert max(dl[a[j]:b[j] + 1]) == dl[j] and dl[a[j]:b[j] + 1].count(dl[j]) == 1
        Ys[j] = (Y, a[j], b[j])
    js = list(range(1, s))
    for _ in range(min(400, len(js) ** 2)):
        j, j2 = rng.choice(js), rng.choice(js)
        if j == j2:
            continue
        Y1, a1, b1 = Ys[j]
        Y2, a2, b2 = Ys[j2]
        assert Y1 != Y2
        if Y1 & Y2:
            assert Y1 <= Y2 or Y2 <= Y1, "nested"
            if Y2 < Y1:
                left = set(y[a1:j + 1])
                right = set(y[j + 1:b1 + 2])
                assert Y2 <= left or Y2 <= right, "inside one side"
        else:
            assert b1 + 1 < a2 or b2 + 1 < a1, "not adjacent"
    # (d) prefix sets
    for _ in range(100):
        u = rng.choice(y[1:]) ^ rng.getrandbits(4)
        e = rng.randint(0, max(1, y[s].bit_length()))
        T = {t for t in y[1:] if (t >> e) == (u >> e)}
        if len(T) >= 2:
            assert any(T == Ys[j][0] for j in js), "prefix set is a node"
    # (f) Patricia nodes
    pn = patricia_nodes(y[1:])
    assert {frozenset(y[1:][lo:hi]) for (p, lo, mid, hi) in pn} == {frozenset(Ys[j][0]) for j in js}, "Patricia"
    assert {(p, frozenset(y[1:][lo:hi])) for (p, lo, mid, hi) in pn} == {(dl[j], frozenset(Ys[j][0])) for j in js}
    stats['cart'] += 1
    return dl, a, b


# ---------------------------------------------------------------- B' with given m
def bucket_triple(x, j, Sp, w):
    kp = len(Sp)
    if 0 < j < kp:
        y, y2 = Sp[j - 1], Sp[j]
        p = delta(y, y2)
        be = (x >> p) & 1
        d = delta(x, y) if be == 0 else delta(x, y2)
    elif j == 0:
        be, d = 1, delta(x, Sp[0])
    else:
        be, d = 0, delta(x, Sp[-1])
    kappa = d if be == 0 else w - 1 - d
    return j, be, kappa, d


def bprime(D, m, s, w, rng, stats, check=True):
    n = len(D)
    Dsorted = sorted(D)
    Ssample = sorted(rng.sample(D, s))
    y = [None] + Ssample
    if check:
        dl, a, b = check_cart(y, rng, stats)
    else:
        dl = [None] + [delta(y[j], y[j + 1]) for j in range(1, s)]
        a, b = cart_intervals(dl)
    heavy_leaves = [j for j in range(1, s) if b[j] - a[j] + 2 >= m and j - a[j] + 1 < m and b[j] - j + 1 < m]
    Sp = [y[a[j]] for j in heavy_leaves]
    assert all(u < v for u, v in zip(Sp, Sp[1:])), "S' increasing"
    if s >= m:
        assert Sp, "S' non-empty"
    if not Sp:
        stats['empty_Sp'] += 1
        return sorted(D)
    # B1
    for j1, j2 in zip(heavy_leaves, heavy_leaves[1:]):
        assert b[j1] + 1 < a[j2]
        lo, hi = a[j1], a[j2]
        seg = dl[lo:hi]
        k = lo + seg.index(max(seg))
        assert delta(y[a[j1]], y[a[j2]]) == dl[k]
        ak, bk = a[k], b[k]
        assert k - ak + 1 >= m and bk - k + 1 >= m, "both sides heavy"
    RSp = R_set(Sp)
    RmD = R_m_nodes(Dsorted, m)
    assert RSp <= RmD, "R(S') subset R_m(D)"
    stats['rSp_over_rm'] = max(stats['rSp_over_rm'], len(RSp) / max(1, len(RmD)))
    # B3: ranks by Procedure K
    Spset = set(Sp)
    Q = [x for x in D if x not in Spset]
    lam = msb(n - 1) + 1
    st = Stats()
    ranks = prop_k(Sp, Q, lam, w, 'A', check=False, stats=st)
    assert ranks == [bisect.bisect_left(Sp, x) for x in Q]
    stats['ranks'] += len(Q)
    # B4/B5
    buckets = {}
    info = {}
    for x, j in zip(Q, ranks):
        j_, be, kappa, d = bucket_triple(x, j, Sp, w)
        buckets.setdefault((j, be, kappa), []).append(x)
        info[(j, be, kappa)] = (be, d)
    sset = set(Ssample)
    # Gamma
    G = run = 0
    for x in Dsorted:
        if x in sset:
            run = 0
        else:
            run += 1
            G = max(G, run)
    Dset = set(D)
    kp = len(Sp)
    for key, B in buckets.items():
        j, be, kappa = key
        be_, d = info[key]
        ref = Sp[j - 1] if be == 0 else Sp[j]
        c = 1 if be == 0 else 0
        # H = words agreeing with ref above d, bit c at d
        lo = ((ref >> (d + 1)) << (d + 1)) | (c << d)
        hi = lo + (1 << d)
        Hwords = {x for x in Dsorted[bisect.bisect_left(Dsorted, lo):bisect.bisect_left(Dsorted, hi)]}
        assert set(B) == Hwords, "bucket = D cap H"
        lowS = Sp[j - 1] if j > 0 else -1
        highS = Sp[j] if j < kp else float('inf')
        assert all(lowS < x < highS for x in B)
        ns = sum(1 for x in B if x in sset)
        assert ns <= m - 1, "sample words in bucket"
        assert len(B) <= (m - 1) + m * G
        stats['max_sample_in_bucket'] = max(stats['max_sample_in_bucket'], ns)
        stats['buckets'] += 1
    # B6 output (BB3 replaced by sorted per bucket); B3 lemma: key order
    out = []
    keys_sorted = sorted(buckets)
    for j in range(kp + 1):
        for key in [kk for kk in keys_sorted if kk[0] == j]:
            out.extend(sorted(buckets[key]))
        if j < kp:
            out.append(Sp[j])
    assert out == Dsorted, "output"
    stats['sorts'] += 1
    return out


def tightness(D, Spp, w, stats):
    Dsorted = sorted(D)
    Sp = sorted(Spp)
    Spset = set(Sp)
    cnt = {}
    for x in Dsorted:
        if x in Spset:
            continue
        j = bisect.bisect_left(Sp, x)
        key = bucket_triple(x, j, Sp, w)[:3]
        cnt[key] = cnt.get(key, 0) + 1
    qstar = max(cnt.values()) if cnt else 0
    assert R_m_nodes(Dsorted, qstar + 1) <= R_set(Sp), "Proposition T"
    stats['tight'] += 1


def make_set(rng, kind, n, w):
    s = set()
    if kind == 'random':
        while len(s) < n:
            s.add(rng.getrandbits(w))
    elif kind == 'core+outliers':
        M = max(1, n // 20)
        while len(s) < n - M:
            s.add(rng.getrandbits(14))
        p = 15
        while len(s) < n and p < w:
            s.add((1 << p) | rng.getrandbits(3))
            p += 1
        while len(s) < n:
            s.add(rng.getrandbits(w))
    elif kind == 'blocks':   # small blocks with private positions inside a spread trie
        while len(s) < n:
            hi = rng.getrandbits(6) << (w - 6)
            pos = rng.sample(range(w - 6), 3)
            v = hi
            for p in pos:
                if rng.random() < 0.5:
                    v |= 1 << p
            s.add(v)
    elif kind == 'clustered':
        cs = [rng.getrandbits(w) for _ in range(8)]
        while len(s) < n:
            s.add(rng.choice(cs) ^ rng.getrandbits(rng.randint(1, 12)))
    return list(s)


def main():
    t0 = time.time()
    rng = random.Random(31337)
    lines = []
    # ---- Lemma 8.1
    cnt81 = 0
    for trial in range(400):
        w = rng.choice([4, 5, 6, 8])
        n = rng.randint(1, min(1 << w, 24))
        D = sorted(rng.sample(range(1 << w), n))
        R = R_set(D)
        prev = None
        for m in range(1, 6):
            Rm = R_m_nodes(D, m)
            assert Rm == R_m_def(D, m, w), "definition vs nodes"
            if m == 1:
                assert Rm == R
            if prev is not None:
                assert Rm <= prev
            prev = Rm
            assert len(Rm) <= max(0, n / m - 1) + 1e-9
            I = [x for x in D if rng.random() < 0.6]
            assert R_m_nodes(sorted(I), m) <= Rm
            k = rng.randint(0, min(m - 1, n))
            E = set(rng.sample(D, k))
            D0 = [x for x in D if x not in E]
            assert Rm <= R_set(D0), "outliers"
            cnt81 += 1
    lines.append(f"Lemma 8.1: {cnt81} (set, m) cases with w <= 8: definition = Patricia form, R_1 = R, monotone, subsets, r_m <= max(0,n/m-1), outliers; all hold")
    # ---- B' runs
    stats = dict(cart=0, sorts=0, ranks=0, buckets=0, max_sample_in_bucket=0, rSp_over_rm=0.0, empty_Sp=0, tight=0)
    kinds = ['random', 'core+outliers', 'blocks', 'clustered']
    for trial in range(900):
        w = 64
        n = rng.choice([40, 80, 160, 300, 600, 1200, 2500])
        kind = kinds[trial % 4]
        D = make_set(rng, kind, n, w)
        n = len(D)
        m = rng.choice([2, 3, 4, 6, 8, 16])
        ell = msb(n)
        s = rng.choice([-(-n // ell), max(2, n // 4), max(2, n // 2), max(m, n // 16)])
        s = min(n, max(2, s))
        bprime(D, m, s, w, rng, stats, check=(n <= 600))
    lines.append(f"B' runs: {stats['sorts']} sorts (n from 40 to 2500, m in 2..16, several sample sizes), outputs equal sorted(D)")
    lines.append(f"  Lemma 8.2 checked on {stats['cart']} samples; Lemmas B1, B2, B3 asserted in every run; {stats['buckets']} buckets checked")
    lines.append(f"  largest number of sample words in a bucket observed: {stats['max_sample_in_bucket']} (bound m-1); runs with empty S' (only possible if s < m): {stats['empty_Sp']}")
    lines.append(f"  ranks of step B3 by Procedure K (shape A): {stats['ranks']}, all equal to bisect")
    lines.append(f"  largest r(S')/r_m(D) observed: {stats['rSp_over_rm']:.3f} (Lemma B1: <= 1)")
    # ---- outlier corollary
    oc = 0
    for trial in range(200):
        w = 64
        h = rng.randint(6, 10)
        core = list({rng.getrandbits(h + 2) for _ in range(1 << h)})
        m = rng.choice([4, 8, 16])
        M = rng.randint(1, m - 1)
        E = [(1 << (h + 4 + j)) | rng.getrandbits(2) for j in range(M)]
        D = list(set(core) | set(E))
        D0 = [x for x in D if x in set(core)]
        n = len(D)
        s = -(-n // msb(n))
        st2 = dict(stats)
        out = bprime(D, m, s, w, rng, st2, check=False)
        assert R_m_nodes(sorted(D), m) <= R_set(D0)
        oc += 1
    lines.append(f"Corollary 8.6 (outliers): {oc} runs with |E| < m outliers above a random core; R_m(D) subset R(D0) and sorts correct")
    # ---- Proposition T
    for trial in range(1500):
        w = rng.choice([8, 16, 32, 64])
        n = rng.randint(3, 120)
        kind = kinds[trial % 4]
        D = make_set(rng, kind, n, w) if w == 64 else list({rng.getrandbits(w) for _ in range(n)})
        if len(D) < 2:
            continue
        k = rng.randint(1, len(D))
        Spp = rng.sample(D, k)
        tightness(D, Spp, w, stats)
    lines.append(f"Proposition T: {stats['tight']} random splitter sets (any size): R_(q*+1)(D) subset R(S') holds in all")
    lines.append(f"time {time.time() - t0:.1f} s")
    print("\n".join(lines))


if __name__ == "__main__":
    main()
