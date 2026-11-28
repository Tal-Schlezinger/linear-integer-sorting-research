"""check_bprime_real.py -- Algorithm B' end to end with the REAL parameters of Theorem B'
(added in revision 1, finding A1bprime-7).

For eps = a/b the parameters are computed exactly as in the note: ell = floor(log n),
lam = ceil(log n), t = largest tau in [0, ell] with tau^b <= ell^(b-a) (binary search with exact
integer powers), q = 2^t, m = largest mu in [0, q] with 4 lam^2 mu <= q (binary search),
s = ceil(n/ell) (binary search), Gamma_0 = ceil(3 ell ln n).  The threshold test of step B0 uses
Lemma 8.5(c) as worded in revision 2: n >= n_eps iff n >= b^4 and msb(n) >= e_eps, with
e_eps = ell* + 1 >= 12; the test first compares n with 2^12, then msb(n) with e_eps, then n
with b and b^4 (revision 1: max(16, b^4) and e, the same numbers).
w = 64 < lam^3, so steps B1-B6 run.  BB3 is replaced by Python's sorted() on every bucket (and
large buckets would be sorted the same way, as the mergesort of step B5).
Asserted in every run: Lemma 8.4 (t >= 7, 8 lam^2 <= q <= n, m >= 2, s >= m, Gamma_0 <= 4 lam^2,
m Gamma_0 <= q); Lemma B1 (S' increasing; R(S') subset R_m(D)); ranks of step B3 by Procedure K
(shape A) equal to bisect; Lemma B2 (every bucket has at most m-1 sample words and at most
(m-1) + m Gamma words); Lemma B4's event Gamma < Gamma_0 and then every bucket <= q-1 words;
Lemma B3 (key order) through the output, which must equal sorted(D).
Runs: eps = 1/10 at n in {32768, 32769, 45000, 65535, 65536, 100000} and eps = 1/20 at
n = 160000, four input families each (random 64-bit words; a 24-bit core with nine one-hot
outliers; eight clusters; clusters with private positions, where step B3 splits).
Deterministic (fixed seed).
"""
import bisect
import math
import random
import sys
import time

sys.dont_write_bytecode = True
from propk_ref import Stats, prop_k, msb, delta, R_set
from check_bprime import cart_intervals, patricia_nodes, R_m_nodes, bucket_triple


def bsearch_max(pred, lo, hi):
    """largest x in [lo, hi] with pred(x), pred monotone (true then false), pred(lo) true."""
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if pred(mid):
            lo = mid
        else:
            hi = mid - 1
    return lo


def params(n, a, b):
    ell = msb(n)
    lam = msb(n - 1) + 1
    R = ell ** (b - a)
    t = bsearch_max(lambda tau: tau ** b <= R, 0, ell)
    q = 1 << t
    m = bsearch_max(lambda mu: 4 * lam * lam * mu <= q, 0, q)
    lo, hi = 1, n
    while lo < hi:                       # s = least u with u * ell >= n
        mid = (lo + hi) // 2
        if mid * ell >= n:
            hi = mid
        else:
            lo = mid + 1
    s = lo
    G0 = math.ceil(3 * ell * math.log(n))
    return ell, lam, t, q, m, s, G0


def neps_test(n, b, e_eps):
    """The test 'n >= n_eps' of Lemma 8.5(c) (revision 2), in its order of comparisons."""
    if n < (1 << 12):
        return False
    if msb(n) < e_eps:
        return False
    if b > n:
        return False
    return (b * b) ** 2 <= n


def threshold(a, b):
    """(b^4, e_eps) with n_eps = max(b^4, 2^e_eps); revision 2: e_eps = ell* + 1 >= 12 always exists."""
    c = b - a
    last_bad = None
    ell = 4
    # m >= 2 for all n in the block of ell iff floor(2^t / (4 (ell+1)^2)) >= 2; scan until it is
    # good for 400 consecutive ell beyond the last bad one and 2^(ell^(1-eps)) dominates
    good_run = 0
    while good_run < 400:
        t = bsearch_max(lambda tau: tau ** b <= ell ** c, 0, ell)
        if (1 << t) // (4 * (ell + 1) ** 2) < 2:
            last_bad = ell
            good_run = 0
        else:
            good_run += 1
        ell += 1
    e = None if last_bad is None else last_bad + 1
    assert e is not None and e >= 12, "Lemma 8.5(b): ell* >= 11"
    assert b ** 4 >= 16
    return b ** 4, e


def make_set(rng, kind, n, w=64):
    s = set()
    if kind == 'random':
        while len(s) < n:
            s.add(rng.getrandbits(w))
    elif kind == 'core+outliers':
        # a random core of 24-bit words and 9 one-hot outliers above it (fewer than m words
        # whenever m >= 10; otherwise they are just a few more structure positions)
        M = 9
        while len(s) < n - M:
            s.add(rng.getrandbits(24))
        for j in range(M):
            s.add((1 << (30 + 3 * j)) | rng.getrandbits(4))
    elif kind == 'clustered':
        cs = [rng.getrandbits(w) for _ in range(8)]
        while len(s) < n:
            s.add(rng.choice(cs) ^ rng.getrandbits(rng.randint(8, 22)))
    elif kind == 'manypos':
        # clusters of up to 64 words; each cluster has a random 20-bit top and its own 9 private
        # low positions (out of 44), so R(D) and R_m(D) contain many positions and step B3 splits
        while len(s) < n:
            top = rng.getrandbits(20) << 44
            pos = rng.sample(range(44), 9)
            for _ in range(64):
                v = top
                for p in pos:
                    if rng.random() < 0.5:
                        v |= 1 << p
                s.add(v)
                if len(s) >= n:
                    break
    out = list(s)
    rng.shuffle(out)
    return out


def bprime_real(D, a, b, rng, rec, w=64):
    n = len(D)
    n4, e = threshold(a, b)
    assert n >= 16 and n >= n4 and msb(n) >= e, "n >= n_eps required for this check"
    assert neps_test(n, b, e) and not neps_test(max(n4, 1 << e) - 1, b, e), "threshold test of Lemma 8.5(c)"
    ell, lam, t, q, m, s, G0 = params(n, a, b)
    assert w < lam ** 3
    # Lemma 8.4
    assert t >= 7 and 8 * lam * lam <= q <= n and m >= 2 and s >= m
    assert G0 <= 4 * lam * lam and m * G0 <= q
    assert t ** b <= ell ** (b - a) < (t + 1) ** b and m == q // (4 * lam * lam)
    Dsorted = sorted(D)
    sample = sorted(rng.sample(D, s))
    y = [None] + sample
    dl = [None] + [delta(y[j], y[j + 1]) for j in range(1, s)]
    A_, B_ = cart_intervals(dl)
    heavy_leaves = [j for j in range(1, s) if B_[j] - A_[j] + 2 >= m and j - A_[j] + 1 < m and B_[j] - j + 1 < m]
    Sp = [y[A_[j]] for j in heavy_leaves]
    assert Sp and all(u < v for u, v in zip(Sp, Sp[1:]))
    RSp = R_set(Sp)
    nodes = patricia_nodes(Dsorted)
    RmD = R_m_nodes(Dsorted, m, nodes)
    assert RSp <= RmD, "Lemma B1(c)"
    Spset = set(Sp)
    Q = [x for x in D if x not in Spset]
    st = Stats()
    ranks = prop_k(Sp, Q, lam, w, 'A', check=False, stats=st)
    assert ranks == [bisect.bisect_left(Sp, x) for x in Q], "ranks"
    buckets = {}
    for x, j in zip(Q, ranks):
        jj, be, kappa, d = bucket_triple(x, j, Sp, w)
        buckets.setdefault((jj, be, kappa), []).append(x)
    sset = set(sample)
    G = run = 0
    for x in Dsorted:
        if x in sset:
            run = 0
        else:
            run += 1
            G = max(G, run)
    big = 0
    for key, Bk in buckets.items():
        ns = sum(1 for x in Bk if x in sset)
        assert ns <= m - 1, "Lemma B2: sample words"
        assert len(Bk) <= (m - 1) + m * G, "Lemma B2: size"
        big = max(big, len(Bk))
    assert G < G0, "Lemma B4 event failed (probability <= n^-2)"
    assert big <= q - 1, "Lemma B4: bucket size"
    out = []
    keys_sorted = sorted(buckets)
    kp = len(Sp)
    pos = 0
    for j in range(kp + 1):
        while pos < len(keys_sorted) and keys_sorted[pos][0] == j:
            out.extend(sorted(buckets[keys_sorted[pos]]))
            pos += 1
        if j < kp:
            out.append(Sp[j])
    assert out == Dsorted, "output"
    rec.append((f"{a}/{b}", n, ell, lam, t, q, m, s, G0, kp, len(RSp), len(RmD), G, big, len(buckets),
                st.total_size / n, st.splits))


def main():
    t0 = time.time()
    rng = random.Random(590007)
    rec = []
    lines = []
    for (a, b) in ((1, 10), (1, 20)):
        n4, e = threshold(a, b)
        neps = max(n4, 1 << e)
        # the test of Lemma 8.5(c) against the definition, for all n up to 2 n_eps
        for n in range(1, 2 * neps + 2):
            assert neps_test(n, b, e) == (n >= neps), (a, b, n)
        lines.append(f"eps={a}/{b}: b^4 = {n4}, e_eps = {e}, n_eps = max(b^4, 2^e_eps) = {neps}; "
                     f"test of Lemma 8.5(c) = definition for all n <= {2 * neps + 1}")
    plan = [((1, 10), n) for n in (32768, 32769, 45000, 65535, 65536, 100000)] + [((1, 20), 160000)]
    for (a, b), n in plan:
        for kind in ('random', 'core+outliers', 'clustered', 'manypos'):
            D = make_set(rng, kind, n)
            bprime_real(D, a, b, rng, rec)
            r = rec[-1]
            lines.append(f"  eps={r[0]} n={r[1]} {kind:14s} ell={r[2]} lam={r[3]} t={r[4]} q={r[5]} m={r[6]} s={r[7]} "
                         f"Gamma0={r[8]} k'={r[9]} r(S')={r[10]} r_m(D)={r[11]} Gamma={r[12]} max bucket={r[13]} "
                         f"buckets={r[14]} Sigma/n={r[15]:.2f} splits={r[16]}")
    lines.append(f"runs: {len(rec)}, all outputs equal sorted(D), all assertions held")
    lines.append(f"max Gamma/Gamma0 = {max(r[12] / r[8] for r in rec):.3f}; max bucket/(q-1) = {max(r[13] / (r[5] - 1) for r in rec):.4f}; "
                 f"max r(S')/r_m(D) = {max(r[10] / max(1, r[11]) for r in rec):.3f}")
    lines.append(f"time {time.time() - t0:.1f} s")
    print("\n".join(lines))


if __name__ == "__main__":
    main()
