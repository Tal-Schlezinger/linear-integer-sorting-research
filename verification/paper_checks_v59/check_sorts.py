"""check_sorts.py -- end-to-end check of Theorems A and D (Algorithm DA, Section 6).

Algorithm DA: dictionary of distinct words; n < 16 -> mergesort; random order; seed size
n_0 = ceil(n / floor(log n)) found by binary search (asserted equal to the integer ceiling);
doubling rounds whose ranks are computed by Procedure K (propk_ref.prop_k) with lam =
ceil(log n), shape A (Theorem A) or shape D (Theorem D); buckets by rank, insertion sort,
interleave; output with multiplicities.

Asserted: the output equals sorted(A); every rank of every round equals bisect; Lemma K2 in
every round of shape A; Lemma K3 in every round of shape D; pi_x <= rho_x(D) for every word of
every round (Lemma 7.1(c)); sum_i n_(i+1) < 3n and L < 1 + log log n (Lemma 3.2).
Reported (not asserted; these are not timing claims): the sum over the rounds of Sigma divided
by n(1 + log2(1 + r/log2 n)) (shape A) and by sum_x (1 + log2(1 + rho_x/log2 n)) (shape D), and
the bucket mass sum_j m_j^2 / n over all rounds.
Families: the draft's (repeated digits, rank with odd-parity fill, distinct positions), two
populations, one-hot outliers above random keys, uniform random, deep tails, outliers above a
random core, small arrays with duplicates, and (revision 2) words 2^i - 1 plus random words of
random bit length.  Deterministic (fixed seeds).
The proofs give at most 6 for the first reported ratio (Lemma K2: Sigma_i <= 2 n_(i+1)(1 +
log(1 + r/log n)), and sum_i n_(i+1) < 3n) and at most 12 for the expectation of the second
(Lemma K3 and the uniform subsets of the proof of Theorem D).
"""
import bisect
import math
import random
import sys
import time

sys.dont_write_bytecode = True
from propk_ref import Stats, prop_k, k2_bound, k3_bound, msb, delta, R_set


def rho_values(Dsorted):
    """rho_x(D) for all x (Lemma 7.1): |R(D) cap [delta_x, w)|."""
    R = sorted(R_set(Dsorted))
    out = {}
    for i, x in enumerate(Dsorted):
        c = []
        if i:
            c.append(delta(x, Dsorted[i - 1]))
        if i + 1 < len(Dsorted):
            c.append(delta(x, Dsorted[i + 1]))
        dx = min(c)
        out[x] = len(R) - bisect.bisect_left(R, dx)
    return out, len(R)


def ceil_div_by_search(n, ell):
    lo, hi = 1, n
    while lo < hi:
        mid = (lo + hi) // 2
        if mid * ell >= n:
            hi = mid
        else:
            lo = mid + 1
    return lo


def algorithm_DA(A, w, shape, rng, rec):
    occ = {}
    for i, x in enumerate(A):
        occ.setdefault(x, []).append(i)
    D = list(occ)
    n = len(D)
    if n < 16:
        Ds = sorted(D)
        return [x for x in Ds for _ in occ[x]]
    lam = msb(n - 1) + 1
    ell = msb(n)
    assert (1 << (lam - 1)) < n <= (1 << lam) and (1 << ell) <= n < (1 << (ell + 1))
    rng.shuffle(D)
    n0 = ceil_div_by_search(n, ell)
    assert n0 == -(-n // ell)
    S = sorted(D[:n0])
    Dsorted = sorted(D)
    rho, r = rho_values(Dsorted)
    ni = n0
    sum_next = 0
    rounds = 0
    sigma_total = 0
    sumsq = 0
    while ni < n:
        nn = min(2 * ni, n)
        Q = D[ni:nn]
        st = Stats()
        ranks = prop_k(S, Q, lam, w, shape, check=False, stats=st)
        assert ranks == [bisect.bisect_left(S, x) for x in Q], "rank"
        Xs = sorted(S + Q)
        if len(S) >= 2:
            sigma_total += st.total_size
            if shape == 'A':
                b1, b2 = k2_bound(len(Xs), len(st.P), lam)
                assert st.total_size <= b1 + 1e-9
            else:
                fine, coarse, pis = k3_bound(Xs, st.P, lam)
                assert st.total_size <= fine + 1e-9
                for x in Xs:
                    assert pis[x] <= rho[x], "pi_x <= rho_x"
        buckets = [[] for _ in range(len(S) + 1)]
        for x, g in zip(Q, ranks):
            buckets[g].append(x)
        merged = []
        for g in range(len(S) + 1):
            if g:
                merged.append(S[g - 1])
            bk = buckets[g]
            sumsq += len(bk) ** 2
            for i in range(1, len(bk)):
                x, j = bk[i], i - 1
                while j >= 0 and bk[j] > x:
                    bk[j + 1] = bk[j]
                    j -= 1
                bk[j + 1] = x
            merged.extend(bk)
        S = merged
        sum_next += nn
        rounds += 1
        ni = nn
    assert sum_next < 3 * n
    assert rounds < 1 + math.log2(math.log2(n))
    rec['n'] = n
    rec['r'] = r
    rec['sigma'] = sigma_total
    rec['boundA'] = n * (1 + math.log2(1 + r / math.log2(n)))
    rec['boundD'] = sum(1 + math.log2(1 + rho[x] / math.log2(n)) for x in D)
    rec['sumsq'] = sumsq / n
    return [x for x in S for _ in occ[x]]


def fam_digits(h):
    L = 3 * h
    return [sum(((i >> j) & 1) * ((1 << L) - 1) << (L * j) for j in range(h)) for i in range(1 << h)], h * L


def fam_parity(h):
    L = 3 * h
    return [(i << L) + ((i & 1) * ((1 << L) - 1)) for i in range(1 << h)], L + h


def fam_fulltrie(h):
    n = 1 << h
    w = n - 1
    keys = []
    for i in range(n):
        v = 0
        x = 0
        for d in range(h):
            bit = (i >> (h - 1 - d)) & 1
            if bit:
                x |= 1 << (w - 1 - v)
            v = 2 * v + 1 + bit
        keys.append(x)
    return keys, w


def fam_twopop(h):
    n = 1 << h
    e = n // h
    H = sum(1 << j for j in range(h + 1, 4 * h + 1))
    return list(range(n - e)) + [H + i for i in range(e)], 4 * h + 2


def fam_onehot(h, rng):
    n = 1 << h
    keys = {1 << (150 + j) for j in range(h)}
    while len(keys) < n:
        keys.add(rng.getrandbits(120))
    return list(keys), 150 + h + 1


def fam_random(h, w, rng):
    keys = set()
    while len(keys) < (1 << h):
        keys.add(rng.getrandbits(w))
    return list(keys), w


def fam_deeptail(h, rng):
    n = 1 << h
    keys = set()
    while len(keys) < n - 4 * h:
        keys.add(rng.getrandbits(h + 2))
    p = h + 2
    while len(keys) < n:
        keys.add((1 << p) | rng.getrandbits(h))
        p += 1
    return list(keys), p + 1


def fam_mixedlen(n, w, rng):
    """Revision 2 (finding A2adversary-1): the words 2^i - 1 (1 <= i < w), a path through all
    positions, plus random words with a random bit length in [1, w]; the trie has branching
    positions at almost every level and many words with long distinguishing prefixes."""
    keys = {(1 << i) - 1 for i in range(1, w)}
    while len(keys) < n:
        keys.add(rng.getrandbits(rng.randint(1, w)))
    return list(keys), w


def fam_outliers(h, M, rng):
    n = 1 << h
    keys = set()
    while len(keys) < n - M:
        keys.add(rng.getrandbits(h + 3))
    for j in range(M):
        keys.add((1 << (h + 4 + j)) | 3)
    return list(keys), h + 4 + M + 1


def main():
    rng = random.Random(4242)
    lines = []
    t0 = time.time()
    worst = {'A': 0.0, 'D': 0.0}
    sumsq_max = 0.0
    total_sorts = 0
    fams = []
    for h in (5, 7, 9, 11):
        fams.append((f"repeated digits h={h}", *fam_digits(h)))
        fams.append((f"odd-parity fill h={h}", *fam_parity(h)))
        fams.append((f"two populations h={h}", *fam_twopop(h)))
        fams.append((f"one-hot outliers above 2^150, h={h}", *fam_onehot(h, rng)))
        fams.append((f"uniform random w=64, h={h}", *fam_random(h, 64, rng)))
        fams.append((f"uniform random w=256, h={h}", *fam_random(h, 256, rng)))
        fams.append((f"deep tail h={h}", *fam_deeptail(h, rng)))
        fams.append((f"outliers above core h={h}, M={2 * h}", *fam_outliers(h, 2 * h, rng)))
    for h in (5, 7, 9):
        fams.append((f"distinct positions (full trie) h={h}", *fam_fulltrie(h)))
    h = 13
    fams.append((f"repeated digits h={h}", *fam_digits(h)))
    fams.append((f"uniform random w=256, h={h}", *fam_random(h, 256, rng)))
    fams.append((f"deep tail h={h}", *fam_deeptail(h, rng)))
    fams.append((f"outliers above core h={h}, M={2 * h}", *fam_outliers(h, 2 * h, rng)))
    lines.append(f"{'family':48s} {'n':>5s} {'r':>5s} {'A: Sigma/bound':>15s} {'D: Sigma/bound':>15s} {'sum m^2/n':>10s}")
    for name, keys, w in fams:
        A = list(keys)
        rng.shuffle(A)
        res = {}
        for shape in 'AD':
            rec = {}
            out = algorithm_DA(A, w, shape, random.Random(len(A) + (shape == 'D')), rec)
            assert out == sorted(A), name
            total_sorts += 1
            res[shape] = rec
            sumsq_max = max(sumsq_max, rec['sumsq'])
        ra = res['A']['sigma'] / res['A']['boundA']
        rd = res['D']['sigma'] / res['D']['boundD']
        worst['A'] = max(worst['A'], ra)
        worst['D'] = max(worst['D'], rd)
        lines.append(f"{name:48s} {res['A']['n']:5d} {res['A']['r']:5d} {ra:15.2f} {rd:15.2f} {res['A']['sumsq']:10.2f}")
    # random arrays with duplicates, small and medium
    for trial in range(600):
        n = rng.choice([1, 2, 3, 10, 15, 16, 17, 31, 33, 64, 100, 257, 500, 1000])
        w = rng.choice([4, 8, 16, 32, 64, 100])
        if w < 12 and n > (1 << w):
            n = 1 << w
        pool = [rng.getrandbits(w) for _ in range(max(1, n))]
        A = [rng.choice(pool) for _ in range(n + rng.randint(0, n))]
        for shape in 'AD':
            rec = {}
            out = algorithm_DA(A, max(w, max(A).bit_length(), 1), shape, random.Random(trial), rec)
            assert out == sorted(A)
            total_sorts += 1
            if 'sumsq' in rec:
                sumsq_max = max(sumsq_max, rec['sumsq'])
    old_worst = dict(worst)
    # revision 2: random bit lengths, with their own generator (the runs above are unchanged)
    rng2 = random.Random(59002)
    for n_ in (300, 800, 2000, 4000):
        for w_ in (64, 128):
            for rep in range(3):
                name = f"random bit lengths n={n_}, w={w_}, #{rep}"
                keys, w = fam_mixedlen(n_, w_, rng2)
                A = list(keys)
                rng2.shuffle(A)
                res = {}
                for shape in 'AD':
                    rec = {}
                    out = algorithm_DA(A, w, shape, random.Random(len(A) + 7 * rep + (shape == 'D')), rec)
                    assert out == sorted(A), name
                    total_sorts += 1
                    res[shape] = rec
                    sumsq_max = max(sumsq_max, rec['sumsq'])
                ra = res['A']['sigma'] / res['A']['boundA']
                rd = res['D']['sigma'] / res['D']['boundD']
                worst['A'] = max(worst['A'], ra)
                worst['D'] = max(worst['D'], rd)
                lines.append(f"{name:48s} {res['A']['n']:5d} {res['A']['r']:5d} {ra:15.2f} {rd:15.2f} {res['A']['sumsq']:10.2f}")
    lines.append(f"sorts: {total_sorts}, all outputs equal sorted(); all ranks exact; K2/K3 asserted in every round")
    lines.append(f"max over the families of revision 1: shape A {old_worst['A']:.2f}, shape D {old_worst['D']:.2f}")
    lines.append(f"max over families of sum_rounds Sigma / (n(1+log(1+r/log n))) (shape A): {worst['A']:.2f} (proved: < 6)")
    lines.append(f"max over families of sum_rounds Sigma / sum_x(1+log(1+rho_x/log n)) (shape D): {worst['D']:.2f} (proved: expectation < 12)")
    lines.append(f"max bucket mass sum_rounds sum_j m_j^2 / n: {sumsq_max:.2f} (Lemma D8 gives expectation < 6)")
    lines.append(f"time {time.time() - t0:.1f} s")
    print("\n".join(lines))


if __name__ == "__main__":
    main()
