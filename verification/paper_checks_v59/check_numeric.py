"""check_numeric.py -- exact-arithmetic checks of the numerical claims of the note.

 (1) Lemma 4.3: ceil((2 lam + 1) / floor(lam/2)) <= 7 for 2 <= lam <= 10^5; max per lam.
 (2) Step B4: ceil((lam + 2 + theta) / floor(lam/2)) <= 9 with theta = ceil(log2 lam^3) (the largest
     key3 width when w < lam^3), for 4 <= lam <= 10^5.
 (3) Lemma 3.2: binary search gives n_0 = ceil(n/floor(log n)); n/log n <= n_0 <= n/3+1;
     n_0 >= sqrt(n); n_i = 2^i n_0 for i < L; L < 1 + log log n; sum_i n_(i+1) < 3n.
     All n in [16, 200000] and 20000 random n up to 2^60.  Largest ratio sum/n reported.
 (4) Lemma 6.1: T_extra = lam^2 2^ceil(lam/4) + 2^floor(lam/2) <= 32 n/log n for all n >= 16
     (worst n for each lam is the smallest n with that lam), lam = 5..2000; the maximum of
     y^3 2^(-3y/4) is < 9.6.
 (5) Lemma 3.1 (from n to N) on a grid of (n, N, r).
 (6) Lemma K2 closed form: ceil(log L) + 1 <= 2 + 2 log(1 + rho/lam), L = ceil(rho/lam) if
     rho <= lam^2 else rho; all 2 <= lam <= 64, 1 <= rho <= 5000.
 (7) Lemma 5.4(c): depths D_i of the cut-off trees and of the last spine tree satisfy
     D_i + 1 <= max(1, 2i - 2), computed from the definitions, for 2 <= lam <= 64, rho <= 20000.
 (8) Lemma 8.4 / Theorem B': for several rational eps = a/b and all ell in [4, 4000]:
     the binary search for t matches floor(ell^(1-eps)) (checked with exact integer powers and,
     independently, with 60-digit decimal arithmetic); m by binary search equals floor(q/4lam^2);
     L = ceil(3 ell ln n) <= 4 lam^2 and m L <= q (n at both ends of [2^ell, 2^(ell+1)));
     s = ceil(n/ell) >= m.  Also the exact thresholds n_eps (least n* >= b^4 with
     m >= 2 for all n >= n*; b^4 >= 16), computed per value of t.
 (8c) Revision 2: Lemma 8.5(b) (M(ell) <= 1 for 4 <= ell <= 11 for every eps, hence ell* >= 11 and
     n_eps = max(b^4, 2^(ell*+1)) >= 2^12) and the threshold test of Lemma 8.5(c), simulated with
     the constants b and e_eps held one bit per cell with an end marker.
 (9) Example of Remark 3.3: sum_i n_(i+1) for n = 1024.
"""
import math
import random
import sys
import time
from decimal import Decimal, getcontext

sys.dont_write_bytecode = True
getcontext().prec = 60


def msb(z):
    return z.bit_length() - 1


def main():
    t0 = time.time()
    out = []
    # (1)
    mx = 0
    for lam in range(2, 100001):
        p = -(-(2 * lam + 1) // (lam // 2))
        mx = max(mx, p)
        assert p <= 7
    out.append(f"(1) Lemma 4.3 passes per sort: max over 2<=lam<=10^5 is {mx} (claim <= 7); "
               f"lam=2:{-(-5 // 1)}, lam=3:{-(-7 // 1)}, lam=4:{-(-9 // 2)}, lam=5:{-(-11 // 2)}")
    # (2)
    mx = 0
    for lam in range(4, 100001):
        theta = (lam ** 3 - 1).bit_length()          # bits of the largest key3 = w-1 <= lam^3 - 2
        bits = lam + 2 + theta
        p = -(-bits // (lam // 2))
        mx = max(mx, p)
        assert p <= 9
        assert theta <= 3 * math.log2(lam) + 1
    out.append(f"(2) step B4 radix passes: max over 4<=lam<=10^5 is {mx} (claim <= 9)")
    # (3)
    worst = 0
    cnt = 0
    rng = random.Random(3)
    # revision 1: the random n have a random bit length (uniform n below 2^60 have almost all
    # floor(log n) >= 57); the maximum is reported per range, and the supremum 3 is exhibited
    ns_small = list(range(16, 200001))
    ns_rand = [rng.randint(16, 1 << 60) for _ in range(20000)]
    ns_rlen = []
    for _ in range(20000):
        L_ = rng.randint(5, 60)
        ns_rlen.append(rng.randint(1 << (L_ - 1), (1 << L_) - 1))
    worst_by = {}

    def sched_sum(n):
        ell = msb(n)
        n0 = -(-n // ell)
        ni, s = n0, 0
        while ni < n:
            ni = min(2 * ni, n)
            s += ni
        return s

    for tag, lst in (("[16,200000]", ns_small), ("uniform in [16,2^60]", ns_rand), ("random bit length 5..60", ns_rlen)):
        worst_by[tag] = max(sched_sum(n) / n for n in lst)
    exact = {}
    for k in (17, 33, 65, 129, 257):
        n = 1 << k
        exact[k] = sched_sum(n) / n
        assert sched_sum(n) < 3 * n
    for j in range(2, 9):
        k = (1 << j) + 1
        n = 1 << k
        assert sched_sum(n) * k >= (3 * k - 4) * n, (k,)       # exact: sum >= (3 - 4/k) n
    ns = ns_small + ns_rand + ns_rlen
    for n in ns:
        ell = msb(n)
        lo, hi = 1, n
        while lo < hi:
            mid = (lo + hi) // 2
            if mid * ell >= n:
                hi = mid
            else:
                lo = mid + 1
        n0 = lo
        assert n0 == -(-n // ell)
        assert n0 * math.log2(n) >= n * (1 - 1e-12)
        assert 3 * n0 <= n + 3
        assert n0 * n0 >= n
        ni, i, s = n0, 0, 0
        while ni < n:
            assert ni == (1 << i) * n0
            nn = min(2 * ni, n)
            s += nn
            ni = nn
            i += 1
        L = i
        assert L >= 1 and L < 1 + math.log2(math.log2(n))
        assert s < 3 * n
        worst = max(worst, s / n)
        cnt += 1
    out.append(f"(3) Lemma 3.2: {cnt} values of n (all 16..200000; 20000 uniform in [16,2^60]; 20000 with a random bit length 5..60): all claims hold")
    out.append("    largest sum/n per range: " + "; ".join(f"{k_}: {v_:.4f}" for k_, v_ in worst_by.items()))
    out.append("    exact sum/n at n = 2^k: " + "; ".join(f"k={k_}: {v_:.4f}" for k_, v_ in exact.items())
               + "; sum >= (3 - 4/k) n at n = 2^k, k = 2^j + 1, j = 2..8 (so the constant 3 is the supremum)")
    # (4)
    worst = 0
    for lam in range(5, 2001):
        n = (1 << (lam - 1)) + 1                     # smallest n with ceil(log n) = lam
        T = lam * lam * (1 << (-(-lam // 4))) + (1 << (lam // 2))
        ratio = T * math.log2(n) / n if lam < 1000 else float(Decimal(T) * Decimal(lam - 1) / Decimal(n))
        worst = max(worst, ratio)
        assert ratio <= 32
    n = 16
    T = 16 * 2 + 4
    worst = max(worst, T * 4 / 16)
    ymax = max(y ** 3 * 2 ** (-0.75 * y) for y in [k / 1000 for k in range(1, 40000)])
    assert ymax < 9.6
    out.append(f"(4) Lemma 6.1: max of T_extra log n / n over n >= 16 is {worst:.2f} (claim <= 32); max of y^3 2^(-3y/4) = {ymax:.3f} (< 9.6)")
    # (5)
    c = 0
    for n in [2, 3, 4, 8, 16, 100, 1000, 10 ** 5, 10 ** 9]:
        for N in [n, 2 * n, n * n, n ** 3, 2 ** 40, 2 ** 64]:
            if N < n:
                continue
            for r in [0, 1, 5, 10, 64, 1000, 10 ** 6]:
                lhs = n * math.log2(1 + r / math.log2(n))
                rhs = N * (1 + math.log2(1 + r / math.log2(N)))
                assert lhs <= rhs * (1 + 1e-12)
                c += 1
    out.append(f"(5) Lemma 3.1: {c} grid points, all hold")
    # (6)
    worst = 0
    for lam in range(2, 65):
        for rho in range(1, 5001):
            L = -(-rho // lam) if rho <= lam * lam else rho
            dep = (L - 1).bit_length()
            lhs = dep + 1
            rhs = 2 + 2 * math.log2(1 + rho / lam)
            assert lhs <= rhs + 1e-12
            worst = max(worst, lhs / rhs)
    out.append(f"(6) Lemma K2 closed form: all 2<=lam<=64, 1<=rho<=5000 hold; max ratio {worst:.3f}")
    # (7)
    def depth_bal(alpha, beta, lam):
        unit = lam if beta <= lam * lam else 1
        L = -(-(beta - alpha) // unit)
        return (L - 1).bit_length()
    cnt = 0
    for lam in range(2, 65):
        for rho in list(range(1, 2001)) + list(range(2001, 20001, 37)):
            c = [0] + [lam * (1 << (i - 1)) for i in range(1, 64)]
            I = next(i for i in range(1, 64) if c[i] >= rho)
            for i in range(1, I + 1):
                Di = depth_bal(c[i - 1], c[i], lam) if i < I else depth_bal(c[I - 1], rho, lam)
                assert Di + 1 <= max(1, 2 * i - 2), (lam, rho, i)
                cnt += 1
    out.append(f"(7) Lemma 5.4(c): {cnt} (lam, rho, i) cases, D_i + 1 <= max(1, 2i-2) holds")
    # (8)
    def t_exact(ell, a, b):
        lo, hi = 0, ell
        R = ell ** (b - a)
        while lo < hi:
            mid = (lo + hi + 1) // 2
            if mid ** b <= R:
                lo = mid
            else:
                hi = mid - 1
        return lo

    def m_search(q, lam):
        lo, hi = 0, q
        while lo < hi:
            mid = (lo + hi + 1) // 2
            if 4 * lam * lam * mid <= q:
                lo = mid
            else:
                hi = mid - 1
        return lo

    eps_list = [(1, 2), (1, 3), (2, 3), (1, 4), (3, 4), (1, 10), (3, 10), (9, 10)]
    for (a, b) in eps_list:
        for ell in range(4, 4001):
            t = t_exact(ell, a, b)
            tdec = int((Decimal(ell) ** (Decimal(b - a) / Decimal(b))).to_integral_value(rounding="ROUND_FLOOR"))
            # guard against decimal rounding at exact integer powers
            if tdec != t:
                assert (tdec + 1) ** b == ell ** (b - a) or tdec ** b == ell ** (b - a) + 0, (a, b, ell, t, tdec)
            assert t ** b <= ell ** (b - a) < (t + 1) ** b
            for n in (1 << ell, (1 << (ell + 1)) - 1):
                lam = msb(n - 1) + 1
                q = 1 << t
                m = m_search(q, lam)
                assert m == q // (4 * lam * lam)
                Lr = math.ceil(3 * ell * math.log(n)) if ell < 900 else math.ceil(3 * ell * (ell + 1) * math.log(2))
                assert Lr <= 4 * lam * lam
                assert m * Lr <= q
                s = -(-n // ell)
                if m >= 2:
                    assert s >= m
    out.append(f"(8a) t by binary search = floor(ell^(1-eps)) (exact powers; decimal cross-check), m = floor(q/4lam^2), L <= 4lam^2, mL <= q, s >= m: eps in {eps_list}, ell in [4,4000]")
    # thresholds n_eps: per value of t the range of ell with floor(ell^(1-eps)) = t is an interval;
    # on it m >= 2 iff lam^2 <= 2^(t-3), lam in {ell, ell+1}; the last bad n is 2^(ell_bad+1) - 1.
    def iroot_floor(Nv, k):
        """largest x >= 0 with x^k <= Nv"""
        lo, hi = 0, 1
        while hi ** k <= Nv:
            hi *= 2
        while lo < hi:
            md = (lo + hi + 1) // 2
            if md ** k <= Nv:
                lo = md
            else:
                hi = md - 1
        return lo

    # Revision 1 (Lemma 8.5): ell* = the largest ell >= 4 with floor(2^t(ell) / (4 (ell+1)^2)) < 2
    # (the value of m on the open block (2^ell, 2^(ell+1))); n_eps = max(16, b^4, 2^(ell*+1)), which
    # revision 2 writes max(b^4, 2^(ell*+1)) (b >= 2 and ell* >= 11, item (8c)).
    # Per value of t the ell with t(ell) = t form the interval [lo_t, hi_t]; the loop over t stops
    # at the first t >= T0 = 2b/(c ln 2) - 1 with (hi_t + 2)^2 <= 2^(t-3): from there on
    # 2^(t-3)/((t+1)^(b/c)+1)^2 is non-decreasing and >= 1, and hi_t + 1 >= (t+1)^(b/c), so every
    # later block is good.
    t_cache = {}

    def m_of_n(n, a, b):
        ell = msb(n)
        lam = msb(n - 1) + 1
        key = (ell, a, b)
        if key not in t_cache:
            t_cache[key] = t_exact(ell, a, b)
        t = t_cache[key]
        return (1 << t) // (4 * lam * lam)

    def ell_star(a, b):
        c_ = b - a
        T0 = 2 * b / (c_ * math.log(2)) - 1
        last_bad = None
        t = 0
        while True:
            hi_t = iroot_floor((t + 1) ** b - 1, c_)
            lo_t = iroot_floor(t ** b - 1, c_) + 1 if t > 0 else 0
            if hi_t >= max(lo_t, 4):
                # on this interval of ell the value M(ell) = floor(2^t/(4(ell+1)^2)) is
                # non-increasing, so the interval has a bad ell iff its last one, hi_t, is bad
                if (1 << t) < 8 * (hi_t + 1) ** 2:
                    last_bad = hi_t if last_bad is None else max(last_bad, hi_t)
            if t >= 3 and t >= T0 and (hi_t + 2) ** 2 <= (1 << (t - 3)):
                break
            t += 1
        return last_bad

    lines_eps = []
    eps_thr = [(1, 20), (1, 10), (1, 5), (1, 4), (3, 10), (1, 3), (1, 2), (2, 3), (3, 4), (9, 10),
               (1, 100), (1, 1000), (101, 1000)]
    for (a, b) in eps_thr:
        ls = ell_star(a, b)
        assert b ** 4 >= 16           # b >= 2, so max(16, b^4) = b^4 (revision 2)
        lb = b ** 4
        # 2^(ls+1) > lb  iff  ls + 1 >= lb.bit_length()
        power_case = ls is not None and ls + 1 >= lb.bit_length()
        n_eps = None
        if not power_case:
            n_eps = lb
        elif ls < 4000:
            n_eps = 1 << (ls + 1)
        if ls is not None and ls < 10 ** 7:
            # the block structure: m < 2 on the last bad block, m >= 2 from 2^(ell*+1) on
            assert m_of_n((1 << (ls + 1)) - 1, a, b) < 2 and m_of_n(1 << (ls + 1), a, b) >= 2
            for ell in range(ls + 1, ls + 300):
                tt = t_exact(ell, a, b)
                assert (1 << tt) // (4 * (ell + 1) ** 2) >= 2
        if power_case:
            desc = f"n_eps = 2^{ls + 1}"
        else:
            desc = f"n_eps = b^4 = {lb} (= 2^{math.log2(lb):.2f})"
        # brute force over all n (definition of n_eps) where feasible
        if ls is None or ls <= 21:
            hi_n = max(lb, 1 << ((ls or 4) + 1)) * 2 + 1000
            last_bad_n = None
            for n in range(16, min(hi_n, 1 << 23)):
                if m_of_n(n, a, b) < 2:
                    last_bad_n = n
            bf = lb if last_bad_n is None else max(lb, last_bad_n + 1)
            assert bf == n_eps, (a, b, bf, n_eps)
            desc += " (brute force over n agrees)"
        lines_eps.append(f"eps={a}/{b}: ell* = {ls}; {desc}")
        # revision 2: ell* exists and is >= 11, so n_eps = max(b^4, 2^(ell*+1)) >= 2^12
        assert ls is not None and ls >= 11, (a, b, ls)
        if n_eps is not None:
            assert n_eps == max(b ** 4, 1 << (ls + 1)) and n_eps >= 1 << 12
    out.append("(8b) thresholds (Lemma 8.5, n_eps = max(b^4, 2^(ell*+1)); revision 1 wrote max(16, b^4, 2^(ell*+1)), "
               "the same number): " + "; ".join(lines_eps))
    # (8c) revision 2 (findings A2referee-3, A2fixes-2, A2adversary-2): Lemma 8.5(b) and (c).
    # (i) the eps-free bound: for ell >= 2, t(ell) <= ell - 1, so M(ell) <= floor(2^(ell-1)/(4(ell+1)^2)),
    #     which is <= 1 for 4 <= ell <= 11; the ratio 2^(ell-1)/(4(ell+1)^2) increases for ell >= 4.
    for ell in range(4, 12):
        assert (1 << (ell - 1)) // (4 * (ell + 1) ** 2) <= 1, ell
    assert (1 << 11) // (4 * 13 ** 2) >= 2          # (ell = 12 would be allowed to be good)
    for ell in range(4, 100000):
        assert 2 * (ell + 1) ** 2 > (ell + 2) ** 2
    # (ii) M(ell) itself for many rational eps: t(ell) <= ell - 1 for 2 <= ell <= 11 and M(ell) <= 1
    #      for 4 <= ell <= 11; so M(11) < 2 and ell* >= 11 for each of them
    rng8 = random.Random(8080)
    eps_rand = set(eps_thr)
    while len(eps_rand) < 3000 + len(eps_thr):
        b_ = rng8.randint(2, 2000)
        a_ = rng8.randint(1, b_ - 1)
        g_ = math.gcd(a_, b_)
        eps_rand.add((a_ // g_, b_ // g_))
    for (a, b) in sorted(eps_rand):
        for ell in range(2, 12):
            tt = t_exact(ell, a, b)
            assert tt <= ell - 1, (a, b, ell, tt)
            if ell >= 4:
                assert (1 << tt) // (4 * (ell + 1) ** 2) <= 1, (a, b, ell)
    # (iii) the threshold test of Lemma 8.5(c), simulated with b and e_eps held one bit per cell
    #       (least significant bit first) followed by an end marker; compared with the definition
    #       n >= max(b^4, 2^e_eps); the number of cells read per comparison is at most msb(u) + 2.
    END = None

    def cells_of(c):
        return [(c >> i) & 1 for i in range(c.bit_length())] + [END]

    def cmp_const(u, cells):
        """sign of (c - u) for the constant c held in cells, u >= 1; returns (sign, cells read)"""
        val = 0
        for i in range(msb(u) + 2):
            if cells[i] is END:
                return (val > u) - (val < u), i + 1
            val |= cells[i] << i
        return 1, msb(u) + 2

    max_reads_ok = True
    n_tests = 0
    for (a, b) in eps_thr:
        ls = ell_star(a, b)
        e_eps = ls + 1
        bc, ec = cells_of(b), cells_of(e_eps)

        def test(n):
            if n < (1 << 12):
                return False
            sgn, rd = cmp_const(msb(n), ec)
            assert rd <= msb(msb(n)) + 2
            if sgn > 0:
                return False
            sgn, rd = cmp_const(n, bc)
            assert rd <= msb(n) + 2
            if sgn > 0:
                return False
            bv = sum(bit << i for i, bit in enumerate(bc[:-1]))
            return bv ** 4 <= n

        thr = max(b ** 4, 1 << e_eps) if e_eps < 10 ** 6 else None   # n_eps itself, when it is not too long

        def defn(n):
            if thr is not None:
                return n >= thr
            return n >= b ** 4 and n.bit_length() - 1 >= e_eps        # n >= 2^e iff msb(n) >= e

        cand = list(range(1, 1 << 14))
        for base in ([b ** 4] + ([1 << e_eps] if e_eps <= 2000 else [])):
            cand += [base + d for d in range(-3, 4)]
        cand += [(1 << k) + d for k in range(1, 700) for d in (-1, 0, 1)]
        cand += [rng8.getrandbits(rng8.randint(1, 700)) | 1 for _ in range(3000)]
        for n in cand:
            if n >= 1:
                assert test(n) == defn(n), (a, b, n)
                n_tests += 1
    out.append(f"(8c) Lemma 8.5(b),(c) (revision 2): floor(2^(ell-1)/(4(ell+1)^2)) <= 1 for 4 <= ell <= 11; for "
               f"{len(eps_rand)} rational eps (the 13 above and random a/b with b <= 2000) t(ell) <= ell-1 (2 <= ell <= 11) "
               f"and M(ell) <= 1 (4 <= ell <= 11), so ell* >= 11; for the 13 values above ell* >= 11 and "
               f"n_eps = max(b^4, 2^(ell*+1)) >= 2^12; the threshold test of Lemma 8.5(c) (b and e_eps in bit cells "
               f"with an end marker) agrees with the definition on {n_tests} values of n, reading at most msb(u)+2 cells per comparison")
    # (9)
    n = 1024
    n0 = -(-n // msb(n))
    ni, s = n0, 0
    while ni < n:
        ni = min(2 * ni, n)
        s += ni
    out.append(f"(9) n=1024: n0={n0}, sum n_(i+1) = {s} = {s / n:.3f} n")
    out.append(f"time {time.time() - t0:.1f} s")
    print("\n".join(out))


if __name__ == "__main__":
    main()
