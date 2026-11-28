"""check_r1.py -- checks of the arguments added in revision 1 of the note.

 (A) Lemma 8.1(d), the two steps added to its proof: for every non-empty set D of 4-bit words and
     every m = 1..9, with the witness nodes H = C_p(z) computed from the definition:
     (i)  if H' is a witness node properly contained in the witness node H, with positions p' and
          p, then p' < p and H' lies in one side of H;
     (ii) every side of H that contains a witness node contains a child of H (a node whose
          smallest proper witness superset is H);
     and the counting: empty sides pairwise disjoint, |H-set| <= e - 1, e*m <= n.
 (B) The example after Corollary 8.6: D = {2^63} u {i 2^20 : 0 <= i < 1024}; the root has one
     word on one side, yet r_2(D) = 9, r_4(D) = 8, r_8(D) = 7.
 (C) Corollary 7.3(b) (arrays with repeated keys): for random multisets of w-bit words,
     sum_x log(1+rho_x/log n) <= n log(1+Bbar/log n), n*Bbar <= B_AN, and
     N + n log(1 + Bbar/log n) <= 3 N log(2 + B_AN/(N log N)), where B_AN is the total length of
     the distinguishing prefixes of the N strings in the sense of Andersson and Nilsson (a key
     that occurs more than once has the whole string, w bits, as distinguishing prefix).
 (D) Lemma D8 (Appendix A): exact E[sum_j |B_j|^2] over all k-subsets, for 2 <= N <= 14 and
     N/2 <= k < N: at most 2N.  (For k < N/2 the bound can fail; the largest ratio is reported.)
 (E) Lemma D2 (Appendix A): chunk tables of b positions give pi_P(x), random P, b, x.
 (F) Lemmas D3 and D4 (Appendix A): the max formula, R from adjacent pairs, pi_P increasing for
     random supersets P of R(A).
 (G) Section 1.3: r(A) <= w_A = msb(min A xor max A) + 1, and all words of A agree on the bits
     >= w_A (the stripped-key baseline).
Deterministic (fixed seeds).
"""
import bisect
import itertools
import math
import random
import sys
import time

sys.dont_write_bytecode = True
from propk_ref import msb, delta, R_set, Extractor, proj
from check_bprime import patricia_nodes, R_m_nodes


def popcount(z):
    return bin(z).count("1")


def part_A():
    """Lemma 8.1(d) steps on all subsets of [0,16)."""
    # blocks: for p in 0..3 and a prefix value, the 16-bit masks of the dyadic interval of words
    # agreeing above p, and of its 0-side and 1-side
    blocks = []
    for p in range(4):
        size = 1 << (p + 1)
        for start in range(0, 16, size):
            full = 0
            side0 = 0
            side1 = 0
            for v in range(start, start + size):
                full |= 1 << v
                if (v >> p) & 1:
                    side1 |= 1 << v
                else:
                    side0 |= 1 << v
            blocks.append((p, full, side0, side1))
    cases = attained = 0
    for Dm in range(1, 1 << 16):
        n = popcount(Dm)
        # candidate nodes: C_p(z) = D cap block, for blocks that contain a word of D
        cand = []
        for (p, full, s0, s1) in blocks:
            c0 = popcount(Dm & s0)
            c1 = popcount(Dm & s1)
            if c0 and c1:
                cand.append((p, Dm & full, Dm & s0, Dm & s1, min(c0, c1)))
        for m in range(1, 10):
            H = [(p, h, a0, a1) for (p, h, a0, a1, mn) in cand if mn >= m]
            # distinct witness nodes (as sets) -- a node determines its position
            seen = {}
            for (p, h, a0, a1) in H:
                if h in seen:
                    assert seen[h][0] == p
                seen[h] = (p, a0, a1)
            nodes = list(seen.items())
            rm = len({p for (h, (p, a0, a1)) in nodes})
            # (i)
            for (h1, (p1, _, _)) in nodes:
                for (h2, (p2, a0, a1)) in nodes:
                    if h1 != h2 and (h1 & h2) == h1:        # h1 proper subset of h2
                        assert p1 < p2, "(i) p' < p"
                        assert (h1 & a0) == h1 or (h1 & a1) == h1, "(i) one side"
            # parents
            parent = {}
            for (h1, _) in nodes:
                best = None
                for (h2, _) in nodes:
                    if h1 != h2 and (h1 & h2) == h1:
                        if best is None or popcount(h2) < popcount(best):
                            best = h2
                parent[h1] = best
            # (ii) and counting
            e = 0
            empty_sides = []
            for (h2, (p2, a0, a1)) in nodes:
                for side in (a0, a1):
                    inside = [h1 for (h1, _) in nodes if h1 != h2 and (h1 & side) == h1]
                    if inside:
                        assert any(parent[h1] == h2 for h1 in inside), "(ii) child in side"
                    else:
                        e += 1
                        empty_sides.append(side)
            for s1_, s2_ in itertools.combinations(empty_sides, 2):
                assert s1_ & s2_ == 0, "empty sides disjoint"
            if nodes:
                assert len(nodes) <= e - 1
                assert e * m <= n
                assert rm <= n / m - 1 + 1e-12
                attained += abs(rm - (n / m - 1)) < 1e-12
            cases += 1
    return f"(A) Lemma 8.1(d) steps (i), (ii) and the counting: {cases} (set, m) cases (all non-empty subsets of 4-bit words, m = 1..9), all hold; bound n/m - 1 attained in {attained}"


def part_B():
    D = sorted({1 << 63} | {i << 20 for i in range(1024)})
    nodes = patricia_nodes(D)
    root = max(nodes, key=lambda t: t[3] - t[1])
    p, lo, mid, hi = root
    sides = (mid - lo, hi - mid)
    assert p == 63 and sides == (1024, 1)
    vals = {m: len(R_m_nodes(D, m, nodes)) for m in (2, 4, 8)}
    assert vals == {2: 9, 4: 8, 8: 7}
    return f"(B) example after Corollary 8.6: root at position 63 with sides {sides}; r_2 = {vals[2]}, r_4 = {vals[4]}, r_8 = {vals[8]}"


def part_C(rng):
    worst = worst_chain = 0.0
    cnt = 0
    for trial in range(4000):
        w = rng.choice([8, 16, 32, 64])
        n = rng.randint(2, min(300, (1 << w) - 1))
        D = sorted(rng.sample(range(1 << w), n) if w <= 16 else {rng.getrandbits(w) for _ in range(n)})
        n = len(D)
        if n < 2:
            continue
        mode = trial % 4
        mult = []
        for x in D:
            if mode == 0:
                c = 1
            elif mode == 1:
                c = rng.choice([1, 1, 1, 2, 3])
            elif mode == 2:
                c = rng.choice([1, 1, 50])
            else:
                c = rng.randint(1, 30 * n) if rng.random() < 0.05 else 1
            mult.append(c)
        N = sum(mult)
        if N < 2:
            continue
        RD = sorted(R_set(D))
        dx = []
        for i, x in enumerate(D):
            c_ = []
            if i:
                c_.append(delta(x, D[i - 1]))
            if i + 1 < n:
                c_.append(delta(x, D[i + 1]))
            dx.append(min(c_))
        rho = [len(RD) - bisect.bisect_left(RD, d) for d in dx]
        Bbar = sum(w - d for d in dx) / n
        B_AN = sum((w if c >= 2 else w - d) * c for d, c in zip(dx, mult))
        ln = math.log2(n)
        lN = math.log2(N)
        lhs_sum = sum(math.log2(1 + r / ln) for r in rho)
        jensen = n * math.log2(1 + Bbar / ln)
        assert lhs_sum <= jensen + 1e-9
        assert n * Bbar <= B_AN + 1e-9
        tt = B_AN / (N * lN)
        rhs = 3 * N * math.log2(2 + tt)
        assert N + jensen <= rhs + 1e-9
        # the two intermediate inequalities of the proof
        s = n / N
        t1 = n * Bbar / (N * lN)
        assert s * math.log2(1 + t1 / s) <= math.log2(1 + t1) + 1e-12
        assert n * math.log2(lN / ln) <= N + 1e-9
        worst = max(worst, (N + jensen) / (N * math.log2(2 + tt)))
        worst_chain = max(worst_chain, (N + lhs_sum) / (N * math.log2(2 + tt)))
        cnt += 1
    return (f"(C) Corollary 7.3(b): {cnt} random multisets (w in {{8,16,32,64}}, n <= 300, multiplicities up to 30n): "
            f"all inequalities hold; max (N + n log(1+Bbar/log n)) / (N log(2 + B_AN/(N log N))) = {worst:.3f} (claim <= 3); "
            f"same with the sum of Theorem D: {worst_chain:.3f}")


def part_D():
    worst_ok = 0.0
    worst_small_k = 0.0
    cases = 0
    for N in range(2, 15):
        for k in range(1, N):
            tot = 0
            num = 0
            for sub in itertools.combinations(range(N), k):
                chosen = set(sub)
                ssq = 0
                run = 0
                for i in range(N):
                    if i in chosen:
                        ssq += run * run
                        run = 0
                    else:
                        run += 1
                ssq += run * run
                tot += ssq
                num += 1
            ex = tot / num
            if 2 * k >= N:
                assert ex <= 2 * N + 1e-12, (N, k, ex)
                worst_ok = max(worst_ok, ex / N)
                cases += 1
            else:
                worst_small_k = max(worst_small_k, ex / N)
    return (f"(D) Lemma D8: exact expectation over all k-subsets, 2 <= N <= 14, N/2 <= k < N ({cases} pairs): "
            f"max E[sum |B_j|^2]/N = {worst_ok:.4f} (claim <= 2); for k < N/2 the ratio reaches {worst_small_k:.3f}")


def part_E(rng):
    cnt = 0
    for trial in range(3000):
        w = rng.choice([16, 64, 128])
        r = rng.randint(1, min(w, 40))
        P = sorted(rng.sample(range(w), r), reverse=True)
        b = rng.randint(1, 6)
        ex = Extractor(P, b)
        assert ex.nchunks == -(-r // b)
        assert all(len(tb) == 1 << Lc and Lc <= b for (_, Lc, tb) in ex.chunks)
        for _ in range(20):
            x = rng.getrandbits(w)
            assert ex.code(x) == proj(x, P)
            cnt += 1
    return f"(E) Lemma D2: 3000 random (P, b) with ceil(r/b) chunks of at most 2^b patterns; {cnt} projections equal to the definition"


def part_F(rng):
    cnt = 0
    for trial in range(3000):
        w = rng.choice([8, 16, 64])
        n = rng.randint(2, 60)
        A = sorted({rng.getrandbits(w) for _ in range(n)})
        if len(A) < 2:
            continue
        adj = [delta(A[j], A[j + 1]) for j in range(len(A) - 1)]
        for _ in range(30):
            i = rng.randrange(len(A) - 1)
            i2 = rng.randrange(i + 1, len(A))
            assert delta(A[i], A[i2]) == max(adj[i:i2])
        allp = {delta(x, y) for x, y in itertools.combinations(A, 2)} if len(A) <= 30 else None
        if allp is not None:
            assert allp == set(adj)
        R = set(adj)
        extra = set(rng.sample(range(w), rng.randint(0, w // 2)))
        P = sorted(R | extra, reverse=True)
        codes = [proj(x, P) for x in A]
        assert all(c1 < c2 for c1, c2 in zip(codes, codes[1:]))
        cnt += 1
    return f"(F) Lemmas D3, D4: {cnt} random sets: max formula, R(A) from adjacent pairs, pi_P strictly increasing for random P containing R(A)"


def part_G(rng):
    cnt = 0
    for trial in range(3000):
        w = rng.choice([16, 64, 200])
        base = rng.getrandbits(w)
        span = rng.randint(1, w)
        A = sorted({base ^ rng.getrandbits(span) for _ in range(rng.randint(2, 50))})
        if len(A) < 2:
            continue
        wA = msb(A[0] ^ A[-1]) + 1
        assert len(R_set(A)) <= wA
        assert all((x >> wA) == (A[0] >> wA) for x in A)
        cnt += 1
    return f"(G) stripped-key baseline: {cnt} random sets: r(A) <= w_A and all words agree on the bits >= w_A"


def main():
    t0 = time.time()
    rng = random.Random(5901)
    out = [part_A(), part_B(), part_C(rng), part_D(), part_E(rng), part_F(rng), part_G(rng)]
    out.append(f"time {time.time() - t0:.1f} s")
    print("\n".join(out))


if __name__ == "__main__":
    main()
