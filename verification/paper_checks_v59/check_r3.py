"""check_r3.py -- checks for the passages changed in revision 3 (written by the session assistant
after its own reading of revision 2; not by the agents of revisions 0-2).

(A) The near-tight family of Remark K3tight, built here from its description in Section 9
    (Part 4(a) of check_propk.py), with construction code independent of check_propk.py:
    R(S) is the stated set of positions; rho = c_{i*} + 1 and I = i* + 1; the closed form
        Sigma = |X| + (lam+1) * ( sum_{i=2}^{i*} (t+2-i) + (2i*-2)(t-i*+2) )
    equals the Sigma of the reference implementation propk_ref.py (shape D); the spine
    instances evolve as the text says (checked from the spine record for lam <= 13); the pi_x
    take the stated values; and the two ratios of Remark K3tight are recomputed.
(B) The equality case of Section 9: S = {34, 735, 1196, 7401, 12820}, Q = {3976, 318},
    lam = 3, w = 48: P = {13, 12, 10, 9}, one split, Sigma = 14 = |X|(ceil(log L)+1) in both
    shapes, and the instances of the split are those computed by hand.
(C) check_r2.py, part (A): the expected number of trials 2^ceil(log z)/z of a rejection draw is
    less than 2 for 2 <= z <= 4096, with maximum 4096/2049 = 1.99902... at z = 2049.
Deterministic, standard library only.
"""
import bisect
import math
import os
import sys
from fractions import Fraction

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import propk_ref as pr  # noqa: E402


def delta(x, y):
    return (x ^ y).bit_length() - 1


def family(lam, istar, Xmax, below=None):
    """The family of Section 9, Part 4(a), from the text of the note (revision 3).
    below = number of query words per cluster below its word of S (the text: i*-1)."""
    assert (1 << (istar - 2)) < lam < (1 << (istar - 1)) and istar >= 3
    c = lam << (istar - 2)                 # c_{i*-1}
    ci = lam << (istar - 1)                # c_{i*}
    Lp = ci - c + 1                        # number of lower positions b_1..b_L'
    gadgets = (c - lam + 1) + (Lp + 1)     # words of S outside the clusters
    t = (Xmax - gadgets) // (lam + 1) - 1  # query words per cluster
    assert t >= istar
    G = max(4, (t + 2).bit_length() + 1)   # width of the gap
    w = c + G + Lp + 4
    p = [None] + [w - j for j in range(1, c + 1)]
    lo = p[c] - G
    b = [None] + [lo - j for j in range(1, Lp + 1)]
    assert b[Lp] >= 0
    mu = 1 << (G - 1)
    nb = istar - 1 if below is None else below
    gaps = list(range(1, nb + 1)) + list(range(mu + 1, mu + t - nb + 1))
    assert len(gaps) == t and max(gaps) < (1 << G)
    S, Q, clusters = set(), [], []
    for j in range(lam + 1):
        u = 0 if j == 0 else 1 << p[j]
        s = u | (mu << lo)
        S.add(s)
        qs = [u | (g << lo) for g in gaps]
        Q.extend(qs)
        clusters.append((s, qs))
    h0 = (1 << p[1]) | (1 << p[2])
    k0 = (1 << p[1]) | (1 << p[3])
    hw = [h0] + [h0 | (1 << p[j]) for j in range(lam + 1, c + 1)]
    kw = [k0] + [k0 | (1 << b[j]) for j in range(1, Lp + 1)]
    S.update(hw)
    S.update(kw)
    S = sorted(S)
    X = sorted(S + Q)
    assert len(set(X)) == len(X) == len(S) + len(Q) <= Xmax <= (1 << lam) and lam <= w
    return dict(S=S, Q=Q, X=X, w=w, c=c, ci=ci, Lp=Lp, t=t, G=G, lo=lo, mu=mu, p=p, b=b,
                clusters=clusters, hw=hw, kw=kw, gaps=gaps)


def pis(X, P):
    """pi_x = |P cap [d_x, w)|, d_x = min over the other words of X (attained at a neighbour)."""
    Pdesc = sorted(P, reverse=True)
    out = {}
    for i, x in enumerate(X):
        cand = []
        if i > 0:
            cand.append(delta(x, X[i - 1]))
        if i + 1 < len(X):
            cand.append(delta(x, X[i + 1]))
        d = min(cand)
        out[x] = sum(1 for q in Pdesc if q >= d)
    return out


def part_a():
    lines = ["(A) the near-tight family of Remark K3tight, built from the text of Section 9"]
    plan = [(7, 4, 1 << 7, True), (9, 5, 1 << 9, True), (12, 5, 1 << 12, False),
            (13, 5, 1 << 13, False), (17, 6, 1 << 17, False), (33, 7, 1 << 17, False)]
    for lam, istar, Xmax, spine_check in plan:
        f = family(lam, istar, Xmax)
        S, Q, X, c, ci, Lp, t = f['S'], f['Q'], f['X'], f['c'], f['ci'], f['Lp'], f['t']
        P = pr.branching_desc(S)
        expect = sorted(f['p'][1:] + f['b'][1:], reverse=True)
        assert P == expect, "R(S) is not {p_1..p_c, b_1..b_L'}"
        rho = len(P)
        assert rho == ci + 1
        I = next(i for i in range(1, 64) if (lam << (i - 1)) >= rho)
        assert I == istar + 1
        # pi_x as stated in the text
        pi = pis(X, set(P))
        for s, qs in f['clusters']:
            assert pi[s] == c and all(pi[q] == c for q in qs)
        hw, kw = f['hw'], f['kw']
        assert pi[hw[0]] == c and pi[kw[0]] == rho
        for idx, j in enumerate(range(lam + 1, c + 1), start=1):
            assert pi[hw[idx]] == j
        for j in range(1, Lp + 1):
            assert pi[kw[j]] == c + j
        # Sigma by the closed form and by the reference implementation (shape D)
        nX = len(X)
        hand = nX + (lam + 1) * (sum(t + 2 - i for i in range(2, istar + 1))
                                 + (2 * istar - 2) * (t - istar + 2))
        st = pr.Stats()
        slog = [] if spine_check else None
        ans = pr.prop_k(S, Q, lam, f['w'], 'D', check=False, relaxed=False, stats=st, spine_log=slog)
        assert ans == [bisect.bisect_left(S, x) for x in Q], "ranks"
        assert st.total_size == hand, (st.total_size, hand)
        if spine_check:
            # spine instances: node 1 is the root; at node i (2 <= i <= i*) one instance per
            # cluster, holding its word of S and its queries with gap value >= i; none at I
            by_node = {}
            for rec in slog:
                by_node.setdefault(rec[0], []).append(rec)
            assert len(by_node[1]) == 1
            for i in range(2, istar + 1):
                insts = by_node.get(i, [])
                assert len(insts) == lam + 1, (i, len(insts))
                got = sorted(sorted(Q[h] for h in rec[3]) for rec in insts)   # handles are indices into Q
                want = sorted(sorted(q for q in qs if ((q >> f['lo']) & ((1 << f['G']) - 1)) >= i)
                              for s, qs in f['clusters'])
                assert got == want, ("spine node", i)
            assert I not in by_node
        fine = sum(4 + 3 * math.log2(1 + pi[x] / lam) for x in X)
        coarse = sum(1 + math.log2(1 + pi[x] / lam) for x in X)
        lines.append(f"  lam={lam} i*={istar}: |X|={nX} (|S|={len(S)}, |Q|={len(Q)}), t={t}, w={f['w']}, "
                     f"rho={rho}, I={I}; Sigma={st.total_size} = closed form {hand}; "
                     f"Sigma/sum(4+3log(1+pi/lam))={st.total_size / fine:.4f}; "
                     f"Sigma/sum(1+log(1+pi/lam))={st.total_size / coarse:.4f}"
                     f"{'; spine instances as stated' if spine_check else ''}")
    # the position of the word of S inside its cluster matters: with no query word below it,
    # the root split removes it as the minimum and answers its whole cluster (Sigma = |X|)
    f = family(17, 6, 1 << 17, below=0)
    S, Q, X = f['S'], f['Q'], f['X']
    st = pr.Stats()
    ans = pr.prop_k(S, Q, 17, f['w'], 'D', check=False, relaxed=False, stats=st)
    assert ans == [bisect.bisect_left(S, x) for x in Q]
    assert st.total_size == len(X)
    pi = pis(X, set(pr.branching_desc(S)))
    coarse = sum(1 + math.log2(1 + pi[x] / 17) for x in X)
    lines.append(f"  variant lam=17 i*=6 with no query word below the word of S: Sigma={st.total_size} = |X|; "
                 f"Sigma/sum(1+log(1+pi/lam))={st.total_size / coarse:.4f}")
    return lines


def part_b():
    S, Q, lam, w = [34, 735, 1196, 7401, 12820], [3976, 318], 3, 48
    assert pr.branching_desc(S) == [13, 12, 10, 9]
    out = ["(B) the equality case of Section 9"]
    for shape in 'AD':
        st = pr.Stats()
        ans = pr.prop_k(S, Q, lam, w, shape, check=True, relaxed=False, stats=st)
        assert ans == [3, 1] == [bisect.bisect_left(S, x) for x in Q]
        assert st.splits == 1 and st.total_size == 14 == 7 * (1 + 1)
        assert st.upper_instances == 1 and st.lower_instances == 1 and st.followers == 0
        out.append(f"  shape {shape}: P=[13,12,10,9], splits={st.splits}, Sigma={st.total_size} = |X|(ceil(log L)+1) = 14, "
                   f"ranks {ans}")
    # the split by hand: sigma = p_3 - 0 = 10; upper parts x >> 10
    up = {x: x >> 10 for x in S + Q}
    assert up == {34: 0, 735: 0, 1196: 1, 7401: 7, 12820: 12, 3976: 3, 318: 0}
    out.append("  upper parts (x >> 10): 34,735,318 -> 0; 1196 -> 1; 7401 -> 7; 12820 -> 12; 3976 -> 3 "
               "(unflagged): upper instance of size 5, lower instance {735 | 318} with offset 1")
    return out


def part_c():
    best = max((Fraction(1 << (z - 1).bit_length(), z), z) for z in range(2, 4097))
    assert best[0] < 2 and best[1] == 2049 and best[0] == Fraction(4096, 2049)
    return [f"(C) max of 2^ceil(log z)/z over 2 <= z <= 4096: {float(best[0]):.6f} at z={best[1]} (< 2)"]


def main():
    lines = part_a() + part_b() + part_c()
    print("\n".join(lines))
    print("all assertions held")


if __name__ == "__main__":
    main()
