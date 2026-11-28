"""check_propk.py -- machine check of Proposition K and Lemmas K1, K2, K3 (Section 5).

The reference implementation propk_ref.prop_k follows Procedure K of the note literally (split
steps S1-S4, single leaves, the batched block leaves of Lemma 4.3 with D2 chunk tables and two
LSD radix sorts with keys (leaf id, code, tag), followers in reverse order).  With check=True it
asserts at run time, for every instance: (I1), (I2), and (I3) by brute force; at every split the
size inequality of Lemma K1(v); after every step the frontier bound of Proposition K(b); at the
leaves: |F| <= 2 at singles, R(F) inside the block positions, pi increasing on F (Lemma D4),
the count of Lemma 4.1 against bisect, at most 4 chunks per block, leaf ids < 2^(lam-1).
This script additionally checks every rank against bisect, Lemma K2 (shape A: every depth has
total size <= |X|, and Sigma <= |X|(ceil(log L)+1) <= |X|(2+2log(1+rho/lam))) and Lemma K3
(shape D: Sigma <= sum_x (4 + 3 log2(1 + pi_x/lam))).

Part 1: exhaustive, w = 4: every non-empty S of 4-bit words with Q = all other 4-bit words,
        lam in {1,2,3,4}, both shapes.  lam = 4 satisfies |X| <= 2^lam; lam = 1,2,3 are run in
        'relaxed' mode (leaf-id field as wide as needed), which exercises the logic with blocks
        of 1..3 positions, singles (lam = 1) and the lam^2 threshold; lam = 1 is outside the
        hypothesis lam >= 2 of Proposition K.
        Note (revision 1): here |X| = 16, so only lam = 4 is inside the hypothesis |X| <= 2^lam,
        and for lam = 4 the root is a single block (rho <= 4 = lam): no split is tested inside the
        hypotheses by Part 1.  The exhaustive test of the split inside the hypotheses is in
        check_propk_within.py.  The counts of splits and lower instances are printed below.
Part 2: random, within the hypotheses (2 <= lam <= 8, |X| <= 2^lam), w up to 128, structured
        families (including 'comb' sets with rho close to |S|-1, which give singles and
        rho > lam^2 within the hypotheses); check=True.
Part 3: relaxed, many blocks and singles: lam in {2,3,4}, |X| up to 400, w in {64, 128};
        check=True in every tenth trial.
Revision 2 (finding A2adversary-1):
  * In every shape-D run with lam >= 2 the steps of the proof of Lemma K3 are checked as well,
    from a record of the spine instances (propk_ref.prop_k(..., spine_log=...)): Step 1 (a spine
    instance consists of |J| different words that agree on all bits >= top), Step 2 (a word in a
    spine instance at node i+1 has pi_x >= c_i; the spine nodes of x are 1..i_x), and the
    charging of Step 3:  Sigma <= sum_x (min(i_x, I-1) + Delta_{i_x} + 1)
                               <= sum_x (min(i_x, I-1) + max(1, 2 i_x - 2))
                               <= sum_x (4 + 3 log2(1 + pi_x/lam)).
  * Part 4: an explicit family inside the hypotheses on which the finer bound of Lemma K3 is
    nearly attained (clusters whose query words reach spine node i* and then cross the cut-off
    tree of singles of node i* without loss), and an explicit instance with a split on which the
    depth form |X|(ceil(log L)+1) of Lemma K2 is attained.
Deterministic (fixed seeds).
"""
import bisect
import math
import random
import sys
import time

sys.dont_write_bytecode = True
from propk_ref import Stats, prop_k, k2_bound, k3_bound, bal_depth, branching_desc, Tree


def k3_steps(S, Q, lam, P, spine_log, I, total_size, fine, pis):
    """Check Steps 1-3 of the proof of Lemma K3 from the record of the spine instances.
    Returns (bound_charge, bound_inter, i_x dict)."""
    Sset = set(S)
    c = [0] + [lam << (i - 1) for i in range(1, I + 1)]
    seen = {}
    for (i, top, Fv, Uh) in spine_log:
        pref = Q[Uh[0]] >> top
        words = [(pref << top) | f for f in Fv] + [Q[h] for h in Uh]
        # Step 1: |X_J| = |J|, the S-words are words of S, all words agree on the bits >= top
        assert all(((pref << top) | f) in Sset for f in Fv), "K3 step 1: F-value is no word of S"
        assert all((Q[h] >> top) == pref for h in Uh), "K3 step 1: prefix"
        assert len(set(words)) == len(Fv) + len(Uh), "K3 step 1: |X_J| = |J|"
        for x in words:
            seen.setdefault(x, []).append(i)
            if i >= 2:
                assert pis[x] >= c[i - 1], "K3 step 2: pi_x >= c_i at node i+1"
    X = list(S) + list(Q)
    ix = {}
    for x in X:
        nodes = sorted(seen.get(x, []))
        assert nodes == list(range(1, len(nodes) + 1)), "K3 step 2: spine nodes of x are 1..i_x"
        ix[x] = len(nodes)
    T = Tree(len(P), lam, 'D')
    Delta = {}
    for i in range(1, I + 1):
        hi = c[i] if i < I else len(P)
        Delta[i] = bal_depth(T.bal_root(c[i - 1], hi)[4])
        assert Delta[i] + 1 <= max(1, 2 * i - 2), "Lemma 5.4(c)"
    b_charge = sum(min(ix[x], I - 1) + Delta[ix[x]] + 1 for x in X)
    b_inter = sum(min(ix[x], I - 1) + max(1, 2 * ix[x] - 2) for x in X)
    assert total_size <= b_charge <= b_inter <= fine + 1e-9, ("K3 charging", total_size, b_charge, b_inter, fine)
    for x in X:
        if ix[x] >= 2:
            assert ix[x] <= 2 + math.log2(pis[x] / lam) + 1e-9, "K3 eq. (ix)"
    return b_charge, b_inter, ix


class Agg:
    def __init__(self, name):
        self.name = name
        self.runs = 0
        self.ranks = 0
        self.inst = 0
        self.singles = 0
        self.blocks = 0
        self.followers = 0
        self.max_passes = 0
        self.k2max = 0.0
        self.k2max_closed = 0.0
        self.k3max = 0.0
        self.k3max_coarse = 0.0
        self.k3_lam1_fail = 0
        self.frontier = 0.0
        self.rho_gt_lam2 = 0
        self.runs_with_singles = 0
        self.runs_with_blocks = 0
        self.splits = 0
        self.lower = 0
        self.runs_with_split = 0
        self.k3steps = 0             # revision 2: shape-D runs with the steps of K3 checked
        self.k3charge_max = 0.0      # max Sigma / sum_x(min(i_x,I-1) + Delta_{i_x} + 1)
        self.k3inter_max = 0.0       # max Sigma / sum_x(min(i_x,I-1) + max(1, 2i_x-2))
        self.k3_max_ix = 0

    def lines(self):
        out = [
            f"{self.name}: {self.runs} runs of Procedure K, {self.ranks} ranks, all equal to bisect",
            f"  instances {self.inst}, single-leaf instances {self.singles}, block-leaf instances {self.blocks}, follower records {self.followers}",
            f"  runs with singles {self.runs_with_singles}, runs with block leaves {self.runs_with_blocks}, runs with rho > lam^2 {self.rho_gt_lam2}",
            f"  splits {self.splits} (in {self.runs_with_split} runs), lower instances {self.lower}",
            f"  max radix passes per sort {self.max_passes}; max frontier/|X| {self.frontier:.3f}",
            f"  K2 (shape A): max Sigma/(|X|(ceil(log L)+1)) = {self.k2max:.3f}, max Sigma/(|X|(2+2log(1+rho/lam))) = {self.k2max_closed:.3f}",
            f"  K3 (shape D): max Sigma/sum(4+3log(1+pi/lam)) = {self.k3max:.3f}, max Sigma/(4 sum(1+log(1+pi/lam))) = {self.k3max_coarse:.3f}",
        ]
        if self.k3steps:
            out.append(f"  K3 proof steps (revision 2) checked in {self.k3steps} shape-D runs; max Sigma/charge bound = {self.k3charge_max:.3f}, "
                       f"max Sigma/intermediate bound = {self.k3inter_max:.3f}, max i_x = {self.k3_max_ix}")
        return out


def run(agg, S, Q, lam, w, shape, check, relaxed, wordsX=None, steps=True):
    st = Stats()
    slog = [] if (shape == 'D' and steps and lam >= 2) else None
    ans = prop_k(S, Q, lam, w, shape, check=check, relaxed=relaxed, stats=st, spine_log=slog)
    exp = [bisect.bisect_left(S, x) for x in Q]
    assert ans == exp, (S, Q, lam, shape)
    agg.runs += 1
    agg.ranks += len(Q)
    if len(S) < 2 or not Q:
        return
    X = len(S) + len(Q)
    agg.inst += st.instances
    agg.singles += st.single_instances
    agg.blocks += st.block_instances
    agg.followers += st.followers
    agg.splits += st.splits
    agg.lower += st.lower_instances
    agg.runs_with_split += st.splits > 0
    agg.max_passes = max(agg.max_passes, st.max_passes)
    agg.frontier = max(agg.frontier, st.max_live / X)
    agg.runs_with_singles += st.single_instances > 0
    agg.runs_with_blocks += st.block_instances > 0
    rho = len(st.P)
    agg.rho_gt_lam2 += rho > lam * lam
    if shape == 'A':
        b1, b2 = k2_bound(X, rho, lam)
        for d, z in st.size_by_node.items():
            assert z <= X, "K2: depth total exceeds |X|"
        assert st.total_size <= b1 + 1e-9, "K2 depth bound"
        assert b1 <= b2 + 1e-9, "K2 closed form"
        agg.k2max = max(agg.k2max, st.total_size / b1)
        agg.k2max_closed = max(agg.k2max_closed, st.total_size / b2)
    else:
        Xs = wordsX if wordsX is not None else sorted(S + list(Q))
        fine, coarse, pis = k3_bound(Xs, st.P, lam)
        if lam >= 2:
            assert st.total_size <= fine + 1e-9, ("K3", S, Q, lam)
        elif st.total_size > fine + 1e-9:
            agg.k3_lam1_fail += 1
        agg.k3max = max(agg.k3max, st.total_size / fine)
        agg.k3max_coarse = max(agg.k3max_coarse, st.total_size / coarse)
        if slog is not None:
            bc, bi, ix = k3_steps(S, Q, lam, st.P, slog, st.spine_I, st.total_size, fine, pis)
            agg.k3steps += 1
            agg.k3charge_max = max(agg.k3charge_max, st.total_size / bc)
            agg.k3inter_max = max(agg.k3inter_max, st.total_size / bi)
            agg.k3_max_ix = max(agg.k3_max_ix, max(ix.values()))
            return st, fine, coarse, bc, bi, ix
    return st


def family(rng, kind, n, w):
    """A set of at most n distinct w-bit words of the given kind.  Every loop is bounded: if a
    kind cannot produce n distinct words (small w), it is filled up with random words, and if
    even that fails (n > 2^w), fewer words are returned."""
    n = min(n, 1 << w)
    s = set()

    def gen_until(gen, target, limit):
        tries = 0
        while len(s) < target and tries < limit:
            s.add(gen())
            tries += 1

    if kind == 'random':
        gen_until(lambda: rng.getrandbits(w), n, 50 * n + 1000)
    elif kind == 'fewpos':
        pos = rng.sample(range(w), min(w, rng.randint(2, 12)))
        base = rng.getrandbits(w)
        for p in pos:
            base &= ~(1 << p)

        def g():
            v = base
            for p in pos:
                if rng.random() < 0.5:
                    v |= 1 << p
            return v
        gen_until(g, n, 50 * n)
    elif kind == 'cluster':
        cs = [rng.getrandbits(w) for _ in range(rng.randint(1, 4))]
        gen_until(lambda: rng.choice(cs) ^ rng.getrandbits(rng.randint(1, max(2, w // 3))), n, 50 * n)
    elif kind == 'deeptail':
        gen_until(lambda: rng.getrandbits(min(w, 10)), max(2, n // 2), 50 * n)
        p = min(w, 10)
        while len(s) < n and p < w:
            s.add((1 << p) | rng.getrandbits(p))
            p += 1
    elif kind == 'outliers':
        core_bits = min(w - 1, 8)
        gen_until(lambda: rng.getrandbits(core_bits), max(2, n - min(w - core_bits - 1, max(1, n // 4))), 50 * n)
        p = core_bits + 1
        while len(s) < n and p < w:
            s.add((1 << p) | 5)
            p += 1
    elif kind == 'fulltrie':
        h = max(1, min(int(math.log2(max(2, n))), 7, w.bit_length()))
        for i in range(1 << h):
            node = 0
            x = 0
            for dpt in range(h):
                bit = (i >> (h - 1 - dpt)) & 1
                pos = w - 1 - (node % w)
                if bit:
                    x |= 1 << pos
                node = 2 * node + 1 + bit
            s.add(x)
    elif kind == 'comb':
        # one-hot words and words of the form 2^p - 1: (almost) every adjacent pair branches
        # at its own position, so rho is close to |S| - 1 (exercises singles and rho > lam^2)
        ps = rng.sample(range(1, w), min(n, w - 1))
        for p in ps:
            s.add((1 << p) if rng.random() < 0.7 else (1 << p) - 1)
    elif kind == 'digits':
        h = 4
        L = max(1, w // h)
        for i in range(1 << h):
            x = 0
            for j in range(h):
                if (i >> j) & 1:
                    x |= ((1 << L) - 1) << (L * j)
            s.add(x)
    gen_until(lambda: rng.getrandbits(w), n, 50 * n + 1000)
    out = sorted(s)
    rng.shuffle(out)
    return out[:n]


def main():
    lines = []
    t0 = time.time()
    # ---------------- Part 1: exhaustive w = 4
    for lam in (1, 2, 3, 4):
        agg = Agg(f"Part 1 (exhaustive w=4, lam={lam}{', relaxed' if lam < 4 else ''})")
        for mask in range(1, 1 << 16):
            S = [v for v in range(16) if (mask >> v) & 1]
            Q = [v for v in range(16) if not (mask >> v) & 1]
            if not Q:
                continue
            for shape in 'AD':
                run(agg, S, Q, lam, 4, shape, check=True, relaxed=(lam < 4))
        lines += agg.lines()
        if lam == 1:
            lines.append(f"  (lam=1 is outside Lemma K3's hypothesis; cases above its bound: {agg.k3_lam1_fail})")
    lines.append(f"Part 1 time {time.time() - t0:.1f} s")
    # ---------------- Part 2: random within the hypotheses
    t1 = time.time()
    rng = random.Random(20261113)
    agg = Agg("Part 2 (random, within hypotheses)")
    kinds = ['random', 'fewpos', 'cluster', 'deeptail', 'outliers', 'fulltrie', 'digits', 'comb', 'comb']
    for trial in range(30000):
        lam = rng.randint(2, 8)
        kind = kinds[trial % len(kinds)]
        w = rng.choice([8, 12, 16, 24, 32, 48, 64]) if kind != 'comb' else rng.choice([32, 64, 128])
        nX = rng.randint(2, min(1 << lam, 256))
        if kind == 'comb' and rng.random() < 0.7:
            nX = min(1 << lam, 256)
        Xw = family(rng, kind, nX, w)
        if len(Xw) < 2:
            continue
        rng.shuffle(Xw)
        k = rng.randint(1, len(Xw) - 1)
        S = sorted(Xw[:k])
        Q = Xw[k:]
        for shape in 'AD':
            run(agg, S, Q, lam, w, shape, check=True, relaxed=False)
    lines += agg.lines()
    lines.append(f"Part 2 time {time.time() - t1:.1f} s")
    # ---------------- Part 3: relaxed, many blocks and singles
    t2 = time.time()
    rng = random.Random(77)
    agg = Agg("Part 3 (relaxed, many blocks/singles, w in {64,128})")
    for trial in range(1800):
        lam = rng.choice([2, 3, 4])
        w = 64 if trial % 2 else 128
        nX = rng.randint(20, 400)
        kind = kinds[trial % len(kinds)]
        Xw = family(rng, kind, nX, w)
        rng.shuffle(Xw)
        k = max(2, int(len(Xw) * rng.choice([0.1, 0.3, 0.5, 0.8])))
        S = sorted(Xw[:k])
        Q = Xw[k:]
        for shape in 'AD':
            run(agg, S, Q, lam, w, shape, check=(trial % 10 == 0), relaxed=True)
    lines += agg.lines()
    lines.append(f"Part 3 time {time.time() - t2:.1f} s")
    # ---------------- Part 4 (revision 2): near-tight instances inside the hypotheses
    t3 = time.time()
    lines += part4()
    lines.append(f"Part 4 time {time.time() - t3:.1f} s")
    lines.append(f"total time {time.time() - t0:.1f} s")
    print("\n".join(lines))


def k3_family(lam, istar, Xmax):
    """The family of finding A2adversary-1, rebuilt here.  Needs c_{i*-1} <= lam^2 < c_{i*}, so that
    the cut-off tree of spine node i* has singles.  Upper positions p_1 > ... > p_c (c = c_{i*-1})
    occupy the top bits; below them an empty gap of G bits; below the gap the lower positions
    b_1 > ... > b_L with L = c_{i*} - c + 1 (so rho = c_{i*} + 1 and I = i* + 1).  There are lam+1
    clusters: the splitter s*_0 = MID * 2^lo and s*_j = 2^{p_j} + MID * 2^lo (1 <= j <= lam), and t
    query words per cluster that differ from its splitter only in the gap (i*-1 of them below it).
    Words of S only (gadgets): h0 = 2^{p_1} + 2^{p_2} and h0 + 2^{p_j} (lam < j <= c) realise the
    positions p_{lam+1..c}; k0 = 2^{p_1} + 2^{p_3} and k0 + 2^{b_j} realise b_1..b_L.
    Returns S (sorted), Q, w and the data of the construction."""
    c = [0] + [lam << (i - 1) for i in range(1, istar + 2)]
    cu, ci = c[istar - 1], c[istar]
    assert cu <= lam * lam < ci and cu >= 3
    L = ci - cu + 1
    clusters = lam + 1
    gadgets = (cu - lam + 1) + (L + 1)
    t = (Xmax - gadgets) // clusters - 1
    assert t >= istar + 1, "the family does not fit into |X| <= Xmax"
    G = max(4, (t + 2).bit_length() + 1)
    w = cu + G + L + 4
    p = [None] + [w - j for j in range(1, cu + 1)]
    lo = p[cu] - G
    bpos = [None] + [lo - j for j in range(1, L + 1)]
    assert bpos[L] >= 0
    MID = 1 << (G - 1)
    S, Q = set(), []
    below = list(range(1, istar))                                  # i*-1 gap values below MID
    above = list(range(MID + 1, 1 << G))
    others = [g for g in range(istar, MID)]
    chosen = below + (above + others)[:t - len(below)]
    assert len(chosen) == t and MID not in chosen
    for j in range(clusters):
        up = 0 if j == 0 else 1 << p[j]
        S.add(up | (MID << lo))
        for g in chosen:
            Q.append(up | (g << lo))
    h0 = (1 << p[1]) | (1 << p[2])
    S.add(h0)
    for j in range(lam + 1, cu + 1):
        S.add(h0 | (1 << p[j]))
    k0 = (1 << p[1]) | (1 << p[3])
    S.add(k0)
    for j in range(1, L + 1):
        S.add(k0 | (1 << bpos[j]))
    S = sorted(S)
    assert len(S) + len(Q) <= Xmax <= (1 << lam) and lam <= w
    assert not (set(S) & set(Q)) and len(set(Q)) == len(Q)
    expectP = sorted(p[1:] + bpos[1:], reverse=True)
    assert branching_desc(S) == expectP, "R(S) = upper and lower positions"
    return S, Q, w, dict(c=cu, L=L, t=t, G=G, clusters=clusters, gadgets=len(S) - clusters)


def part4():
    out = ["Part 4 (revision 2): near-tight instances inside the hypotheses of Proposition K"]
    # (a) Lemma K3: the near-tight family
    plan = [(7, 4, 1 << 7, True), (9, 5, 1 << 9, True), (12, 5, 1 << 12, True), (13, 5, 1 << 13, True),
            (17, 6, 1 << 17, False), (33, 7, 1 << 17, False)]
    best_fine = best_coarse = 0.0
    for (lam, istar, Xmax, chk) in plan:
        S, Q, w, data = k3_family(lam, istar, Xmax)
        agg = Agg("tmp")
        res = run(agg, S, Q, lam, w, 'D', check=chk, relaxed=False)
        st, fine, coarse, bc, bi, ix = res
        X = len(S) + len(Q)
        sum1 = coarse / 4                              # sum_x (1 + log2(1 + pi_x/lam))
        # every query word whose gap value is above its splitter reaches spine node i*
        Qset_high = [x for x in Q if ix[x] == istar]
        assert len(Qset_high) == data['clusters'] * (data['t'] - (istar - 1)), "words reaching node i*"
        r_fine, r_c4, r_c1 = st.total_size / fine, st.total_size / coarse, st.total_size / sum1
        best_fine, best_coarse = max(best_fine, r_fine), max(best_coarse, r_c1)
        out.append(f"  K3 family lam={lam} i*={istar}: |X|={X} (|S|={len(S)}, |Q|={len(Q)}), w={w}, rho={len(st.P)}, I={st.spine_I}, "
                   f"Sigma={st.total_size}; Sigma/sum(4+3log(1+pi/lam)) = {r_fine:.4f}; Sigma/(4 sum(1+log(1+pi/lam))) = {r_c4:.4f}, "
                   f"i.e. Sigma/sum(1+log(1+pi/lam)) = {r_c1:.4f}; Sigma/charge bound = {st.total_size / bc:.4f}; "
                   f"Sigma/intermediate bound = {st.total_size / bi:.4f}; per-instance checks {'on' if chk else 'off'}")
    out.append(f"  largest Sigma/sum(4+3log(1+pi/lam)) = {best_fine:.4f}; largest Sigma/sum(1+log(1+pi/lam)) = {best_coarse:.4f} "
               f"(so the constant C = 4 of Lemma K3 cannot be replaced by anything below {best_coarse:.2f})")
    # (b) Lemma K2: the depth form |X|(ceil(log L)+1) is attained with a split
    S, Q, lam, w = [0, 2, 4, 8, 16], [1, 12], 3, 5
    agg = Agg("tmp")
    st = run(agg, S, Q, lam, w, 'A', check=True, relaxed=False)
    X = len(S) + len(Q)
    b1, b2 = k2_bound(X, len(st.P), lam)
    assert st.splits == 1 and st.total_size == b1 == 2 * X, (st.splits, st.total_size, b1)
    out.append(f"  K2 depth form attained with a split: S={S}, Q={Q}, lam={lam}, w={w}: rho={len(st.P)}, "
               f"Sigma={st.total_size} = |X|(ceil(log L)+1) = {b1}; closed form {b2:.2f} (ratio {st.total_size / b2:.3f})")
    return out


if __name__ == "__main__":
    main()
