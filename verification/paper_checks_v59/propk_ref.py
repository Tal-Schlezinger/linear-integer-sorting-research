"""Reference implementation of Proposition K (batched ranks by halving over branching
positions) as specified in the note branching_halving.tex, Section 5, with optional run-time
assertions of the invariants (I1)-(I3), Lemma K1, Proposition K(b), Lemma K2 and Lemma K3.

Python integers stand for words. Nothing here measures time. Deterministic.
Used by check_propk.py, check_sorts.py and check_bprime.py.
"""
import bisect
import math
import sys

sys.dont_write_bytecode = True


def msb(z):
    return z.bit_length() - 1


def delta(x, y):
    return (x ^ y).bit_length() - 1


def branching_desc(S):
    """S sorted distinct. R(S) listed in decreasing order (Lemma D3 + repeated msb)."""
    mask = 0
    for a, b in zip(S, S[1:]):
        mask |= 1 << msb(a ^ b)
    P = []
    while mask:
        p = msb(mask)
        P.append(p)
        mask ^= 1 << p
    return P


def R_set(D):
    """R(D) for an arbitrary iterable of distinct words (via adjacent pairs)."""
    a = sorted(D)
    return {delta(x, y) for x, y in zip(a, a[1:])}


# ---------------------------------------------------------------- position trees
# node formats:
#   ('B', alpha, beta, unit, L, kind)  balanced-tree node over (alpha, beta] with L leaves of
#                                      'unit' ranks each (the last one possibly shorter);
#                                      kind = 'blk' (leaves are blocks) or 'sgl' (singles)
#   ('S', i, c_prev, c_i)              spine node i < I: range (c_prev, rho], children
#                                      cut-off (c_prev, c_i] and spine node i+1


class Tree:
    def __init__(self, rho, lam, shape):
        self.rho, self.lam, self.shape = rho, lam, shape

    def bal_root(self, alpha, beta):
        lam = self.lam
        if beta <= lam * lam:
            unit, kind = lam, 'blk'
        else:
            unit, kind = 1, 'sgl'
        L = -(-(beta - alpha) // unit)
        return ('B', alpha, beta, unit, L, kind)

    def c(self, i):
        return 0 if i == 0 else self.lam * (1 << (i - 1))

    def spine(self, i):
        cp, ci = self.c(i - 1), self.c(i)
        if ci < self.rho:
            return ('S', i, cp, ci)
        return self.bal_root(cp, self.rho)          # last spine node I

    def root(self):
        if self.shape == 'A':
            return self.bal_root(0, self.rho)
        return self.spine(1)

    def rng(self, node):
        if node[0] == 'S':
            return node[2], self.rho
        return node[1], node[2]

    def is_leaf(self, node):
        return node[0] == 'B' and node[4] == 1

    def children(self, node):
        if node[0] == 'S':
            _, i, cp, ci = node
            return self.bal_root(cp, ci), self.spine(i + 1)
        _, a, b, unit, L, kind = node
        Lup = (L + 1) // 2
        mu = a + Lup * unit
        return ('B', a, mu, unit, Lup, kind), ('B', mu, b, unit, L - Lup, kind)


def bal_depth(L):
    """depth of a balanced tree with L leaves (ceil(half) leaves in the upper child)."""
    d = 0
    while L > 1:
        L = (L + 1) // 2
        d += 1
    return d


# ---------------------------------------------------------------- radix sort
def radix_sort(items, bits, d):
    """Stable LSD radix sort of (key, payload...) tuples by key (key < 2^bits), digit d bits."""
    passes = 0
    if not items:
        return items, 0
    base = 1 << d
    for shift in range(0, bits, d):
        cnt = [0] * base
        for it in items:
            cnt[(it[0] >> shift) & (base - 1)] += 1
        run = 0
        for i in range(base):
            c = cnt[i]
            cnt[i] = run
            run += c
        out = [None] * len(items)
        for it in items:
            dg = (it[0] >> shift) & (base - 1)
            out[cnt[dg]] = it
            cnt[dg] += 1
        items = out
        passes += 1
    return items, passes


class Extractor:
    """pi_P via Lemma D2 chunk tables: P given as relative positions (descending)."""

    def __init__(self, rel_desc, b):
        self.chunks = []
        for i in range(0, len(rel_desc), b):
            ch = rel_desc[i:i + b]
            Lc = len(ch)
            cmask = 0
            for p in ch:
                cmask |= 1 << p
            table = {}
            for val in range(1 << Lc):
                pat = 0
                for idx, p in enumerate(ch):
                    if (val >> (Lc - 1 - idx)) & 1:
                        pat |= 1 << p
                table[pat] = val
            self.chunks.append((cmask, Lc, table))
        self.nchunks = len(self.chunks)

    def code(self, v):
        c = 0
        for cmask, Lc, table in self.chunks:
            c = (c << Lc) | table[v & cmask]
        return c


def proj(v, rel_desc):
    c = 0
    for p in rel_desc:
        c = (c << 1) | ((v >> p) & 1)
    return c


# ---------------------------------------------------------------- Proposition K
class Stats:
    def __init__(self):
        self.total_size = 0          # sum over all instances created of |v|
        self.size_by_node = {}
        self.max_live = 0
        self.followers = 0
        self.instances = 0
        self.block_instances = 0
        self.single_instances = 0
        self.max_passes = 0
        self.blocks_built = 0
        self.max_leaf_id_bits = 0
        self.spine_inst = []         # (spine index, list of words) for shape D (check mode)
        self.k1_ok = True
        self.inst_records = []       # (node, size, depth info) in check mode
        # revision 1: counters of splits and of the instances they create
        self.splits = 0
        self.upper_instances = 0
        self.lower_instances = 0
        self.answered_in_split = 0


def prop_k(S, Q, lam, w, shape='A', check=False, relaxed=False, stats=None, spine_log=None):
    """Exact rank_S(x) = #{s in S : s < x} for all x in Q (list), S sorted distinct, Q distinct,
    disjoint from S.  lam >= 2 and |S|+|Q| <= 2^lam unless relaxed=True (then lam >= 1 and the
    leaf-id field is as wide as needed).  Returns the list of ranks (aligned with Q).
    Revision 2: if spine_log is a list and the shape is D, every instance at a spine node i
    (1 <= i <= I) is recorded as (i, top, list of F-values, list of U-handles); this is a record
    only and changes nothing in the procedure (used for the steps of Lemma K3 in
    check_propk.py)."""
    st = stats if stats is not None else Stats()
    k = len(S)
    nq = len(Q)
    X = k + nq
    if not relaxed:
        assert lam >= 2 and X <= (1 << lam)
    if nq == 0:
        return []
    if k == 1:
        return [1 if x > S[0] else 0 for x in Q]
    P = branching_desc(S)
    rho = len(P)
    assert 1 <= rho <= k - 1
    T = Tree(rho, lam, shape)
    last_spine = None
    if shape == 'D':
        I_last = 1
        while T.c(I_last) < rho:
            I_last += 1
        last_spine = (I_last, T.spine(I_last))   # the node of spine node I (a balanced-tree root)
        st.spine_I = I_last

    def top(alpha):
        return w if alpha == 0 else P[alpha - 1]

    def bottom(beta):
        return 0 if beta == rho else P[beta - 1]

    answer = [None] * nq
    followers = []
    # instance: (node, F list of (val, wt) sorted, U list of (val, handle), o, Sv (check))
    root = T.root()
    Sv0 = list(S) if check else None
    work = [(root, [(s, 1) for s in S], [(x, h) for h, x in enumerate(Q)], 0, Sv0, 0)]
    st.total_size += X
    st.instances += 1
    live = X
    st.max_live = max(st.max_live, live)
    batch = []
    Sidx = None

    def check_inst(node, F, U, o, Sv):
        a, b = T.rng(node)
        t, bt = top(a), bottom(b)
        width = t - bt
        lo = (1 << width) - 1
        # (I1)
        assert Sv, "empty S_v"
        pref = Sv[0] >> t
        assert all((s >> t) == pref for s in Sv), "I1 prefix"
        cnt = {}
        for s in Sv:
            v = (s >> bt) & lo
            cnt[v] = cnt.get(v, 0) + 1
        assert [f for f, _ in F] == sorted(cnt), "I1 values"
        assert all(cnt[f] == wt for f, wt in F), "I1 weights"
        Fset = set(cnt)
        # (I2)
        seen = set()
        for u, hd in U:
            x = Q[hd]
            assert ((x >> bt) & lo) == u, "I2 window value"
            assert (x >> t) == pref, "I2 prefix"
            assert u not in Fset, "I2 u in F"
            assert u not in seen, "I2 distinct"
            seen.add(u)
        # (I3)
        Fv = [f for f, _ in F]
        pw = [0]
        for _, wt in F:
            pw.append(pw[-1] + wt)
        for u, hd in U:
            r = bisect.bisect_left(S, Q[hd])
            assert r == o + pw[bisect.bisect_left(Fv, u)], "I3"

    while work:
        node, F, U, o, Sv, depth = work.pop()
        size = len(F) + len(U)
        assert F and U
        st.size_by_node[depth] = st.size_by_node.get(depth, 0) + size
        if spine_log is not None and shape == 'D':
            if node[0] == 'S':
                spine_log.append((node[1], top(T.rng(node)[0]), [f for f, _ in F], [hd for _, hd in U]))
            elif node == last_spine[1]:
                spine_log.append((last_spine[0], top(T.rng(node)[0]), [f for f, _ in F], [hd for _, hd in U]))
        if check:
            check_inst(node, F, U, o, Sv)
        if not T.is_leaf(node):
            st.splits += 1
            up, low = T.children(node)
            a, b = T.rng(node)
            mu = T.rng(up)[1]
            bt = bottom(b)
            sh = P[mu - 1] - bt
            lom = (1 << sh) - 1
            gid = {}
            groups = []
            for f, wt in F:
                h = f >> sh
                g = gid.get(h)
                if g is None:
                    g = len(groups)
                    gid[h] = g
                    groups.append([h, [], []])
                groups[g][1].append((f & lom, wt))
            nflag = len(groups)
            for u, hd in U:
                h = u >> sh
                g = gid.get(h)
                if g is None:
                    g = len(groups)
                    gid[h] = g
                    groups.append([h, [], []])
                groups[g][2].append((u & lom, hd))
            assert all(groups[j][0] < groups[j + 1][0] for j in range(nflag - 1))
            child_total = 0
            new_f = 0
            if len(groups) > nflag:
                Fp = [(groups[j][0], sum(wt for _, wt in groups[j][1])) for j in range(nflag)]
                Up = []
                for j in range(nflag, len(groups)):
                    mem = groups[j][2]
                    rep = mem[0][1]
                    Up.append((groups[j][0], rep))
                    for _, hd in mem[1:]:
                        followers.append((hd, rep))
                        new_f += 1
                work.append((up, Fp, Up, o, Sv, depth + 1))
                st.instances += 1
                st.upper_instances += 1
                child_total += len(Fp) + len(Up)
            acc = o
            for j in range(nflag):
                h, Fm, Um = groups[j]
                W = sum(wt for _, wt in Fm)
                oj = acc
                acc += W
                if not Um:
                    continue
                ui = min(range(len(Um)), key=lambda t_: Um[t_][0])
                assert Fm[0][0] != Um[ui][0]
                if Fm[0][0] < Um[ui][0]:
                    oj += Fm[0][1]
                    removed_f = Fm[0][0]
                    Fm = Fm[1:]
                else:
                    answer[Um[ui][1]] = oj
                    st.answered_in_split += 1
                    removed_f = None
                    Um = Um[:ui] + Um[ui + 1:]
                if not Um:
                    continue
                if not Fm:
                    for _, hd in Um:
                        answer[hd] = oj
                        st.answered_in_split += 1
                    continue
                Svj = None
                if check:
                    keep = {lf for lf, _ in Fm}
                    lo_v = (1 << (top(a) - bt)) - 1
                    Svj = [s for s in Sv if (((s >> bt) & lo_v) >> sh) == h and ((s >> bt) & lom) in keep]
                work.append((low, Fm, Um, oj, Svj, depth + 1))
                st.instances += 1
                st.lower_instances += 1
                child_total += len(Fm) + len(Um)
            if child_total + new_f > size:
                st.k1_ok = False
            assert child_total + new_f <= size, "K1 size"
            st.total_size += child_total
            st.followers += new_f
            live += child_total + new_f - size
            st.max_live = max(st.max_live, live)
            assert live <= X, "K(b) frontier"
        else:
            kind = node[5]
            if kind == 'sgl':
                st.single_instances += 1
                assert len(F) <= 2, "single leaf with more than two F-values"
                for u, hd in U:
                    answer[hd] = o + sum(wt for f, wt in F if f < u)
                live -= size
            else:
                batch.append((node, F, U, o))
    # ---------------- leaf batch (Lemma 4.3)
    if batch:
        B = len(batch)
        st.block_instances += B
        Zb = sum(len(F) + len(U) for _, F, U, _ in batch)
        assert Zb <= X
        idbits = max(1, (B - 1).bit_length())
        if not relaxed:
            assert B <= (1 << (lam - 1)), "leaf ids"
            idbits = lam - 1
        st.max_leaf_id_bits = max(st.max_leaf_id_bits, idbits)
        bchunk = -(-lam // 4)
        tables = {}
        info = []
        for (node, F, U, o) in batch:
            a, b = T.rng(node)
            assert b - a <= lam and b <= lam * lam
            bt = bottom(b)
            if a not in tables:
                rel = [P[j - 1] - bt for j in range(a + 1, b + 1)]
                tables[a] = (rel, Extractor(rel, bchunk))
                st.blocks_built += 1
                assert tables[a][1].nchunks <= 4
            rel, ex = tables[a]
            # R(F) subset of rel (Section 4)
            Fv = [f for f, _ in F]
            relset = set(rel)
            for f1, f2 in zip(Fv, Fv[1:]):
                assert msb(f1 ^ f2) in relset, "R(F) not in P_v"
            cF = [ex.code(f) for f in Fv]
            assert all(c1 < c2 for c1, c2 in zip(cF, cF[1:])), "D4' failed"
            assert all(ex.code(v) == proj(v, rel) for v in Fv[:3])
            info.append((ex, cF))
        keybits = idbits + lam + 2
        dig = max(1, lam // 2)
        # first sort: F tag 0, U tag 1
        recs = []
        for lid, (node, F, U, o) in enumerate(batch):
            ex, cF = info[lid]
            for idx, c in enumerate(cF):
                recs.append(((((lid << lam) | c) << 2) | 0, lid, 'F', idx))
            for idx, (u, hd) in enumerate(U):
                recs.append(((((lid << lam) | ex.code(u)) << 2) | 1, lid, 'U', idx))
        srt, ps = radix_sort(recs, keybits, dig)
        st.max_passes = max(st.max_passes, ps)
        yminus = [[None] * len(U) for (_, _, U, _) in batch]
        yplus = [[None] * len(U) for (_, _, U, _) in batch]
        last = None
        cur = -1
        for key, lid, typ, idx in srt:
            if lid != cur:
                cur, last = lid, None
            if typ == 'F':
                last = idx
            else:
                yminus[lid][idx] = last
        nxt = None
        cur = -1
        for key, lid, typ, idx in reversed(srt):
            if lid != cur:
                cur, nxt = lid, None
            if typ == 'F':
                nxt = idx
            else:
                yplus[lid][idx] = nxt
        recs2 = []
        strict = [[None] * len(U) for (_, _, U, _) in batch]
        for lid, (node, F, U, o) in enumerate(batch):
            ex, cF = info[lid]
            for idx, (u, hd) in enumerate(U):
                cands = [F[t_][0] for t_ in (yminus[lid][idx], yplus[lid][idx]) if t_ is not None]
                assert cands
                xs = min(u ^ y for y in cands)
                d = msb(xs)
                hcl = (u >> (d + 1)) << (d + 1)
                if (u >> d) & 1:
                    e = hcl + (1 << d) - 1
                    tag = 2
                    strict[lid][idx] = False
                else:
                    e = hcl + (1 << d)
                    tag = 0
                    strict[lid][idx] = True
                recs2.append(((((lid << lam) | ex.code(e)) << 2) | tag, lid, 'U', idx))
            for idx, c in enumerate(cF):
                recs2.append(((((lid << lam) | c) << 2) | 1, lid, 'F', idx))
        srt2, ps = radix_sort(recs2, keybits, dig)
        st.max_passes = max(st.max_passes, ps)
        cur = -1
        cntF = 0
        pw = None
        for key, lid, typ, idx in srt2:
            if lid != cur:
                cur, cntF = lid, 0
                pw = [0]
                for _, wt in batch[lid][1]:
                    pw.append(pw[-1] + wt)
            if typ == 'F':
                cntF += 1
            else:
                node, F, U, o = batch[lid]
                u, hd = U[idx]
                # independent check of D6' against bisect on F
                Fv = [f for f, _ in F]
                assert cntF == bisect.bisect_left(Fv, u), "D6' leaf count"
                answer[hd] = o + pw[cntF]
    for hd, rep in reversed(followers):
        answer[hd] = answer[rep]
    assert all(a_ is not None for a_ in answer)
    st.rho = rho
    st.P = P
    return answer


# ---------------------------------------------------------------- bounds
def k2_bound(X, rho, lam):
    """Lemma K2 for shape A: sum <= |X| (depth+1) <= |X| (2 + 2 log2(1 + rho/lam))."""
    if rho <= lam * lam:
        L = -(-rho // lam)
    else:
        L = rho
    dep = bal_depth(L)
    return X * (dep + 1), X * (2 + 2 * math.log2(1 + rho / lam))


def pi_values(Xs, P):
    """pi_x = |P cap [d_x, w)| with d_x = min over y != x of delta(x, y), for sorted distinct Xs."""
    out = {}
    Pd = sorted(P)
    for i, x in enumerate(Xs):
        cands = []
        if i > 0:
            cands.append(delta(x, Xs[i - 1]))
        if i + 1 < len(Xs):
            cands.append(delta(x, Xs[i + 1]))
        dx = min(cands)
        out[x] = len(Pd) - bisect.bisect_left(Pd, dx)
    return out


def k3_bound(Xs, P, lam):
    pis = pi_values(Xs, P)
    fine = sum(4 + 3 * math.log2(1 + pis[x] / lam) for x in Xs)
    coarse = 4 * sum(1 + math.log2(1 + pis[x] / lam) for x in Xs)
    return fine, coarse, pis
