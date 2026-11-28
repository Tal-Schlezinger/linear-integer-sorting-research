#!/usr/bin/env python3
"""v51 validation: hashing recursions in small words.

New in v51:
  * HR51 = v50 HR-sort + KR small-width termination + a 'contraction' cut rule: try a few
    sample-quantile cuts, measure exactly how many keys finish at once (groups of size <= M0+1),
    accept if the continuing mass is <= 3/4 of the instance (geometric total cost).
  * contraction profile: for a key set and every prefix cut t, the fraction of keys that would
    finish immediately (Lemma 1 of the v51 note: groups = subtrees just below the cut).
  * families: F_h, D_h (preorder), ordered blocks, and 'noisy descent' tries whose branching
    positions decrease by random steps (the small-word candidate for a D_h-like hard family).
Reference implementation only: Python big integers; work counted as element visits.
"""
import csv
import math
import random
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
for sub in ("theory_v48", "theory_v49", "theory_v50"):
    sys.path.insert(0, str(ROOT.parent / sub))
from v48_validation import bootstrap_sort, delta, r_of  # noqa: E402
from v49_validation import build_F  # noqa: E402
from v50_validation import build_D  # noqa: E402

M0 = 8


# ---------------------------------------------------------------- families
def fam_block_ordered(h, beta, rng):
    w = beta * h
    cache = {}
    keys = []
    for leaf in range(1 << h):
        x = 0
        for j in range(h):
            k = (j, leaf >> (h - j))
            if k not in cache:
                base = w - (j + 1) * beta
                p = base + rng.randrange(beta)
                cache[k] = (p, (rng.getrandbits(beta) << base) & ~(1 << p))
            p, fill = cache[k]
            x |= fill
            if (leaf >> (h - 1 - j)) & 1:
                x |= 1 << p
        keys.append(x)
    return keys, w


def fam_noisy_descent(h, s, rng):
    """Complete trie of depth h. Root branches at w-1; every child branches step positions lower,
    step uniform in [1, 2s-1] (mean s), w = 2*s*h. Bits strictly between a node's position and its
    child's position are a random label of the child, so the Patricia trie is exactly this one."""
    w = 2 * s * h
    keys = []
    # build node table recursively: node id = (depth, path prefix)
    pos = {(0, 0): w - 1}
    label = {}
    for j in range(1, h + 1):
        for pref in range(1 << j):
            parent = pos[(j - 1, pref >> 1)]
            if j < h:
                pos[(j, pref)] = parent - rng.randint(1, 2 * s - 1)
            child_pos = pos.get((j, pref), -1)
            gap = parent - child_pos - 1  # bits strictly between
            label[(j, pref)] = (rng.getrandbits(gap) << (child_pos + 1)) if gap > 0 else 0
    for leaf in range(1 << h):
        x = 0
        for j in range(h):
            pref = leaf >> (h - j)
            bit = (leaf >> (h - 1 - j)) & 1
            if bit:
                x |= 1 << pos[(j, pref)]
            x |= label[(j + 1, (pref << 1) | bit)]
        keys.append(x)
    return keys, w


def band_range(k, Q):
    """Positions needed by a hierarchical shifted-band subtree of k levels."""
    if k <= 2:
        return k
    k1, k2 = k // 2, k - k // 2
    return k1 + (Q + 1) * band_range(k2, Q)


def fam_shifted_bands(h, Q, rng):
    """Hierarchical shifted bands. A subtree of k levels whose highest position is P:
    its top k1 = k//2 levels branch at P, P-1, ..., P-k1+1 (one position per level), and each of
    its 2^k1 sub-subtrees (k - k1 levels) is placed at an independent random height inside the
    remaining range, which is Q+1 times the sub-subtree's own range. Recursively. Small k: plain band.
    Every key's bits are only its turn bits, so the Patricia trie is exactly this structure."""
    w = band_range(h, Q)

    def build(k, P):
        if k <= 2:
            return [sum(((i >> (k - 1 - j)) & 1) << (P - j) for j in range(k)) for i in range(1 << k)]
        k1, k2 = k // 2, k - k // 2
        sub = band_range(k2, Q)
        lo_top, hi_top = sub - 1, P - k1  # sub-subtree highest position range
        out = []
        for top in range(1 << k1):
            topbits = sum(((top >> (k1 - 1 - j)) & 1) << (P - j) for j in range(k1))
            Pu = rng.randint(lo_top, hi_top)
            out.extend(topbits | y for y in build(k2, Pu))
        return out

    keys = build(h, w - 1)
    assert keys == sorted(keys) and len(set(keys)) == len(keys)
    return keys, w


# ---------------------------------------------------------------- contraction profile (Lemma 1)
def contraction_at(vals, t):
    g = {}
    for x in vals:
        k = x >> t
        g[k] = g.get(k, 0) + 1
    m = len(vals)
    dying = sum(c - 1 for c in g.values() if 2 <= c <= M0 + 1)
    cont = (len(g) if len(g) > M0 else 0) + sum(c - 1 for c in g.values() if c - 1 > M0)
    return dying / m, cont / m, len(g)


def best_contraction(vals):
    M = 0
    for x in vals:
        M |= x ^ vals[0]
    lo, hi = (M & -M).bit_length() - 1, M.bit_length()
    best = (0.0, 1.0, 0, None)
    for t in range(lo + 1, hi + 1):
        d, c, K = contraction_at(vals, t)
        if c < best[1]:
            best = (d, c, K, t)
    return best


# ---------------------------------------------------------------- HR51
class Stats:
    def __init__(self):
        self.mass = 0
        self.levels = set()
        self.contractions = 0
        self.data_cuts = 0
        self.blind_cuts = 0
        self.v48 = 0
        self.batch = 0


def hr51(A, use_contraction=True, use_data=True, use_v48=True, c=3, rng=None):
    rng = rng or random.Random(0)
    st = Stats()
    vals = sorted(set(A)) if False else list(set(A))
    bw = math.log2(max(2, len(vals)))
    out = _hr51(vals, 0, st, rng, bw, use_contraction, use_data, use_v48, c) if len(vals) > 1 else vals
    cnt = {}
    for x in A:
        cnt[x] = cnt.get(x, 0) + 1
    res = []
    for v in out:
        res.extend([v] * cnt[v])
    return res, st


def _split(vals, t):
    g = {}
    for x in vals:
        g.setdefault(x >> t, []).append(x & ((1 << t) - 1))
    return g


def _hr51(vals, depth, st, rng, bw, use_contraction, use_data, use_v48, c):
    m = len(vals)
    st.mass += m
    st.levels.add(depth)
    if m <= M0:
        return sorted(vals)
    x0 = vals[0]
    M = 0
    for x in vals:
        M |= x ^ x0
    lo, hi = (M & -M).bit_length() - 1, M.bit_length()
    if hi - lo <= bw:  # KR small-width termination (batched radix)
        st.batch += 1
        return sorted(vals)
    if use_v48:
        out, s48 = bootstrap_sort(vals, kappa=int(c * math.ceil(math.log2(m))), rng=random.Random(rng.random()))
        if not s48["aborted"]:
            st.v48 += 1
            return out
    t = groups = None
    s = min(m, math.ceil(m ** (2 / 3)))
    S = sorted(rng.sample(vals, s))
    ds = sorted((delta(a, b) for a, b in zip(S, S[1:])), reverse=True)
    if use_contraction and ds:
        best = None
        for q in (0.5, 0.75, 0.875, 0.25):  # quantile cuts of the sample's adjacent deltas
            tc = ds[min(len(ds) - 1, int(q * len(ds)))]
            if not (lo < tc < hi):
                continue
            g = _split(vals, tc)
            cont = (len(g) if len(g) > M0 else 0) + sum(len(v) - 1 for v in g.values() if len(v) - 1 > M0)
            if best is None or cont < best[0]:
                best = (cont, tc, g)
        if best is not None and best[0] <= 0.75 * m:
            _, t, groups = best
            st.contractions += 1
    if t is None and use_data:
        target = math.isqrt(m - 1) + 1
        if len(ds) >= target - 1 and target >= 2:
            tc = ds[target - 2]
            if lo < tc < hi:
                g = _split(vals, tc)
                cap = m ** 0.75
                if len(g) <= cap and max(len(v) for v in g.values()) <= cap:
                    t, groups = tc, g
                    st.data_cuts += 1
    if t is None:
        t = (lo + hi + 1) // 2
        groups = _split(vals, t)
        st.blind_cuts += 1
    prefixes = list(groups)
    sp = _hr51(prefixes, depth + 1, st, rng, bw, use_contraction, use_data, use_v48, c) if len(prefixes) > 1 else prefixes
    out = []
    for p in sp:
        lows = groups[p]
        mn = min(lows)
        rest = [y for y in lows if y != mn]
        srt = _hr51(rest, depth + 1, st, rng, bw, use_contraction, use_data, use_v48, c) if len(rest) > 1 else rest
        base = p << t
        out.append(base | mn)
        out.extend(base | y for y in srt)
    return out


def main():
    rng = random.Random(51)
    # correctness
    checks = 0
    for n in list(range(0, 150, 11)) + [600]:
        for wb in (8, 64, 200):
            A = [rng.getrandbits(wb) for _ in range(n)]
            for flags in ((True, True, True), (True, False, False), (False, False, False)):
                out, _ = hr51(A, *flags, rng=random.Random(n))
                assert out == sorted(A)
                checks += 1
    print("correctness checks:", checks, "OK")

    rows = []
    for h in (10, 12, 14):
        fams = [] if h == 14 else [("F_h", build_F(h)[0], (1 << h) - 1),
                ("D_h", build_D(h), (1 << h) - 1)]
        fams += [("block_ordered beta=h", *fam_block_ordered(h, h, rng)),
                ("noisy_descent s=4", *fam_noisy_descent(h, 4, rng)),
                ("noisy_descent s=h/2", *fam_noisy_descent(h, h // 2, rng)),
                ("shifted_bands Q=2", *fam_shifted_bands(h, 2, rng)),
                ("shifted_bands Q=4", *fam_shifted_bands(h, 4, rng))]
        for name, A, w in fams:
            n = len(A)
            assert len(set(A)) == n
            if w <= 1024:
                dying, cont, K, tbest = best_contraction(A)
            else:  # w = n: scan only the cuts at multiples of w/64 (exhaustive scan too slow in Python)
                cands = sorted({max(1, (w * k) // 64) for k in range(1, 65)})
                dying, cont = min(((d, c_) for d, c_, _ in (contraction_at(A, t) for t in cands)), key=lambda z: z[1])
            row = dict(family=name, h=h, n=n, w=w, r=r_of(A), log2_w_over_log2n=round(math.log2(w / h), 2),
                       best_cut_dying=round(dying, 3), best_cut_continuing=round(cont, 3))
            for label, flags in (("hr51", (True, True, True)), ("hr50", (False, True, True)),
                                 ("kr_only", (False, False, False))):
                out, st = hr51(A, *flags, rng=random.Random(h))
                assert out == sorted(A)
                row[f"{label}_mass"] = round(st.mass / n, 2)
                row[f"{label}_levels"] = len(st.levels)
                if label == "hr51":
                    row["hr51_contractions"] = st.contractions
            rows.append(row)
            print(row)
    with (ROOT / "v51_results.csv").open("w", newline="") as f:
        wr = csv.DictWriter(f, fieldnames=list(rows[0]))
        wr.writeheader()
        wr.writerows(rows)


if __name__ == "__main__":
    main()
