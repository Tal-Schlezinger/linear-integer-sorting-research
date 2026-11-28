#!/usr/bin/env python3
"""v50 validation: hashing + r recursion ("HR-sort").

Recursive prefix hashing (Kirkpatrick-Reisch style, with the min trick so every recursion
level holds at most n keys) that
  * stops in any instance that v48 can finish (r(I) <= c log2 m),
  * tries a data-driven cut chosen from a sample (target ~ sqrt(m) distinct prefixes) and
    accepts it only if the exact prefix count and largest group are <= m^(3/4),
  * otherwise halves the instance's varying bit range (always valid; guarantees progress).
Reference implementation: Python big integers, work counted as element visits; timings meaningless.
Outputs v50_results.csv next to this file.
"""
import csv
import math
import random
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT.parent / "theory_v48"))
sys.path.insert(0, str(ROOT.parent / "theory_v49"))
from v48_validation import bootstrap_sort, delta, r_of, fam_recursive  # noqa: E402
from v49_validation import build_F  # noqa: E402

M0 = 64  # base-case size (comparison sort)


class Stats:
    def __init__(self):
        self.work = 0.0
        self.level_mass = {}
        self.v48_success = 0
        self.data_cuts = 0
        self.blind_cuts = 0

    def visit(self, depth, m):
        self.level_mass[depth] = self.level_mass.get(depth, 0) + m


def hr_sort(A, c=3, use_data_cut=True, use_v48=True, rng=None, st=None, batch_bits=None):
    """batch_bits: if set (v51), any instance whose varying range is <= batch_bits*log2(n) bits
    is terminal (finished by one batched radix sort per level, O(size) amortised). Default off = v50."""
    rng = rng or random.Random(0)
    st = st or Stats()
    counts = {}
    for x in A:
        counts[x] = counts.get(x, 0) + 1
    st.work += len(A)
    vals = list(counts)
    bw = None if batch_bits is None else batch_bits * math.log2(max(2, len(vals)))
    out = _hr(vals, 0, c, use_data_cut, use_v48, rng, st, bw) if len(vals) > 1 else vals
    res = []
    for v in out:
        res.extend([v] * counts[v])
    return res, st


def _hr(vals, depth, c, use_data_cut, use_v48, rng, st, bw=None):
    m = len(vals)
    st.visit(depth, m)
    if m <= M0:
        st.work += m * math.log2(m + 1)
        return sorted(vals)
    x0 = vals[0]
    M = 0
    for x in vals:
        M |= x ^ x0
    st.work += m
    lo = (M & -M).bit_length() - 1
    hi = M.bit_length()
    if bw is not None and hi - lo <= bw:
        st.work += m  # batched radix sort with all other narrow instances (v51)
        st.batch_terms = getattr(st, 'batch_terms', 0) + 1
        return sorted(vals)
    # 1. stopping rule: v48 with kappa = c log2 m (abort is detected after O(m) work)
    if use_v48:
        kappa = int(c * math.ceil(math.log2(m)))
        out, s48 = bootstrap_sort(vals, kappa=kappa, rng=random.Random(rng.random()))
        st.work += m
        if not s48["aborted"]:
            st.v48_success += 1
            st.work += s48["total_proxy_over_n"] * m
            return out
    t = None
    groups = None
    # 2. data-driven cut: sample ~ m^(2/3) keys, aim for ~ sqrt(m) distinct prefixes, verify exactly
    if use_data_cut:
        s = min(m, math.ceil(m ** (2 / 3)))
        S = sorted(rng.sample(vals, s))
        st.work += s * math.log2(s + 1)
        ds = sorted((delta(a, b) for a, b in zip(S, S[1:])), reverse=True)
        target = math.isqrt(m - 1) + 1
        if len(ds) >= target - 1 and target >= 2:
            tc = ds[target - 2]  # K_S(tc) = 1 + #{delta >= tc} >= target
            if lo < tc < hi:
                g = {}
                for x in vals:
                    g.setdefault(x >> tc, []).append(x & ((1 << tc) - 1))
                st.work += m
                cap = m ** 0.75
                if len(g) <= cap and max(len(v) for v in g.values()) <= cap:
                    t, groups = tc, g
                    st.data_cuts += 1
    # 3. fallback: halve the varying range [lo, hi)
    if t is None:
        t = (lo + hi + 1) // 2
        groups = {}
        for x in vals:
            groups.setdefault(x >> t, []).append(x & ((1 << t) - 1))
        st.work += m
        st.blind_cuts += 1
    # Kirkpatrick-Reisch min trick: each group's minimum low part stays out of the low recursion
    prefixes = list(groups)
    sp = _hr(prefixes, depth + 1, c, use_data_cut, use_v48, rng, st, bw) if len(prefixes) > 1 else prefixes
    out = []
    for p in sp:
        lows = groups[p]
        mn = min(lows)
        rest = [y for y in lows if y != mn]
        st.work += len(lows)
        srt = _hr(rest, depth + 1, c, use_data_cut, use_v48, rng, st, bw) if len(rest) > 1 else rest
        base = p << t
        out.append(base | mn)
        out.extend(base | y for y in srt)
    return out


# ---------------------------------------------------------------- families
def fam_regions(n, k, rng, w=256, extra=2):
    """k ordered regions (label in the top bits); each region varies on its own scattered positions."""
    lab_bits = max(1, (k - 1).bit_length())
    size = n // k
    b = max(1, (size - 1).bit_length()) + extra
    out = []
    for g in range(k):
        pos = rng.sample(range(w - lab_bits - 8), b)
        base = (g << (w - lab_bits))
        seen = set()
        while len(seen) < size:
            v = base
            for p in pos:
                if rng.random() < 0.5:
                    v |= 1 << p
            seen.add(v)
        out.extend(seen)
    return out


def fam_random_block(h, w, rng):
    """Depth-h trie; node at depth j branches at a random position of block j (w/h positions);
    each node also fixes a random fill of its block, so q = w as well."""
    blk = w // h
    out = []
    cache = {}

    def node(prefix, j):  # prefix = path bits so far (as int) at depth j
        key = (j, prefix)
        if key not in cache:
            base = w - (j + 1) * blk
            p = base + rng.randrange(blk)
            fill = rng.getrandbits(blk) << base
            cache[key] = (p, fill & ~(1 << p))
        return cache[key]

    for leaf in range(1 << h):
        x = 0
        for j in range(h):
            prefix = leaf >> (h - j)
            p, fill = node(prefix, j)
            x |= fill
            if (leaf >> (h - 1 - j)) & 1:
                x |= 1 << p
        out.append(x)
    return out


def build_D(h):
    """Like F_h but internal nodes numbered in DFS PREORDER (root 0); node k branches at
    position w-1-k, w = 2^h - 1. Positions still decrease along every path."""
    n = 1 << h
    w = n - 1
    keys = []
    for leaf in range(n):
        x, idx = 0, 0
        for j in range(h):
            bit = (leaf >> (h - 1 - j)) & 1
            if bit:
                x |= 1 << (w - 1 - idx)
                idx += 1 + ((1 << (h - j - 1)) - 1)  # skip the left subtree's internal nodes
            else:
                idx += 1
        keys.append(x)
    assert keys == sorted(keys)
    return keys


def families(rng):
    fams = []
    for h in (8, 10, 12):
        n = 1 << h
        keys, _ = build_F(h)
        fams.append((f"F_h(h={h})", keys))
    fams.append(("F_h(h=13)", build_F(13)[0]))
    n = 1 << 12
    fams.append(("uniform_256", [rng.getrandbits(256) for _ in range(n)]))
    fams.append(("regions_sqrt (64x64)", fam_regions(n, 64, rng)))
    fams.append(("regions_cuberoot (16x256)", fam_regions(n, 16, rng)))
    fams.append(("random_block h=12 w=42 (=h^1.5)", fam_random_block(12, 42, rng)))
    fams.append(("random_block h=12 w=144 (=h^2)", fam_random_block(12, 144, rng)))
    fams.append(("recursive_subtree (v48)", fam_recursive(n, 4 * n, rng)))
    return fams


def scaling(rng):
    """Mass per level (sum of instance sizes / n) for growing n, base case M0 = 8."""
    global M0
    old, M0 = M0, 8
    rows = []
    for h in (10, 12, 14):
        n = 1 << h
        fams = [("F_h", build_F(h)[0]),
                ("D_h (preorder)", build_D(h)),
                ("recursive_subtree w=n", fam_recursive(n, n, rng)),
                ("random_block w=h^2", fam_random_block(h, h * h, rng)),
                ("random_block w=h^1.5", fam_random_block(h, int(h ** 1.5), rng)),
                ("regions sqrt", fam_regions(n, 1 << (h // 2), rng))]
        for name, A in fams:
            nn = len(set(A))
            row = dict(family=name, h=h, n=nn, r=r_of(A))
            for label, dc, v48 in (("data", True, True), ("blind", False, True), ("kr_only", False, False)):
                out, st = hr_sort(A, use_data_cut=dc, use_v48=v48, rng=random.Random(h))
                assert out == sorted(A)
                row[f"{label}_mass"] = round(sum(st.level_mass.values()) / nn, 2)
                row[f"{label}_levels"] = len(st.level_mass)
            rows.append(row)
            print(row)
    M0 = old
    return rows


def main():
    rng = random.Random(50)
    srows = scaling(random.Random(51))
    with (ROOT / "v50_scaling.csv").open("w", newline="") as f:
        wr = csv.DictWriter(f, fieldnames=list(srows[0]))
        wr.writeheader()
        wr.writerows(srows)
    # correctness on small/medium arrays, all three variants
    checks = 0
    for n in list(range(0, 200, 13)) + [500, 1500]:
        for wb in (8, 64, 300):
            A = [rng.getrandbits(wb) for _ in range(n)]
            for dc, v48 in ((True, True), (False, True), (True, False)):
                out, _ = hr_sort(A, use_data_cut=dc, use_v48=v48, rng=random.Random(n))
                assert out == sorted(A)
                checks += 1
    print("correctness checks:", checks, "OK")

    rows = []
    for name, A in families(rng):
        n = len(set(A))
        lg = math.log2(n)
        res = {}
        for label, dc in (("data", True), ("blind", False)):
            out, st = hr_sort(A, use_data_cut=dc, rng=random.Random(7))
            assert out == sorted(A)
            res[label] = st
        sd, sb = res["data"], res["blind"]
        row = dict(family=name, n=n, r=r_of(A),
                   data_levels=len(sd.level_mass), data_mass_over_n=round(sum(sd.level_mass.values()) / n, 2),
                   data_work_over_n=round(sd.work / n, 1), data_cuts=sd.data_cuts, blind_cuts_in_data=sd.blind_cuts,
                   v48_stops=sd.v48_success,
                   blind_levels=len(sb.level_mass), blind_mass_over_n=round(sum(sb.level_mass.values()) / n, 2),
                   blind_work_over_n=round(sb.work / n, 1),
                   log2n=round(lg, 1), log2log2n=round(math.log2(lg), 2))
        rows.append(row)
        print(row)
    with (ROOT / "v50_results.csv").open("w", newline="") as f:
        wr = csv.DictWriter(f, fieldnames=list(rows[0]))
        wr.writeheader()
        wr.writerows(rows)


if __name__ == "__main__":
    main()
