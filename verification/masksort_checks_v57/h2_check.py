"""EXTRA (not part of the algorithm): exact check of Lemma H1 and Lemma H2 of SPEC.md for small words.

beta_tau(x) = floor(a x / 2^(w+tau)), a in [2^(w-1), 2^w), tau >= -1.

H1: (a) monotone, nested, beta_(-1) injective; (b) equal classes => |x-x'| < 2^(tau+1); any 2^tau
    consecutive integers (tau >= 0) meet at most two classes.  Checked for EVERY multiplier.
H2: for EVERY pair x < x', EVERY tau in [-1, w-1] and EVERY ell in [1, w+1] the exact probability
    over ALL multipliers of  [beta_tau(x) != beta_tau(x') and beta_tau(x) = beta_tau(x') mod 2^ell]
    is computed.  Reported: max over pairs of Pr * 2^ell  (SPEC claim: <= 16 for 3 <= ell <= w-1),
    and whether the finer statement of the SPEC holds for every pair:
        Pr <= ((D/2+2)/2^ell + 1)(4/D + 2^(1-w)),  D = (x'-x)/2^tau,  and Pr = 0 unless D > 2^ell - 1.
"""
import sys
import time

import numpy as np


def check_h1(w):
    X = np.arange(1 << w, dtype=np.int64)
    for a in range(1 << (w - 1), 1 << w):
        prod = a * X
        bm1 = prod >> (w - 1)
        assert np.all(np.diff(bm1) >= 1), "beta_(-1) not injective"
        assert bm1[-1] < (1 << (w + 1))
        prev = bm1
        for tau in range(0, w + 1):
            b = prod >> (w + tau)
            assert np.all(np.diff(b) >= 0)
            assert np.array_equal(b, prev >> 1)                      # nested: beta_tau = floor(beta_(tau-1) / 2)
            prev = b
            starts = np.flatnonzero(np.diff(b)) + 1
            bounds = np.concatenate(([0], starts, [1 << w]))
            lens = np.diff(bounds)
            assert lens.max() <= (1 << (tau + 1)), "a class longer than 2^(tau+1)"     # => |x-x'| < 2^(tau+1)
            if tau < w:
                # any 2^tau consecutive integers meet at most two classes
                win = 1 << tau
                if win <= (1 << w):
                    d = b[win - 1:] - b[:(1 << w) - win + 1]
                    assert d.max() <= 1
    return True


def exact_h2(w, tau):
    """returns dict ell -> (max Pr*2^ell, argmax (x, d), finer bound ok, zero-claim ok)"""
    n = 1 << w
    X = np.arange(n, dtype=np.int64)
    ells = list(range(1, w + 2))
    cnt = {ell: np.zeros((n, n), dtype=np.int32) for ell in ells}
    for a in range(1 << (w - 1), 1 << w):
        b = (a * X) >> (w + tau)
        diff = b[None, :] - b[:, None]                 # diff[x, x'] = b(x') - b(x)
        pos = diff > 0
        for ell in ells:
            cnt[ell] += (pos & ((diff & ((1 << ell) - 1)) == 0))
    nA = 1 << (w - 1)
    idx = np.arange(n)
    dd = idx[None, :] - idx[:, None]
    upper = dd > 0
    D = dd.astype(np.float64) * (2.0 ** (-tau))
    out = {}
    for ell in ells:
        pr = cnt[ell] / nA
        prm = np.where(upper, pr, -1.0)
        i, j = np.unravel_index(np.argmax(prm), prm.shape)
        mx = float(prm[i, j]) * (1 << ell)
        with np.errstate(divide="ignore", invalid="ignore"):
            bnd = np.where(D > (1 << ell) - 1, ((D / 2 + 2) / (1 << ell) + 1) * (4 / np.maximum(D, 1e-300) + 2.0 ** (1 - w)), 0.0)
        finer_ok = bool(np.all(pr[upper] <= bnd[upper] + 1e-12))
        zero_ok = bool(np.all(pr[upper & (D <= (1 << ell) - 1)] == 0))
        out[ell] = (mx, (int(i), int(j - i)), finer_ok, zero_ok)
    return out


def main():
    ws = [int(a) for a in sys.argv[1:] if a.isdigit()] or [4, 5, 6, 7, 8]
    t0 = time.time()
    for w in ws:
        print(f"H1 for every multiplier, w={w}: {check_h1(w)}", flush=True)
    worst_claim = 0.0
    for w in ws:
        print(f"\nH2 exact, w={w}: max over ALL pairs of Pr*2^ell  (rows tau, columns ell = 1..{w + 1}; "
              f"'!' = finer bound violated for some pair, '#' = nonzero although D <= 2^ell - 1)")
        print("   tau  " + " ".join(f"{ell:7d}" for ell in range(1, w + 2)))
        for tau in range(-1, w):
            res = exact_h2(w, tau)
            cells = []
            for ell in range(1, w + 2):
                mx, arg, fo, zo = res[ell]
                mark = ("" if fo else "!") + ("" if zo else "#")
                cells.append(f"{mx:6.3f}{mark:1s}")
                if 3 <= ell <= w - 1:
                    worst_claim = max(worst_claim, mx)
                    assert mx <= 16.0, ("H2 VIOLATED", w, tau, ell, mx, arg)
            print(f"   {tau:3d}  " + " ".join(cells), flush=True)
    print(f"\nworst Pr*2^ell over all w, tau and 3 <= ell <= w-1: {worst_claim:.4f}  (SPEC claims <= 16)  "
          f"[{time.time() - t0:.0f}s]")


if __name__ == "__main__":
    main()
