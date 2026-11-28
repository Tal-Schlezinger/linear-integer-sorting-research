# Independent check of Lemmas H1 and H2 of masksort.tex (v57), written from the statements only.
# For each word size w, every multiplier a in [2^(w-1), 2^w), every pair of words x < x',
# every tau in [-1, w] and every ell in [3, w+2]:
#   H1(a)  beta_tau non-decreasing; beta_(-1) strictly increasing and < 2^(w+1)
#   H1(b)  beta_tau(x) = beta_tau(x')  implies  x' - x < 2^(tau+1)
#   H1(c1) tau >= 0 and x' - x < 2^tau  implies  beta_tau(x') - beta_tau(x) <= 1
#   H2     #multipliers with [beta differ, congruent mod 2^ell] <= 8 * 2^-ell * 2^(w-1)
#          and the event is impossible if x' - x <= (2^ell - 1) * 2^tau
import sys, time
import numpy as np

def check(w):
    n = 1 << w
    xs = np.arange(n, dtype=np.int64)
    diff = xs[None, :] - xs[:, None]          # x' - x, for column x' and row x
    upper = diff > 0
    worst = 0.0
    worst_at = None
    for tau in range(-1, w + 1):
        counts = {ell: np.zeros((n, n), dtype=np.int32) for ell in range(3, w + 3)}
        for a in range(1 << (w - 1), 1 << w):
            b = (a * xs) >> (w + tau)
            assert np.all(np.diff(b) >= 0)
            if tau == -1:
                assert np.all(np.diff(b) >= 1) and b[-1] < (1 << (w + 1))
            d = b[None, :] - b[:, None]
            same = (d == 0) & upper
            assert not np.any(same & (diff >= (1 << (tau + 1)))), ('H1b', w, tau, a)
            if tau >= 0:
                assert not np.any(upper & (diff < (1 << tau)) & (d > 1)), ('H1c1', w, tau, a)
            pos = (d > 0) & upper
            for ell in range(3, w + 3):
                ev = pos & ((d & ((1 << ell) - 1)) == 0)
                counts[ell] += ev
        for ell in range(3, w + 3):
            c = counts[ell]
            pr = c.max() / float(1 << (w - 1))
            val = pr * (1 << ell)
            assert val <= 8.0, ('H2', w, tau, ell, val)
            if tau >= 0:
                lim = ((1 << ell) - 1) << tau
                assert not np.any((c > 0) & (diff <= lim)), ('H2 last claim', w, tau, ell)
            else:
                # (2^ell - 1) * 2^-1: condition 2 * diff <= 2^ell - 1
                assert not np.any((c > 0) & (2 * diff <= (1 << ell) - 1)), ('H2 last claim', w, tau, ell)
            if val > worst:
                worst, worst_at = val, (tau, ell)
    return worst, worst_at

if __name__ == '__main__':
    wmax = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    for w in range(3, wmax + 1):
        t0 = time.time()
        worst, at = check(w)
        print('w=%d  max Pr*2^ell = %.3f at (tau, ell) = %s   [%.1fs]' % (w, worst, at, time.time() - t0))
        sys.stdout.flush()
    print('all assertions passed')
