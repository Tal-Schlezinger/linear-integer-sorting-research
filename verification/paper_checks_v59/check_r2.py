"""check_r2.py -- checks for the arguments added in revision 2 that are not covered elsewhere.

The extended proof of Corollary 8.8 (stop rule; finding A2referee-1) uses two facts about the
random choices of Section 2 to show that the expected work before a stop is O(N) also
conditionally on a stop:
 (A) a draw of a uniform integer in [0, z) by rejection from c = ceil(log2 z) random bits: the
     number K of trials and the accepted value V are independent, V is uniform on [0, z), and
     E[K] = 2^c / z < 2.  Checked exactly (enumeration of all bit sequences of up to 3 trials,
     and the closed form with fractions for up to 12 trials) for 2 <= z <= 16, and by the closed
     form for 2 <= z <= 4096.
 (B) the sample of step B1 = the first s items of a Fisher-Yates permutation whose i-th draw is
     uniform on [0, n-i): the s-subset is uniform, and it is a function of the accepted values
     only.  Checked by exact enumeration of all sequences of accepted values for n <= 7, all s,
     for the array in the order 0..n-1 (any other initial order maps the subsets of positions
     bijectively onto the subsets of items, so the subset of items is uniform as well).
     With (A), the trial counts, hence the time of the sampling, are independent of the sample.
(The other new checks of revision 2 are in check_propk.py (Part 4 and the steps of Lemma K3),
check_sorts.py (random bit lengths), check_numeric.py (item (8c)) and check_bprime_real.py
(the threshold test).)
Deterministic; exact arithmetic.
"""
import itertools
import math
import sys
import time
from fractions import Fraction

sys.dont_write_bytecode = True


def part_a():
    lines = []
    # exhaustive enumeration of the trials
    for z in range(2, 17):
        c = (z - 1).bit_length()
        joint = {}
        for k in (1, 2, 3):
            for seq in itertools.product(range(1 << c), repeat=k):
                if all(v >= z for v in seq[:-1]) and seq[-1] < z:
                    joint[(k, seq[-1])] = joint.get((k, seq[-1]), 0) + 1
            # every accepted value v < z occurs equally often among the sequences with K = k
            counts = [joint.get((k, v), 0) for v in range(z)]
            assert len(set(counts)) == 1 and counts[0] == ((1 << c) - z) ** (k - 1), (z, k, counts)
    # closed form P(K = k, V = v) = (1 - p)^(k-1) 2^(-c), p = z / 2^c
    worst = Fraction(0)
    for z in range(2, 4097):
        c = (z - 1).bit_length()
        p = Fraction(z, 1 << c)
        assert p > Fraction(1, 2) or z == 1
        tot = Fraction(0)
        for k in range(1, 13):
            pk = (1 - p) ** (k - 1) * Fraction(1, 1 << c)
            # P(V = v | K = k) = pk / (z pk) = 1/z, the same for every v
            assert pk * z == (1 - p) ** (k - 1) * p
            tot += pk * z
        assert tot <= 1
        worst = max(worst, 1 / p)
    assert worst < 2
    lines.append("(A) rejection draws: K and V independent, V uniform on [0,z): exhaustive for 2 <= z <= 16 and up to 3 trials; "
                 f"closed form for 2 <= z <= 4096 and up to 12 trials; max E[K] = 2^c/z = {float(worst):.4f} < 2")
    return lines


def part_b():
    lines = []
    cases = 0
    for n in range(1, 8):
        for s in range(0, n + 1):
            cnt = {}
            for vals in itertools.product(*[range(n - i) for i in range(s)]):
                a = list(range(n))
                for i, v in enumerate(vals):
                    j = i + v                       # uniform index in [i, n)
                    a[i], a[j] = a[j], a[i]
                key = frozenset(a[:s])
                cnt[key] = cnt.get(key, 0) + 1
            assert len(cnt) == math.comb(n, s), (n, s)
            assert set(cnt.values()) == {math.factorial(s)}, (n, s)
            cases += 1
    lines.append(f"(B) Fisher-Yates prefix: for all n <= 7 and 0 <= s <= n ({cases} cases) every s-subset arises from exactly "
                 "s! sequences of accepted values, so the sample is uniform and a function of the accepted values only")
    return lines


def main():
    t0 = time.time()
    lines = part_a() + part_b()
    lines.append(f"time {time.time() - t0:.1f} s")
    print("\n".join(lines))


if __name__ == "__main__":
    main()
