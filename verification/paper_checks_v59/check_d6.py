"""check_d6.py -- machine check of Lemma 4.1 (Lemma D6 for every P containing R(F)).

For a non-empty set F of words, a set P of positions with R(F) subset of P, and x not in F,
the procedure of Lemma D6 with codes pi_P must return rank_F(x); moreover d = min_f delta(x, f)
and e agrees with x on all bits above d.

Part 1: exhaustive for w = 1..4: every non-empty F, every x not in F, every P with
        R(F) subset of P subset of [0, w).
Part 2: w = 5: every F with |F| <= 4, all x not in F, all P containing R(F); plus 4000 random F
        (sizes 4..32) with all x not in F and up to 8 random supersets P.
Part 3: random w in {8, 16, 32, 64, 128}: random F (various shapes), queries (random words,
        one-bit neighbours of members, words between members), random supersets P.
Deterministic (fixed seeds).
"""
import bisect
import itertools
import random
import sys
import time

sys.dont_write_bytecode = True


def msb(z):
    return z.bit_length() - 1


def R_of(sorted_F):
    return {msb(a ^ b) for a, b in zip(sorted_F, sorted_F[1:])}


def proj(v, Pdesc):
    c = 0
    for p in Pdesc:
        c = (c << 1) | ((v >> p) & 1)
    return c


def d6_rank(x, F, codes, Pdesc):
    """Lemma D6 steps 1-3 with codes pi_P; F sorted, codes = [pi_P(f)] (strictly increasing)."""
    c = proj(x, Pdesc)
    j = bisect.bisect_right(codes, c)          # number of codes <= c
    cands = []
    if j >= 1:
        cands.append(F[j - 1])                 # y^-
    if j < len(F):
        cands.append(F[j])                     # y^+
    assert cands, "neither y- nor y+ exists"
    d = min(msb(x ^ y) for y in cands)
    dstar = min(msb(x ^ f) for f in F)
    assert d == dstar, "d != min delta"
    h = (x >> (d + 1)) << (d + 1)
    if (x >> d) & 1:
        e = h + (1 << d) - 1
        assert (e >> (d + 1)) == (x >> (d + 1))
        return bisect.bisect_right(codes, proj(e, Pdesc))
    e = h + (1 << d)
    assert (e >> (d + 1)) == (x >> (d + 1))
    return bisect.bisect_left(codes, proj(e, Pdesc))


def check_case(F, P, xs):
    Pdesc = sorted(P, reverse=True)
    codes = [proj(f, Pdesc) for f in F]
    assert all(a < b for a, b in zip(codes, codes[1:])), "pi_P not increasing (Lemma D4)"
    n = 0
    for x in xs:
        assert d6_rank(x, F, codes, Pdesc) == bisect.bisect_left(F, x)
        n += 1
    return n


def supersets(R, w):
    free = [p for p in range(w) if p not in R]
    for k in range(len(free) + 1):
        for extra in itertools.combinations(free, k):
            yield set(R) | set(extra)


def main():
    out = []
    t0 = time.time()
    # Part 1
    tot_pairs = tot_ranks = 0
    for w in range(1, 5):
        U = 1 << w
        pairs = ranks = 0
        for mask in range(1, 1 << U):
            F = [v for v in range(U) if (mask >> v) & 1]
            xs = [v for v in range(U) if not (mask >> v) & 1]
            R = R_of(F)
            for P in supersets(R, w):
                pairs += 1
                ranks += check_case(F, P, xs)
        out.append(f"Part 1, w={w}: {pairs} pairs (F,P), {ranks} ranks, all correct")
        tot_pairs += pairs
        tot_ranks += ranks
    out.append(f"Part 1 total: {tot_pairs} pairs, {tot_ranks} ranks")
    # Part 2
    w = 5
    U = 1 << w
    pairs = ranks = 0
    for size in (1, 2, 3, 4):
        for F in itertools.combinations(range(U), size):
            F = list(F)
            Fs = set(F)
            xs = [v for v in range(U) if v not in Fs]
            for P in supersets(R_of(F), w):
                pairs += 1
                ranks += check_case(F, P, xs)
    rng = random.Random(5)
    for _ in range(4000):
        size = rng.randint(4, 32)
        F = sorted(rng.sample(range(U), size))
        Fs = set(F)
        xs = [v for v in range(U) if v not in Fs]
        R = R_of(F)
        allsup = list(supersets(R, w))
        chosen = allsup if len(allsup) <= 8 else rng.sample(allsup, 8)
        for P in chosen:
            pairs += 1
            ranks += check_case(F, P, xs)
    out.append(f"Part 2, w=5: {pairs} pairs (F,P), {ranks} ranks, all correct")
    # Part 3
    rng = random.Random(6)
    pairs = ranks = 0
    for trial in range(6000):
        w = rng.choice([8, 16, 32, 64, 128])
        size = rng.randint(1, 40)
        mode = trial % 3
        Fs = set()
        while len(Fs) < size:
            if mode == 0:
                Fs.add(rng.getrandbits(w))
            elif mode == 1:   # few varying positions
                pos = rng.sample(range(w), min(w, 6))
                v = rng.getrandbits(w) & ~sum(1 << p for p in pos)
                base = v
                for p in pos:
                    if rng.random() < 0.5:
                        base |= 1 << p
                Fs.add(base)
            else:              # clustered
                c = rng.getrandbits(w)
                Fs.add(c ^ rng.getrandbits(rng.randint(1, max(1, w // 4))))
        F = sorted(Fs)
        R = R_of(F)
        P = set(R)
        for _ in range(rng.randint(0, w // 2)):
            P.add(rng.randrange(w))
        xs = set()
        for _ in range(20):
            xs.add(rng.getrandbits(w))
        for f in F[:10]:
            xs.add(f ^ (1 << rng.randrange(w)))
        for a, b in zip(F, F[1:]):
            if b - a > 1:
                xs.add(rng.randint(a + 1, b - 1))
        xs = [x for x in xs if x not in Fs]
        pairs += 1
        ranks += check_case(F, P, xs)
    out.append(f"Part 3, random w in {{8,16,32,64,128}}: {pairs} pairs (F,P), {ranks} ranks, all correct")
    out.append(f"time {time.time() - t0:.1f} s")
    print("\n".join(out))


if __name__ == "__main__":
    main()
