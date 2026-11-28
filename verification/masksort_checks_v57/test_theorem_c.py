"""Theorem C: the rank step (Lemma 6 with two MASKSORTs and one msb) and the doubling algorithm,
checked against brute force.

Part 1  rank step, exhaustive: w = 4, EVERY non-empty S of {0..15}, N = all words not in S;
        (a) SPEC parameters, (b) overrides n0=2, T=1, g=2, m=3, ell=99, b=d=1 (forces the rounds).
Part 2  rank step, random: w in {8, 16, 64, 200}; queries = random words, one-bit neighbours of
        sample keys, s+1 and s-1, with repetitions; SPEC parameters and two override settings.
Part 3  full doubling sort on every project family (h = 8, 10, 12) and on small arrays with
        duplicates; in every round the ranks are compared with bisect, and the output with sorted().
All MASKSORT assertions are on.
"""
import bisect
import math
import os
import random
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)

from masksort import Params  # noqa: E402
from theorem_c import rank_step, doubling_sort, branching_mask  # noqa: E402
import families as F  # noqa: E402

OVER_TINY = dict(n0=2, T=1, g=2, m=3, ell=99, b=1, d=1, batch_min=2, bb2="bypass")
OVERS = {
    "SPEC": {},
    "g=2,T=4,m=64,ell=40": dict(g=2, T=4, m=64, ell=40, bb2="bypass"),
    "g=4,T=3,m=n,ell=wide": dict(g=4, T=3, m=10 ** 9, ell=10 ** 6, bb2="bypass"),
}


def summarize(stats, agg):
    for st in stats.get("masksorts", []):
        b = st.get("branch", "?")
        agg["ms_" + b] = agg.get("ms_" + b, 0) + 1
        agg["ms_calls"] = agg.get("ms_calls", 0) + 1
        if b == "rounds":
            agg["max_rounds"] = max(agg.get("max_rounds", 0), st["rounds_max"])
            agg["failed_groups"] = agg.get("failed_groups", 0) + st["failed_groups"]
            agg["groups"] = agg.get("groups", 0) + st["groups"]
            agg["K_max"] = max(agg.get("K_max", 0), st["K"] or 0)
        agg["ties"] = agg.get("ties", 0) + st.get("term_ties", 0)


def part1(task):
    lo, hi, over = task
    agg = dict(cases=0, ranks=0)
    U = list(range(16))
    P = Params(checks=True, **over)
    rng = random.Random(lo)
    for bits in range(max(1, lo), hi):
        S = [v for v in U if (bits >> v) & 1]
        N = [v for v in U if not (bits >> v) & 1]
        if not N:
            continue
        stats = {}
        ranks = rank_step(S, N, 4, P, rng, stats, share_tables=True)
        assert ranks == [bisect.bisect_left(S, x) for x in N], (S, N, ranks)
        agg["cases"] += 1
        agg["ranks"] += len(N)
        summarize(stats, agg)
    return agg


def part2(task):
    seed, w, label = task
    rng = random.Random(seed)
    over = OVERS[label]
    agg = dict(cases=0, ranks=0)
    for _ in range(40):
        k = rng.randint(1, rng.choice([3, 20, 100, 400]))
        if rng.random() < 0.5:                      # few branching positions
            pos = rng.sample(range(w), min(w, rng.randint(1, 10)))
            base = rng.getrandbits(w)
            S = set()
            for _ in range(k):
                v = base
                for p in pos:
                    if rng.random() < 0.5:
                        v ^= 1 << p
                S.add(v)
        else:
            S = set(rng.getrandbits(w) for _ in range(k))
        S = sorted(S)
        inS = set(S)
        Q = [rng.getrandbits(w) for _ in range(rng.randint(1, 300))]
        for s in rng.sample(S, min(len(S), 60)):
            Q.append(s ^ (1 << rng.randrange(w)))
            if s + 1 < (1 << w):
                Q.append(s + 1)
            if s > 0:
                Q.append(s - 1)
        Q = [x for x in Q if x not in inS]
        Q = Q + [rng.choice(Q) for _ in range(len(Q) // 5)] if Q else Q        # repeated queries
        if not Q:
            continue
        stats = {}
        ranks = rank_step(S, Q, w, Params(checks=True, **over), rng, stats)
        assert ranks == [bisect.bisect_left(S, x) for x in Q]
        agg["cases"] += 1
        agg["ranks"] += len(Q)
        summarize(stats, agg)
    return agg


def part3(task):
    kind, name, h, label, seed = task
    rng = random.Random(seed)
    if kind == "family":
        A = F.project_family(name, h)
        w = max(1, max(x.bit_length() for x in A))
    else:
        w = name
        n = h
        A = [rng.getrandbits(w) for _ in range(n)]
        if rng.random() < 0.5 and n:
            A = A + [rng.choice(A) for _ in range(n // 3)]
    over = OVERS[label]
    agg = dict(cases=0, ranks=0, rounds=0)
    info = dict(rmax=0, rank_rounds=0)

    def check(S, N, ranks):
        assert ranks == [bisect.bisect_left(S, x) for x in N], "WRONG RANKS"
        agg["ranks"] += len(N)
        info["rmax"] = max(info["rmax"], branching_mask(S).bit_count())

    stats = {}
    t0 = time.time()
    out = doubling_sort(A, w, Params(checks=True, **over), rng, stats, rank_check=check)
    assert out == sorted(A), "WRONG OUTPUT"
    agg["cases"] = 1
    agg["rounds"] = stats["rounds"]
    summarize(stats, agg)
    return dict(kind=kind, name=name, h=h, label=label, w=w, n=stats["n"], rmax=info["rmax"], agg=agg,
                sumsq=stats["sumsq"], bb2w=stats.get("bb2_condition_w"), time=time.time() - t0)


def merge(a, b):
    for k, v in b.items():
        if k in ("max_rounds", "K_max"):
            a[k] = max(a.get(k, 0), v)
        else:
            a[k] = a.get(k, 0) + v
    return a


def main():
    from multiprocessing import Pool
    quick = "--quick" in sys.argv
    with Pool(10) as pool:
        # ---------------- part 1
        t0 = time.time()
        step = 1 << 10
        for label, over in (("SPEC parameters", {}), ("overrides " + str(OVER_TINY), OVER_TINY)):
            tasks = [(lo, lo + step, over) for lo in range(0, (1 << 12) if quick else (1 << 16), step)]
            agg = {}
            for a in pool.map(part1, tasks, chunksize=1):
                merge(agg, a)
            print(f"part 1 [{label}]: w=4, all sets S, all words not in S: {agg['cases']} rank steps, {agg['ranks']} ranks, "
                  f"all equal to brute force. MASKSORT calls: {agg.get('ms_calls')}; branches: "
                  f"{ {k[3:]: v for k, v in agg.items() if k.startswith('ms_') and k != 'ms_calls'} }; "
                  f"max rounds={agg.get('max_rounds', 0)}; failed groups={agg.get('failed_groups', 0)}/{agg.get('groups', 0)}; "
                  f"terminal ties={agg.get('ties', 0)}  ({time.time() - t0:.0f}s)", flush=True)
        # ---------------- part 2
        t0 = time.time()
        tasks = []
        seed = 51000
        for w in (8, 16, 64, 200):
            for label in OVERS:
                for _ in range(3 if quick else 12):
                    seed += 1
                    tasks.append((seed, w, label))
        res = pool.map(part2, tasks, chunksize=1)
        for label in OVERS:
            agg = {}
            for t, a in zip(tasks, res):
                if t[2] == label:
                    merge(agg, a)
            print(f"part 2 [{label}]: random rank steps, w in (8,16,64,200): {agg['cases']} rank steps, {agg['ranks']} ranks, "
                  f"all equal to brute force. MASKSORT calls: {agg.get('ms_calls')}; branches: "
                  f"{ {k[3:]: v for k, v in agg.items() if k.startswith('ms_') and k != 'ms_calls'} }; "
                  f"max rounds={agg.get('max_rounds', 0)}; K max={agg.get('K_max', 0)}; "
                  f"failed groups={agg.get('failed_groups', 0)}/{agg.get('groups', 0)}; terminal ties={agg.get('ties', 0)}", flush=True)
        print(f"   ({time.time() - t0:.0f}s)")
        # ---------------- part 3
        t0 = time.time()
        tasks = []
        seed = 77000
        for h in ((8,) if quick else (8, 10, 12)):
            for name in F.PROJECT_FAMILIES:
                for label in OVERS:
                    seed += 1
                    tasks.append(("family", name, h, label, seed))
        for n in list(range(0, 300, 7 if not quick else 37)):
            for w in (4, 8, 64, 130):
                for label in ("SPEC", "g=2,T=4,m=64,ell=40"):
                    seed += 1
                    tasks.append(("small", w, n, label, seed))
        res = pool.map(part3, tasks, chunksize=1)
    print(f"part 3: {len(res)} full doubling sorts, all outputs equal sorted(input), every rank of every round equal to "
          f"brute force ({time.time() - t0:.0f}s)")
    for label in OVERS:
        agg = {}
        for r in res:
            if r["label"] == label:
                merge(agg, r["agg"])
        if not agg:
            continue
        print(f"   [{label}] sorts={agg['cases']} doubling rounds={agg['rounds']} ranks checked={agg['ranks']} "
              f"MASKSORT calls={agg.get('ms_calls', 0)} branches="
              f"{ {k[3:]: v for k, v in agg.items() if k.startswith('ms_') and k != 'ms_calls'} } "
              f"max rounds={agg.get('max_rounds', 0)} K max={agg.get('K_max', 0)} "
              f"failed groups={agg.get('failed_groups', 0)}/{agg.get('groups', 0)} terminal ties={agg.get('ties', 0)}")
    hmax = max(r["h"] for r in res if r["kind"] == "family")
    print(f"\n   families with n = {1 << hmax} keys (SPEC parameters): per family: w, max r(S_i), MASKSORT branches, "
          f"max rounds, sum of squared bucket sizes / n")
    for r in res:
        if r["kind"] == "family" and r["h"] == hmax and r["label"] == "SPEC":
            a = r["agg"]
            br = {k[3:]: v for k, v in a.items() if k.startswith("ms_") and k != "ms_calls"}
            print(f"     {r['name']:30s} n={r['n']:5d} w={r['w']:6d} max r(S_i)={r['rmax']:5d} w>=(log n)^3: {str(r['bb2w']):5s} "
                  f"branches={br} K max={a.get('K_max', 0)} max rounds={a.get('max_rounds', 0)} "
                  f"failed groups={a.get('failed_groups', 0)} sumsq/n={r['sumsq'] / max(1, r['n']):.2f} [{r['time']:.1f}s]")


if __name__ == "__main__":
    main()
