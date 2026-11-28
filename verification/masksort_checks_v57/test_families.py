"""The key families of the project (theory_v48 .. theory_v52), AFTER MASKING, through MASKSORT.

For a family A (n = 2^h keys) and a mask M the input is the multiset {x AND M : x in A}.
Masks:  R(S) for a random sample S of ceil(n/h) keys and of n/2 keys (as in Theorem C's rounds),
        R(A), the varying mask q(A), and a random half of the varying mask.
Settings: (1) the SPEC's own parameters (BB2 = stand-in when rho >= (log n)^3),
          (2) the SPEC's parameters with step 2 bypassed (only run when (1) hit BB2),
          (3) overrides g=2, T=4, m=64, ell = SPEC formula for m=64,
          (4) overrides g=4, T=3, m=n (no splitting), ell = w+2 (no failure possible).
Every output is compared with sorted(input); all assertions are on.
"""
import math
import os
import random
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)

from masksort import MaskSort, Params  # noqa: E402
import families as F  # noqa: E402

MASKS = ("R(sample n/log n)", "R(sample n/2)", "R(A)", "varying q(A)", "random half of q(A)")


def make_mask(kind, A, h, rng):
    D = sorted(set(A))
    if kind == "R(sample n/log n)":
        return F.branching_mask(rng.sample(D, min(len(D), max(2, math.ceil(len(D) / h)))))
    if kind == "R(sample n/2)":
        return F.branching_mask(rng.sample(D, max(2, len(D) // 2)))
    if kind == "R(A)":
        return F.branching_mask(D)
    q = F.varying_mask(A)
    if kind == "varying q(A)":
        return q
    m = 0
    for p in range(q.bit_length()):
        if (q >> p) & 1 and rng.random() < 0.5:
            m |= 1 << p
    return m


def run(words, M, w, P, seed):
    ms = MaskSort(M, w, P, random.Random(seed))
    out = ms.sort(words)
    assert out == sorted(words), "WRONG OUTPUT"
    st = ms.st
    d = dict(branch=st["branch"], n=st["n"], K=st.get("K"), g=st.get("g"), m=st.get("m"), ell=st.get("ell"))
    if st["branch"] == "rounds":
        d.update(rounds=st["rounds_max"], rw=[rd["words"] for rd in st["rounds"]], failed=st["failed_groups"],
                 groups=st["groups"], ties=st["term_ties"], sig=st["sigbits_max"])
    return d


def work(task):
    name, h, kind, seed = task
    A = F.project_family(name, h)
    rng = random.Random(seed)
    w = max(1, max(x.bit_length() for x in A))
    M = make_mask(kind, A, h, rng)
    words = [x & M for x in A]
    rho = M.bit_count()
    res = dict(name=name, h=h, kind=kind, w=w, rho=rho, distinct=len(set(words)))
    r1 = run(words, M, w, Params(checks=True), seed + 1)
    res["spec"] = r1
    if r1["branch"].startswith("BB2"):
        res["bypass"] = run(words, M, w, Params(checks=True, bb2="bypass"), seed + 2)
    ell64 = math.ceil(4 * 6) + (rho + 1).bit_length() + 7
    res["o1"] = run(words, M, w, Params(checks=True, g=2, T=4, m=64, ell=ell64, bb2="bypass"), seed + 3)
    res["o2"] = run(words, M, w, Params(checks=True, g=4, T=3, m=len(words), ell=w + 2, bb2="bypass"), seed + 4)
    return res


def fmt(d):
    if d is None:
        return "-"
    if d["branch"] == "rounds":
        s = f"rounds={d['rounds']} words/round={d['rw']}"
        if d["failed"]:
            s += f" FAILED GROUPS={d['failed']}/{d['groups']}"
        return s
    return d["branch"]


def main():
    from multiprocessing import Pool
    quick = "--quick" in sys.argv
    tasks = []
    seed = 31000
    for h in ((8,) if quick else (8, 10, 12)):
        for name in F.PROJECT_FAMILIES:
            for kind in MASKS:
                seed += 10
                tasks.append((name, h, kind, seed))
    print(f"{len(tasks)} (family, h, mask) cases, up to 4 MASKSORT runs each", flush=True)
    t0 = time.time()
    with Pool(10) as pool:
        results = pool.map(work, tasks, chunksize=1)
    nruns = sum(3 + ("bypass" in r) for r in results)
    print(f"all {nruns} outputs equal sorted(input); all assertions held; wall time {time.time() - t0:.0f}s\n")
    cnt = {}
    for r in results:
        for key in ("spec", "bypass", "o1", "o2"):
            if key in r:
                b = r[key]["branch"]
                cnt[(key, b)] = cnt.get((key, b), 0) + 1
    print("branch counts per setting:", dict(sorted(cnt.items())))
    print("max rounds: SPEC", max((r["spec"].get("rounds", 0) for r in results)),
          " bypass", max((r["bypass"].get("rounds", 0) for r in results if "bypass" in r), default=0),
          " g=2,T=4,m=64:", max((r["o1"].get("rounds", 0) for r in results)),
          " g=4,T=3,m=n:", max((r["o2"].get("rounds", 0) for r in results)))
    print("failed groups (all settings):", sum(r[k].get("failed", 0) for r in results for k in ("spec", "bypass", "o1", "o2") if k in r))
    hmax = max(r["h"] for r in results)
    print(f"\nDetail for h = {hmax} (n = {1 << hmax} keys); K/g/m/ell are the SPEC's values:")
    for r in results:
        if r["h"] != hmax:
            continue
        sp = r["spec"]
        par = f"K={sp['K']} g={sp['g']} m={sp['m']} ell={sp['ell']}" if sp["K"] else ""
        print(f"  {r['name']:30s} {r['kind']:20s} w={r['w']:5d} rho={r['rho']:5d} distinct={r['distinct']:5d} {par}")
        print(f"      SPEC: {fmt(sp)}" + (f" | bypass: K={r['bypass']['K']} g={r['bypass']['g']} m={r['bypass']['m']} {fmt(r['bypass'])}" if "bypass" in r else ""))
        print(f"      g=2,T=4,m=64: {fmt(r['o1'])} | g=4,T=3,m=n: {fmt(r['o2'])}")


if __name__ == "__main__":
    main()
