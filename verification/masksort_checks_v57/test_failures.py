"""Deliberately small ell: window collisions must be caught by VERIFY, the group must leave the
algorithm and be mergesorted, and the output must still be sorted.

Part 1: SPEC parameters except ell (override ell = 1..20); many inputs; fraction of failed groups
        against the SPEC's union bound  8 m^2 (rho+1) 2^-ell  per group (pairs x cuts x 16*2^-ell).
Part 2: one fixed input, many multipliers: empirical failure probability of a group, and how the
        failures cluster on a few multipliers (one multiplier is shared by all groups).
All assertions are on; in particular every collision is checked to lie in an untruncated window.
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


def work(task):
    seed, n, rho, style, fam, ell, over = task
    rng = random.Random(seed)
    w = max(rho + 8, int(rho * 1.5) + 1, 2 * n.bit_length() + 8)
    M = F.rand_mask(w, rho, rng, style)
    words = F.MASKED_FAMILIES[fam](n, M, w, rng)
    words = words + [rng.choice(words) for _ in range(n // 20)]
    rng.shuffle(words)
    P = Params(checks=True, ell=ell, **over)
    ms = MaskSort(M, w, P, random.Random(seed + 3))
    out = ms.sort(words)
    assert out == sorted(words), ("WRONG OUTPUT", task)
    st = ms.st
    if st["branch"] != "rounds":
        return None
    bound = min(1.0, 8.0 * st["group_max"] ** 2 * (rho + 1) * 2.0 ** (-ell))
    return dict(ell=ell, n=st["n"], rho=rho, K=st["K"], g=st["g"], m=st["m"], groups=st["groups"],
                failed=st["failed_groups"], failed_words=st["failed_words"], ident=st["failures_identical_sig"],
                cls=st["failures_class_check"], bound=bound, over=bool(over), rounds=st["rounds_max"],
                comps=st.get("mergesort_comparisons", 0))


def work2(task):
    """fixed input, one multiplier: number of failed groups."""
    seed_in, aseed, n, rho, ell, over = task
    rng = random.Random(seed_in)
    w = int(rho * 1.5) + 9
    M = F.rand_mask(w, rho, rng, "uniform")
    words = F.fam_shared_prefix(n, M, w, rng)
    P = Params(checks=True, ell=ell, **over)
    ms = MaskSort(M, w, P, random.Random(aseed))
    out = ms.sort(words)
    assert out == sorted(words)
    st = ms.st
    return (ell, st["groups"], st["failed_groups"], st["group_max"], rho)


def main():
    from multiprocessing import Pool
    quick = "--quick" in sys.argv
    tasks = []
    seed = 20000
    ells = (1, 2, 3, 4, 6, 8, 10, 12, 14, 16, 20)
    for n in ((1024,) if quick else (1024, 4096)):
        lg = math.log2(n)
        for rho in (int(lg) + 6, int(6 * lg), int(40 * lg)):
            for style in ("uniform", "clustered", "bottom"):
                for fam in ("uniform-on-M", "shared-prefix", "low-bits", "per-scale", "clustered-values"):
                    for ell in ells:
                        seed += 1
                        tasks.append((seed, n, rho, style, fam, ell, {}))
                        seed += 1
                        tasks.append((seed, n, rho, style, fam, ell, dict(m=64, g=4)))
    print(f"part 1: {len(tasks)} runs", flush=True)
    t0 = time.time()
    with Pool(10) as pool:
        res = [r for r in pool.map(work, tasks, chunksize=8) if r is not None]
        print(f"part 1: all outputs equal sorted(input); all assertions held ({time.time() - t0:.0f}s)")
        for over in (False, True):
            print("\n  " + ("overrides m=64, g=4 (other parameters as in the SPEC), ell forced" if over
                            else "SPEC parameters, only ell forced"))
            print("   ell   runs   groups  failed groups   fraction   mean union bound   failures: identical sig / class check   "
                  "words mergesorted")
            for ell in ells:
                rs = [r for r in res if r["ell"] == ell and r["over"] == over]
                if not rs:
                    continue
                gsum = sum(r["groups"] for r in rs)
                fsum = sum(r["failed"] for r in rs)
                bmean = sum(r["bound"] * r["groups"] for r in rs) / gsum
                flag = "" if fsum / gsum <= bmean else "   <-- ABOVE THE UNION BOUND"
                print(f"   {ell:3d}  {len(rs):5d}  {gsum:7d}  {fsum:13d}   {fsum / gsum:8.5f}   {bmean:16.5f}   "
                      f"{sum(r['ident'] for r in rs):8d} / {sum(r['cls'] for r in rs):8d}   {sum(r['failed_words'] for r in rs):10d}{flag}")
        # ---------------- part 2
        tasks2 = []
        nmul = 100 if quick else 600
        for ell in (6, 8, 10, 12, 14, 16):
            for i in range(nmul):
                tasks2.append((4242, 9000 + 131 * i + ell, 2048, 120, ell, dict(m=32, g=4)))
        t1 = time.time()
        res2 = pool.map(work2, tasks2, chunksize=10)
    print(f"\npart 2: one fixed input (n=2048 shared-prefix words, rho=120, overrides m=32 g=4), {nmul} multipliers per ell "
          f"({time.time() - t1:.0f}s)")
    print("   ell  groups  P[group fails] (empirical)   union bound 8 m^2 (rho+1) 2^-ell   multipliers with >=1 failure   "
          "max failed groups for one multiplier")
    for ell in (6, 8, 10, 12, 14, 16):
        rs = [r for r in res2 if r[0] == ell]
        groups = rs[0][1]
        tot = sum(r[2] for r in rs)
        bound = min(1.0, 8.0 * rs[0][3] ** 2 * (rs[0][4] + 1) * 2.0 ** (-ell))
        print(f"   {ell:3d}  {groups:6d}  {tot / (groups * len(rs)):26.6f}   {bound:32.6f}   {sum(1 for r in rs if r[2]):28d}   "
              f"{max(r[2] for r in rs):10d}")


if __name__ == "__main__":
    main()
