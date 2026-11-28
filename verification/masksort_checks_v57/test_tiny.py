"""Exhaustive tiny cases for MASKSORT (SPEC.md v57).

For small word sizes w: every mask M (or a list of masks), EVERY multiplier a in [2^(w-1), 2^w),
every set (or every small set) X of words that are zero outside M, and a list of parameter
settings.  Every run is compared with sorted(X); all internal assertions ((I1), (I2), R, T,
recurrence, lengths, counts, 'no collision in a truncated window') are on.

Because n is tiny, the SPEC's own parameters would always take the terminal branch of step 1
(rho <= log n + 4).  To reach the rounds the settings OVERRIDE n0 (=2), the terminal threshold T,
the fan-out g, the group size cap m, the window width ell, the chunk size b, the radix digit d
and the batch size.  The overrides are printed with the results.
"""
import itertools
import os
import random
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)

from masksort import MaskSort, Params  # noqa: E402


def submasks(M):
    out = []
    s = 0
    while True:
        out.append(s)
        if s == M:
            break
        s = (s - M) & M
    return out


def mk_params(setting):
    T, g, m, ell, b, d, batch, oracle = setting
    # bb2='bypass': with tiny n the test (rho >= (log n)^3) of step 2 would fire; BB2 is not implemented
    return Params(n0=2, T=T, g=g, m=m, ell=ell, b=b, d=d, batch_min=batch, oracle=oracle, checks=True,
                  bb2="bypass")


def new_agg():
    return dict(runs=0, words=0, branch={}, rounds_hist={}, failed_groups=0, runs_with_failure=0,
                failed_words=0, ties=0, term_instances=0, round_words=0, fail_identical=0, fail_class=0,
                collision_levels=0, max_types=0, groups=0)


def merge_agg(a, b):
    for k, v in b.items():
        if isinstance(v, dict):
            d = a[k]
            for kk, vv in v.items():
                d[kk] = d.get(kk, 0) + vv
        elif k == "max_types":
            a[k] = max(a[k], v)
        else:
            a[k] += v
    return a


def record(agg, st, nwords):
    agg["runs"] += 1
    agg["words"] += nwords
    br = st.get("branch", "?")
    agg["branch"][br] = agg["branch"].get(br, 0) + 1
    if br == "rounds":
        r = st["rounds_max"]
        agg["rounds_hist"][r] = agg["rounds_hist"].get(r, 0) + 1
        agg["failed_groups"] += st["failed_groups"]
        agg["failed_words"] += st["failed_words"]
        agg["runs_with_failure"] += 1 if st["failed_groups"] else 0
        agg["round_words"] += sum(rd["words"] for rd in st["rounds"])
        agg["fail_identical"] += st["failures_identical_sig"]
        agg["fail_class"] += st["failures_class_check"]
        agg["collision_levels"] += st.get("collision_levels", 0)
        agg["groups"] += st["groups"]
        agg["max_types"] = max(agg["max_types"], st["types_nonterminal"] + st["types_terminal"])
    agg["ties"] += st.get("term_ties", 0)
    agg["term_instances"] += st.get("term_instances", 0)


def work(task):
    """task = (w, M, settings, set_spec, seed).  set_spec = ('all', lo, hi) -> subsets with index in
    [lo, hi) of the universe (bitmask enumeration), or ('list', [tuples of universe indices])."""
    w, M, settings, spec, seed = task
    U = submasks(M)
    rng = random.Random(seed)
    agg = new_agg()
    plist = [mk_params(s) for s in settings]
    mults = range(1 << (w - 1), 1 << w)
    if spec[0] == "all":
        sets = ([U[i] for i in range(len(U)) if (bits >> i) & 1] for bits in range(max(1, spec[1]), spec[2]))
    else:
        sets = ([U[i] for i in idx] for idx in spec[1])
    for X in sets:
        truth = sorted(X)
        for a in mults:
            for P in plist:
                inp = list(X)
                rng.shuffle(inp)
                dup = rng.random() < 0.15
                if dup:
                    inp = inp + [rng.choice(inp) for _ in range(rng.randint(1, 3))]
                    rng.shuffle(inp)
                ms = MaskSort(M, w, P, random.Random(rng.getrandbits(32)), a, share_tables=True)
                out = ms.sort(inp)
                if out != (sorted(inp) if dup else truth):
                    raise AssertionError(("WRONG OUTPUT", w, M, X, a, P))
                record(agg, ms.st, len(inp))
    return agg


def chunks_all(nU, pieces):
    total = 1 << nU
    step = max(1, total // pieces)
    return [("all", lo, min(total, lo + step)) for lo in range(0, total, step)]


def small_sets(nU, kmax, rng=None, sample=None):
    out = []
    for k in range(1, kmax + 1):
        combos = itertools.combinations(range(nU), k)
        out.extend(combos)
    if sample is not None and len(out) > sample:
        out = rng.sample(out, sample)
    return out


def main():
    from multiprocessing import Pool
    quick = "--quick" in sys.argv
    procs = 10
    t0 = time.time()
    tasks = []
    labels = []

    def add(label, w, M, settings, spec, seed):
        tasks.append((w, M, settings, spec, seed))
        labels.append(label)

    WIDE = 99
    # ---------------- w = 3: every mask, every set, every multiplier, full product of settings
    S3 = [(T, g, m, ell, b, d, bt, orc)
          for T in (0, 1, 2) for g in (2, 3, 4) for m in (1, 2, 3, 99) for ell in (1, 2, WIDE)
          for (b, d, bt) in ((1, 1, 1), (2, 2, 3)) for orc in ("even", "uneven")]
    for M in range(1, 8):
        add("w=3 all masks/sets/multipliers, 432 settings", 3, M, S3, ("all", 1, 1 << (1 << bin(M).count("1"))), 300 + M)
    # ---------------- w = 4: every mask, every set, every multiplier, 9 settings
    S4 = [(0, 2, 99, WIDE, 1, 1, 1, "even"),
          (1, 2, 3, WIDE, 2, 2, 4, "uneven"),
          (2, 3, 4, WIDE, 1, 2, 3, "even"),
          (1, 4, 99, WIDE, 1, 1, 2, "even"),
          (3, 2, 99, WIDE, 2, 1, 1, "even"),
          (0, 2, 99, 1, 1, 1, 1, "even"),
          (1, 3, 5, 2, 1, 2, 3, "uneven"),
          (2, 4, 2, 3, 2, 2, 2, "even"),
          (None, None, None, None, None, None, None, "even")]      # SPEC parameters (terminal branch)
    for M in range(1, 16):
        nU = 1 << bin(M).count("1")
        pieces = 40 if nU == 16 else 1
        for ci, spec in enumerate(chunks_all(nU, pieces)):
            add("w=4 all masks/sets/multipliers, 9 settings", 4, M, S4, spec, 4000 + 97 * M + ci)
    if not quick:
        rng = random.Random(55)
        # ------------ w = 5: every mask and multiplier; all sets if rho <= 3, else all sets of <= 3 words
        #              plus 1500 random larger sets; 7 settings
        S5 = [(0, 2, 99, WIDE, 1, 1, 1, "even"),
              (1, 2, 4, WIDE, 2, 2, 4, "uneven"),
              (2, 3, 99, WIDE, 1, 2, 2, "even"),
              (3, 2, 6, WIDE, 2, 2, 5, "uneven"),
              (1, 2, 99, 2, 1, 1, 1, "even"),
              (2, 4, 99, 3, 1, 2, 3, "even"),
              (0, 3, 3, 4, 2, 1, 2, "uneven")]
        for M in range(1, 32):
            rho = bin(M).count("1")
            nU = 1 << rho
            if rho <= 3:
                add("w=5 all masks/multipliers, 7 settings", 5, M, S5, ("all", 1, 1 << nU), 5000 + M)
            else:
                lst = small_sets(nU, 3)
                for _ in range(1500):
                    k = rng.randint(4, nU)
                    lst.append(tuple(rng.sample(range(nU), k)))
                step = 1200
                for ci in range(0, len(lst), step):
                    add("w=5 all masks/multipliers, 7 settings", 5, M, S5, ("list", lst[ci:ci + step]), 5100 + 31 * M + ci)
        # ------------ w = 6: 6 masks, every multiplier; all sets of <= 2 words, 2500 sets of 3..12 words; 5 settings
        S6 = [(0, 2, 99, WIDE, 1, 1, 1, "even"),
              (2, 3, 4, WIDE, 2, 2, 3, "uneven"),
              (3, 2, 99, WIDE, 1, 2, 2, "even"),
              (1, 2, 99, 3, 1, 2, 1, "even"),
              (2, 4, 3, 2, 2, 1, 4, "uneven")]
        for M in (63, 0b101101, 0b110011, 0b100001, 0b111000, 0b010110):
            rho = bin(M).count("1")
            nU = 1 << rho
            lst = small_sets(nU, 2)
            for _ in range(2500):
                k = rng.randint(3, min(nU, 12))
                lst.append(tuple(rng.sample(range(nU), k)))
            step = 500
            for ci in range(0, len(lst), step):
                add("w=6 6 masks, all multipliers, 5 settings", 6, M, S6, ("list", lst[ci:ci + step]), 6000 + 7 * M + ci)
        # ------------ w = 8: masks with 3 or 4 positions and gaps, every multiplier, every set (rho=3)
        #              or all sets of <= 3 words + 300 random (rho = 4); 5 settings
        S8 = [(0, 2, 99, WIDE, 1, 1, 1, "even"),
              (1, 2, 99, WIDE, 2, 2, 2, "even"),
              (2, 3, 3, WIDE, 1, 2, 3, "uneven"),
              (1, 2, 99, 2, 1, 2, 1, "even"),
              (0, 3, 99, 4, 2, 2, 2, "even")]
        for M in (0b10010001, 0b11100000, 0b00000111, 0b10001000 | 0b00000010, 0b10100101, 0b11000011):
            rho = bin(M).count("1")
            nU = 1 << rho
            if rho <= 3:
                add("w=8 gap masks, all multipliers, 5 settings", 8, M, S8, ("all", 1, 1 << nU), 8000 + M)
            else:
                lst = small_sets(nU, 3)
                for _ in range(300):
                    k = rng.randint(4, nU)
                    lst.append(tuple(rng.sample(range(nU), k)))
                step = 200
                for ci in range(0, len(lst), step):
                    add("w=8 gap masks, all multipliers, 5 settings", 8, M, S8, ("list", lst[ci:ci + step]), 8100 + M + ci)
    print(f"{len(tasks)} tasks, {procs} processes", flush=True)
    aggs = {}
    with Pool(procs) as pool:
        for label, agg in zip(labels, pool.imap(work, tasks, chunksize=1)):
            if label not in aggs:
                aggs[label] = new_agg()
            merge_agg(aggs[label], agg)
    total = new_agg()
    for label, agg in aggs.items():
        merge_agg(total, agg)
        print(f"== {label}")
        print(f"   runs={agg['runs']}  words sorted={agg['words']}  branches={agg['branch']}")
        print(f"   rounds histogram (runs that entered the rounds): {dict(sorted(agg['rounds_hist'].items()))}")
        print(f"   groups={agg['groups']}  failed groups={agg['failed_groups']} (identical signature {agg['fail_identical']}, "
              f"class check {agg['fail_class']}; all {agg['collision_levels']} collisions were in untruncated windows)  "
              f"runs with a failure={agg['runs_with_failure']}  words re-sorted by mergesort={agg['failed_words']}")
        print(f"   word-rounds={agg['round_words']}  terminal instances={agg['term_instances']}  terminal ties={agg['ties']}  "
              f"max types in a run={agg['max_types']}")
    print(f"TOTAL runs={total['runs']} words={total['words']} failed groups={total['failed_groups']} "
          f"ties={total['ties']}  time={time.time() - t0:.1f}s")
    print("ALL OUTPUTS EQUAL sorted(input); ALL ASSERTIONS HELD")


if __name__ == "__main__":
    main()
