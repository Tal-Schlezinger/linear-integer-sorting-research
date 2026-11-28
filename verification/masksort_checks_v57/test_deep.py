"""Deep recursion: parameter settings that exercise K >= 2 rounds.

Part A (no overrides): the SPEC's own parameters at n = 65536 with rho in the K = 2 and K = 3
        regimes, on families whose words stay together for several rounds; rho is chosen so that
        all K rounds are really executed.
Part B (overrides, stated per row): at n <= 4096 the SPEC's group size m = n^(1/g) is 2..8, so the
        instances of round 2, 3 are tiny.  Here m, g, the terminal threshold T and ell are overridden
        to obtain large instances and up to ~10 rounds.
Every output is compared with sorted(input); all assertions are on (with T >= 3 for g = 2 and
T >= 2 for g >= 3 the worst case of the position recurrence gives a bound on the number of rounds,
which is asserted as well).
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


def spec_ell(m, rho):
    return math.ceil(4 * math.log2(max(2, m))) + (rho + 1).bit_length() + 7


def make_words(n, rho, style, fam, rng, wfactor=1.5):
    w = max(rho + 8, int(rho * wfactor) + 1, 2 * n.bit_length() + 8)
    M = F.rand_mask(w, rho, rng, style)
    if fam == "complete-trie":
        h = min(n.bit_length() - 1, (rho + 1).bit_length() - 1)
        words = F.fam_complete_trie(h, M)
    elif fam == "low-bits+":
        words = F.fam_low_bits(n, M, w, rng, extra=6)
    else:
        words = F.MASKED_FAMILIES[fam](n, M, w, rng)
    words = words + [rng.choice(words) for _ in range(max(1, len(words) // 20))]
    rng.shuffle(words)
    return M, w, words


def work(task):
    seed, n, rho, style, fam, over, label = task
    rng = random.Random(seed)
    M, w, words = make_words(n, rho, style, fam, rng)
    kw = dict(over)
    if kw:
        # Part B: step 2 (rho >= (log n)^3 -> BB2) is bypassed; otherwise the runs with rho = 1000, 3000
        # at n <= 4096 are sorted by the BB2 stand-in and never reach the rounds.
        kw.setdefault("bb2", "bypass")
    if kw.get("ell") == "spec":
        kw["ell"] = spec_ell(kw["m"], rho)
    if kw.get("ell") == "wide":
        kw["ell"] = w + 2
    if kw.get("m") == "n":
        kw["m"] = len(words)
    P = Params(checks=True, **kw)
    ms = MaskSort(M, w, P, random.Random(seed + 7))
    t0 = time.time()
    out = ms.sort(words)
    el = time.time() - t0
    assert out == sorted(words), ("WRONG OUTPUT", task)
    st = ms.st
    r = dict(label=label, n=st["n"], rho=rho, w=w, style=style, fam=fam, branch=st["branch"], time=el,
             K=st.get("K"), g=st.get("g"), m=st.get("m"), ell=st.get("ell"), T=st.get("T"), Kb=st.get("K_bound"))
    if st["branch"] == "rounds":
        r.update(rounds=st["rounds_max"], rw=[rd["words"] for rd in st["rounds"]],
                 ri=[rd["instances"] for rd in st["rounds"]], ri2=[rd["instances_ge2"] for rd in st["rounds"]],
                 rmaxinst=[rd["max_inst"] for rd in st["rounds"]], rrho=[rd["max_rho"] for rd in st["rounds"]],
                 rt=[rd["types"] for rd in st["rounds"]],
                 failed=st["failed_groups"], groups=st["groups"], sig=st["sigbits_max"], lookups=st["lookups_sig_max"],
                 passes=st["sig_radix_passes_max"], tnt=st["types_nonterminal"], tt=st["types_terminal"],
                 tab=st["table_entries"], term_words=st["term_words"], ties=st["term_ties"], peak=st["peak_live_items"])
    return r


def show(r):
    s = (f"  [{r['label']}] n={r['n']:6d} rho={r['rho']:5d} w={r['w']:5d} {r['style']:9s} {r['fam']:16s} "
         f"T={r['T']} g={r['g']} m={r['m']} ell={r['ell']} K={r['K']} K_bound={r['Kb']} {r['branch']}")
    if r["branch"] == "rounds":
        s += (f"\n        rounds={r['rounds']} words/round={r['rw']} instances/round={r['ri']} (>=2 words: {r['ri2']})"
              f"\n        largest instance/round={r['rmaxinst']} max positions/round={r['rrho']} types/round={r['rt']}"
              f"\n        sigbits={r['sig']} lookups/sig={r['lookups']} radix passes={r['passes']} types={r['tnt']}+{r['tt']} "
              f"table entries={r['tab']} terminal words={r['term_words']} ties={r['ties']} failed groups={r['failed']}/{r['groups']} "
              f"peak live items={r['peak']} [{r['time']:.1f}s]")
    return s


def main():
    from multiprocessing import Pool
    quick = "--quick" in sys.argv
    tasks = []
    seed = 7000
    # ---------------- Part A: SPEC parameters, n = 65536
    if not quick:
        for rho in (40, 150, 256, 2000, 3500, 4000):
            for style in ("uniform", "bottom", "clustered"):
                for fam in ("low-bits+", "per-scale", "shared-prefix"):
                    seed += 1
                    tasks.append((seed, 65536, rho, style, fam, {}, "A: SPEC parameters"))
    # ---------------- Part B: overrides
    overs = [
        ("B1: g=2 T=3 m=n(one group) ell=wide", dict(g=2, T=3, m="n", ell="wide")),
        ("B2: g=2 T=4 m=64 ell=spec formula for m=64", dict(g=2, T=4, m=64, ell="spec")),
        ("B3: g=4 T=4 m=256 ell=spec formula for m=256", dict(g=4, T=4, m=256, ell="spec")),
        ("B4: g=3 T=2 m=n ell=wide", dict(g=3, T=2, m="n", ell="wide")),
        ("B5: g=8 T=6 m=1024 ell=spec formula for m=1024", dict(g=8, T=6, m=1024, ell="spec")),
        ("B6: g=2 T=3 m=16 ell=spec formula, uneven oracle", dict(g=2, T=3, m=16, ell="spec", oracle="uneven")),
        ("B7: g=16 T=5 m=n ell=wide", dict(g=16, T=5, m="n", ell="wide")),
        ("B8: g=2 T=1 m=n ell=wide (no position progress below 3: rounds end by word count)", dict(g=2, T=1, m="n", ell="wide")),
    ]
    ns = (1024,) if quick else (1024, 4096)
    for label, over in overs:
        for n in ns:
            for rho in ((64, 300) if quick else (64, 300, 1000, 3000)):
                for style in ("uniform", "bottom", "clustered"):
                    for fam in ("low-bits+", "shared-prefix", "uniform-on-M", "clustered-values", "per-scale", "complete-trie"):
                        if label.startswith("B8") and (rho > 300 or n > 1024):
                            continue
                        seed += 1
                        tasks.append((seed, n, rho, style, fam, over, label))
    print(f"{len(tasks)} runs", flush=True)
    t0 = time.time()
    with Pool(10) as pool:
        results = pool.map(work, tasks, chunksize=2)
    print(f"all {len(results)} outputs equal sorted(input); all assertions held; wall time {time.time() - t0:.0f}s\n")
    print("Part A: SPEC parameters at n = 65536 (every run)")
    for r in results:
        if r["label"].startswith("A"):
            print(show(r))
    print("\nPart B: overrides (all with step 2 bypassed, bb2='bypass') -- summary per setting")
    labels = []
    for r in results:
        if r["label"].startswith("B") and r["label"] not in labels:
            labels.append(r["label"])
    for lb in labels:
        rs = [r for r in results if r["label"] == lb and r["branch"] == "rounds"]
        other = [r for r in results if r["label"] == lb and r["branch"] != "rounds"]
        hist = {}
        for r in rs:
            hist[r["rounds"]] = hist.get(r["rounds"], 0) + 1
        print(f"  {lb}")
        ob = {}
        for r in other:
            ob[r["branch"]] = ob.get(r["branch"], 0) + 1
        print(f"      runs={len(rs)} (+{len(other)} not entering the rounds: {ob}) rounds histogram={dict(sorted(hist.items()))} "
              f"max rounds={max(r['rounds'] for r in rs)} "
              f"max words in round>=2 / n={max((max(r['rw'][1:]) if len(r['rw']) > 1 else 0) / r['n'] for r in rs):.2f} "
              f"largest instance in a round>=3: {max((max(r['rmaxinst'][2:]) if len(r['rmaxinst']) > 2 else 0) for r in rs)} "
              f"sigbits<= {max(r['sig'] for r in rs)} types<= {max(r['tnt'] + r['tt'] for r in rs)} "
              f"failed groups={sum(r['failed'] for r in rs)}/{sum(r['groups'] for r in rs)} ties={sum(r['ties'] for r in rs)}")
    print("\nPart B: the run with the most rounds of every setting")
    for lb in labels:
        rs = [r for r in results if r["label"] == lb and r["branch"] == "rounds"]
        best = max(rs, key=lambda r: (r["rounds"], sum(r["rw"])))
        print(show(best))


if __name__ == "__main__":
    main()
