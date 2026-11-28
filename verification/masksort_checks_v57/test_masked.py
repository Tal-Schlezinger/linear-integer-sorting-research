"""Random and structured masked inputs for MASKSORT with the SPEC's OWN parameters (no overrides).

For every n, the mask sizes rho are chosen around the regime boundaries of the SPEC:
   rho <= log n + 4 (terminal, step 1), K = 1, K = 2, K = 3, and rho just below (log n)^3.
Mask styles: uniform, clustered, bottom, top, periodic, two_clusters, geometric.
Word families (families.py): uniform-on-M, shared-prefix, low-bits, high-bits, ranks, few-hot,
clustered-values, per-scale, complete-trie; 10% of the words are repeated (duplicates).
BB1 oracle: even groups and adversarially uneven groups.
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

STYLES = ("uniform", "clustered", "bottom", "top", "periodic", "two_clusters", "geometric")


def regimes(n):
    """rho values around the SPEC's regime boundaries for this n (n = number of DISTINCT words aimed at)."""
    lg = math.log2(n)
    fl = n.bit_length() - 1
    T = fl + 4
    cube = math.ceil(lg ** 3) - 1                      # largest rho with rho < (log n)^3
    cand = [max(1, fl), T, T + 1, int(2 * lg), int(2 * lg) + 1, int(4 * lg), int(16 * lg), int(16 * lg) + 1,
            int(40 * lg), cube]
    out = []
    for r in cand:
        if 1 <= r <= cube and r not in out:
            out.append(r)
    return out


def make_input(n, rho, style, fam, rng):
    w = max(rho + 8, int(rho * rng.choice([1.0, 1.3, 3.0])) + 1, 2 * (n.bit_length()) + 8)
    if style in ("bottom", "top", "two_clusters"):
        w = max(w, rho + 5)
    M = F.rand_mask(w, rho, rng, style)
    if fam == "complete-trie":
        h = min(n.bit_length() - 1, (rho + 1).bit_length() - 1)
        words = F.fam_complete_trie(h, M)
        while len(words) < n:
            words = words + words
        words = words[:n]
    else:
        words = F.MASKED_FAMILIES[fam](n, M, w, rng)
    k = max(1, n // 10)
    words = words[:n - k] + [rng.choice(words) for _ in range(k)]       # duplicates
    rng.shuffle(words)
    return M, w, words


def work(task):
    seed, n, rho, style, fam, oracle = task
    rng = random.Random(seed)
    M, w, words = make_input(n, rho, style, fam, rng)
    ms = MaskSort(M, w, Params(oracle=oracle, checks=True), random.Random(seed + 1))
    t0 = time.time()
    out = ms.sort(words)
    el = time.time() - t0
    assert out == sorted(words), ("WRONG OUTPUT", task)
    st = ms.st
    res = dict(n_words=n, n=st["n"], rho=rho, w=w, style=style, fam=fam, oracle=oracle, branch=st["branch"],
               K=st.get("K"), g=st.get("g"), m=st.get("m"), ell=st.get("ell"), T=st.get("T"), time=el)
    if st["branch"] == "rounds":
        res.update(rounds=st["rounds_max"],
                   round_words=[rd["words"] for rd in st["rounds"]],
                   round_inst=[rd["instances"] for rd in st["rounds"]],
                   round_types=[rd["types"] for rd in st["rounds"]],
                   failed_groups=st["failed_groups"], groups=st["groups"], group_max=st["group_max"],
                   sigbits=st["sigbits_max"], sigbound=st.get("sigbits_bound"), lookups=st["lookups_sig_max"],
                   passes=st["sig_radix_passes_max"], types_nt=st["types_nonterminal"], types_t=st["types_terminal"],
                   table_entries=st["table_entries"], peak=st["peak_live_items"], batches=st["batches"],
                   batch_max=st["batch_size_max"], term_words=st["term_words"], ties=st["term_ties"],
                   mults=st["multiplications"], item_passes=st["sig_radix_item_passes"] + st.get("term_radix_item_passes", 0),
                   counter_inits=st["sig_radix_counter_inits"] + st.get("term_radix_counter_inits", 0),
                   codebits=st["codebits_max"], code_lookups=st["lookups_code_max"])
    elif st["branch"].startswith("terminal"):
        res.update(ties=st.get("term_ties", 0), codebits=st["codebits_max"], code_lookups=st["lookups_code_max"],
                   passes=st["term_radix_passes_max"], table_entries=st["table_entries"])
    return res


def main():
    from multiprocessing import Pool
    quick = "--quick" in sys.argv
    tasks = []
    seed = 1000
    fams = list(F.MASKED_FAMILIES) + ["complete-trie"]
    small_ns = (16, 17, 100, 256, 1000) if quick else (16, 17, 100, 256, 1000, 4096)
    for n in small_ns:
        for rho in regimes(n):
            for style in STYLES:
                for fam in fams:
                    for oracle in ("even", "uneven"):
                        seed += 1
                        tasks.append((seed, n, rho, style, fam, oracle))
    if not quick:
        for n in (16384, 65536):
            lg = math.log2(n)
            for rho in (int(lg) + 4, int(lg) + 5, int(3 * lg), int(16 * lg) + 1, int(100 * lg), math.ceil(lg ** 3) - 1):
                for style in ("uniform", "clustered", "bottom"):
                    for fam in ("uniform-on-M", "shared-prefix", "low-bits", "per-scale"):
                        seed += 1
                        tasks.append((seed, n, rho, style, fam, "even" if seed % 2 else "uneven"))
    print(f"{len(tasks)} runs", flush=True)
    t0 = time.time()
    with Pool(10) as pool:
        results = pool.map(work, tasks, chunksize=4)
    print(f"all {len(results)} outputs equal sorted(input); all assertions held; wall time {time.time() - t0:.0f}s")
    # ---- summary by (n aimed, branch, K)
    groups = {}
    for r in results:
        key = (r["n_words"], r["branch"], r.get("K") if r["branch"] == "rounds" else None)
        groups.setdefault(key, []).append(r)
    print("\nBy number of words, branch and K (SPEC parameters):")
    for key in sorted(groups, key=lambda k: (k[0], k[1], k[2] or 0)):
        rs = groups[key]
        n_words, branch, K = key
        line = f"  n_words={n_words:6d} branch={branch:16s}"
        if branch == "rounds":
            rmax = max(r["rounds"] for r in rs)
            hist = {}
            for r in rs:
                hist[r["rounds"]] = hist.get(r["rounds"], 0) + 1
            line += (f" K={K} runs={len(rs):4d} rho={min(r['rho'] for r in rs)}..{max(r['rho'] for r in rs)}"
                     f" g={sorted({r['g'] for r in rs})} m={min(r['m'] for r in rs)}..{max(r['m'] for r in rs)}"
                     f" ell={min(r['ell'] for r in rs)}..{max(r['ell'] for r in rs)}"
                     f" rounds used={dict(sorted(hist.items()))}"
                     f" max words/round/n={max(max(r['round_words']) / r['n'] for r in rs):.2f}"
                     f" max sum(words over rounds)/n={max(sum(r['round_words']) / r['n'] for r in rs):.2f}"
                     f" term words/n<= {max(r['term_words'] / r['n'] for r in rs):.2f}"
                     f" sigbits<= {max(r['sigbits'] for r in rs)} (bound {max(r['sigbound'] or 0 for r in rs):.0f})"
                     f" lookups/sig<= {max(r['lookups'] for r in rs)}"
                     f" radix passes<= {max(r['passes'] for r in rs)}"
                     f" types<= {max(r['types_nt'] for r in rs)}+{max(r['types_t'] for r in rs)}"
                     f" table entries<= {max(r['table_entries'] for r in rs)}"
                     f" peak live/sqrt(n)<= {max(r['peak'] / math.sqrt(r['n']) for r in rs):.1f}"
                     f" failed groups={sum(r['failed_groups'] for r in rs)}/{sum(r['groups'] for r in rs)}"
                     f" ties={sum(r['ties'] for r in rs)}")
        else:
            line += f" runs={len(rs):4d} rho={min(r['rho'] for r in rs)}..{max(r['rho'] for r in rs)}"
            if branch.startswith("terminal"):
                line += (f" codebits<= {max(r['codebits'] for r in rs)} lookups/code<= {max(r['code_lookups'] for r in rs)}"
                         f" radix passes<= {max(r['passes'] for r in rs)} ties={sum(r['ties'] for r in rs)}")
        print(line)
    # ---- the largest runs individually
    print("\nRuns with n_words >= 16384:")
    for r in results:
        if r["n_words"] >= 16384:
            extra = ""
            if r["branch"] == "rounds":
                extra = (f" K={r['K']} g={r['g']} m={r['m']} ell={r['ell']} rounds={r['rounds']} words/round={r['round_words']}"
                         f" inst/round={r['round_inst']} types/round={r['round_types']} sigbits={r['sigbits']} lookups={r['lookups']}"
                         f" passes={r['passes']} failed={r['failed_groups']}/{r['groups']} term_words={r['term_words']} ties={r['ties']}"
                         f" mult/n={r['mults'] / r['n']:.2f} radix item-passes/n={r['item_passes'] / r['n']:.1f}"
                         f" counter inits/n={r['counter_inits'] / r['n']:.1f} peak={r['peak']} tables={r['table_entries']}")
            print(f"  n={r['n']:6d} rho={r['rho']:5d} w={r['w']:6d} {r['style']:10s} {r['fam']:14s} {r['oracle']:6s} "
                  f"{r['branch']:16s}{extra} [{r['time']:.1f}s]")


if __name__ == "__main__":
    main()
