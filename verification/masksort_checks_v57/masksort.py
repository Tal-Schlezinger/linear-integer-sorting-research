"""MASKSORT -- reference implementation of the algorithm of SPEC.md (v57), Theorem O.

Logic and operation counts only: Python integers stand for w-bit words, wall-clock time means
nothing.  Everything the SPEC asks for is implemented literally:

  step 0   deduplication by hashing (a Python dict stands for the hash table), mergesort below n_0
  step 1   rho <= log n + 4: the whole set is ONE terminal instance with range [-1, w)
  step 2   rho >= (log n)^3: black box BB2 (NOT implemented; a stand-in or a bypass, see Params.bb2)
  step 3   K, g = 2^K, m = n^(1/g), ell; BB1 (Han-Thorup splitting) is an ORACLE (oracle_split)
  step 4   instances (group id, range [lo, hi), words) with the invariants (I1), (I2)
  step 5   rounds: cuts at the quantiles of the mask positions, symbols = windows of beta_(-1)(x)
           read through chunked lookup tables (dictionaries keyed on masked chunks), ONE real stable
           LSD radix sort of (instance id, signature) for all instances of the round, the adjacent-pair
           VERIFY, group failure (the group leaves and is mergesorted), compressed tries, the minimum
           trick, new instances with their ranges
  step 6   terminal instances: side bit and code (chunk tables), ONE radix sort of
           (instance id, side, code), one comparison per tie
  step 7   unwinding by trie traversals, concatenation, multiplicities
  step 8   batches of total size in [sqrt n, 2 sqrt n), radix digits of floor(log n / 2) bits,
           tables shared by all batches

With Params.checks (default True) every run asserts: (I1), (I2), Proposition R (1)-(4),
Proposition T, the position recurrence, the signature length, the item-count bound, and that a
collision can only happen in a window that is NOT truncated.

How the two-word value beta_(-1)(x) is held (SPEC "Conventions"): one double-word product a*x is
formed; H = its high word = beta_0(x) and b0 = the top bit of its low word.  Then
beta_(-1)(x) = 2H + b0 (w+1 bits).  Bit w+1 of beta_(-1)(x) is identically 0; a window that
reaches it (only window 1 of a range with hi = w) keeps a constant 0 there and the tables never
look at it.  Bit 0 of beta_(-1)(x) (only the lowest bit of the last window of a range with
lo = -1) is b0 and is OR-ed in after the table lookup.  All table keys are single words (H AND
chunk mask).
"""
import math
import random
from bisect import bisect_left
from dataclasses import dataclass
from typing import Optional


# ----------------------------------------------------------------------------- primitives
def msb(z):
    return z.bit_length() - 1


def popcount(z):
    return z.bit_count()


def iroot(n, g):
    """floor(n ** (1/g)) in exact integer arithmetic."""
    if g <= 1:
        return n
    if g >= n.bit_length():
        return 1 if n >= 1 else 0
    hi = 1
    while hi ** g <= n:
        hi *= 2
    lo = hi // 2
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if mid ** g <= n:
            lo = mid
        else:
            hi = mid
    return lo


def mergesort(a, st=None):
    """Plain bottom-up mergesort (the comparison-based fallback of the SPEC)."""
    src = list(a)
    n = len(src)
    comps = 0
    width = 1
    while width < n:
        dst = []
        for i in range(0, n, 2 * width):
            mid = min(i + width, n)
            end = min(i + 2 * width, n)
            p, q = i, mid
            while p < mid and q < end:
                comps += 1
                if src[q] < src[p]:
                    dst.append(src[q])
                    q += 1
                else:
                    dst.append(src[p])
                    p += 1
            if p < mid:
                dst.extend(src[p:mid])
            if q < end:
                dst.extend(src[q:end])
        src = dst
        width *= 2
    if st is not None:
        st["mergesort_comparisons"] = st.get("mergesort_comparisons", 0) + comps
    return src


def lsd_radix_sort(keys, total_bits, d, st=None, tag="radix"):
    """Stable LSD radix sort (counting sort per digit, 2^d counters) of the indices
    0..len(keys)-1 by keys[i] < 2^total_bits.  Returns the sorted index list."""
    n = len(keys)
    order = list(range(n))
    size = 1 << d
    mask = size - 1
    passes = 0
    shift = 0
    while shift < total_bits:
        cnt = [0] * size
        digs = [(keys[i] >> shift) & mask for i in order]
        for dg in digs:
            cnt[dg] += 1
        tot = 0
        for v in range(size):
            c = cnt[v]
            cnt[v] = tot
            tot += c
        out = [0] * n
        for i, dg in zip(order, digs):
            p = cnt[dg]
            out[p] = i
            cnt[dg] = p + 1
        order = out
        shift += d
        passes += 1
    if st is not None:
        st[tag + "_calls"] = st.get(tag + "_calls", 0) + 1
        st[tag + "_passes_max"] = max(st.get(tag + "_passes_max", 0), passes)
        st[tag + "_item_passes"] = st.get(tag + "_item_passes", 0) + passes * n
        st[tag + "_counter_inits"] = st.get(tag + "_counter_inits", 0) + passes * size
    return order


# ----------------------------------------------------------------------------- BB1 oracle
def oracle_split(D, m, rng, mode="even"):
    """ORACLE for BB1 (Han-Thorup Theorem 7 applied recursively K times): an ordered partition of
    the distinct words D into groups of at most m words.  It sorts and cuts; the words of each
    group are then shuffled, so the algorithm gets no order information inside a group.
    mode 'even'  : consecutive runs of exactly m words (the last may be shorter)
    mode 'uneven': adversarial, irregular run lengths in [1, m] (many singletons, some full runs)
    mode callable: a function (sorted list, m, rng) -> list of run lengths."""
    s = sorted(D)
    n = len(s)
    m = max(1, m)
    if callable(mode):
        sizes = list(mode(s, m, rng))
    elif mode == "even":
        sizes = [m] * (n // m) + ([n % m] if n % m else [])
    elif mode == "uneven":
        sizes = []
        left = n
        while left > 0:
            r = rng.random()
            if r < 0.25:
                sz = 1
            elif r < 0.45:
                sz = m
            elif r < 0.60:
                sz = min(m, 2)
            elif r < 0.75:
                sz = max(1, m - 1)
            else:
                sz = rng.randint(1, m)
            sz = min(sz, left)
            sizes.append(sz)
            left -= sz
    else:
        raise ValueError(mode)
    assert sum(sizes) == n and all(1 <= z <= m for z in sizes)
    groups = []
    pos = 0
    for z in sizes:
        grp = s[pos:pos + z]
        rng.shuffle(grp)
        groups.append(grp)
        pos += z
    return groups


# ----------------------------------------------------------------------------- parameters
@dataclass
class Params:
    """Overrides.  None = the value prescribed by SPEC.md."""
    n0: int = 16                     # below n0 distinct words: mergesort (SPEC step 0)
    T: Optional[int] = None          # terminal threshold; SPEC: floor(log2 n) + 4
    g: Optional[int] = None          # fan-out; SPEC: 2^K, K = ceil(sqrt(log2(rho/log2 n)))
    m: Optional[int] = None          # group size cap handed to the BB1 oracle; SPEC: floor(n^(1/g))
    ell: Optional[int] = None        # window width; SPEC: ceil(4 log m) + ceil(log(rho+2)) + 7
    b: Optional[int] = None          # table chunk size; SPEC: floor(log2(n)/4)
    d: Optional[int] = None          # radix digit bits; SPEC: floor(log2(n)/2)
    batch_min: Optional[int] = None  # a batch is closed when it holds >= this many words; SPEC: sqrt(n)
    bb2: str = "oracle"              # step 2: 'oracle' = stand-in sort (counted), 'bypass' = go on with step 3
    oracle: object = "even"          # BB1 oracle mode: 'even', 'uneven' or a callable
    checks: bool = True              # assert (I1), (I2), R, T, recurrence, lengths, counts


class Resolved:
    __slots__ = ("n", "lg", "rho", "T", "K", "g", "m", "ell", "b", "d", "batch_min", "natural", "K_bound")


def natural_K(rho, lg):
    """K = ceil(sqrt(log2(rho/lg))) for rho/lg > 1: the least K >= 1 with 2^(K^2) * lg >= rho."""
    K = 1
    while (1 << (K * K)) * lg < rho:
        K += 1
    return K


def resolve(n, rho, P):
    R = Resolved()
    R.n, R.rho = n, rho
    fl = n.bit_length() - 1                       # floor(log2 n)
    R.lg = lg = math.log2(n) if n >= 2 else 1.0
    R.T = (fl + 4) if P.T is None else P.T        # rho' <= log n + 4  <=>  rho' <= floor(log n) + 4
    R.natural = (P.T is None and P.g is None and P.m is None and P.ell is None and P.b is None
                 and P.d is None and P.batch_min is None)
    R.K = None
    if rho > R.T and n >= 2:
        R.K = natural_K(rho, lg) if rho > lg else 1
    R.g = P.g if P.g is not None else (2 ** R.K if R.K is not None else 2)
    R.m = P.m if P.m is not None else iroot(n, R.g)
    if P.ell is not None:
        R.ell = P.ell
    elif P.m is not None:                         # SPEC formula with the group cap actually in force
        R.ell = math.ceil(4 * math.log2(max(2, min(R.m, n)))) + (rho + 1).bit_length() + 7
    else:
        R.ell = math.ceil(4 * lg / R.g) + (rho + 1).bit_length() + 7   # ceil(4 log m)+ceil(log(rho+2))+7
    R.b = P.b if P.b is not None else max(1, fl // 4)
    R.d = P.d if P.d is not None else max(1, fl // 2)
    R.batch_min = P.batch_min if P.batch_min is not None else (math.isqrt(n - 1) + 1 if n > 1 else 1)
    # worst case of the position recurrence rho_(j+1) <= ceil(rho_j / g) + 1
    kb, r = 0, rho
    while r > R.T:
        r2 = -(-r // R.g) + 1
        if r2 >= r:
            kb = None            # no strict progress in positions (only possible with overrides)
            break
        r = r2
        kb += 1
    R.K_bound = kb
    return R


# ----------------------------------------------------------------------------- types (window tree)
class TypeInfo:
    __slots__ = ("lo", "hi", "rho", "terminal", "depth",
                 # non-terminal
                 "c", "G", "t", "ells", "nat", "offs", "sigbits", "chunks", "sym_of_bit", "child",
                 # terminal
                 "lo_", "codebits")


def _deposit_table(positions_desc):
    """Lemma 2 of the paper: all 2^r deposits of an r-bit value into the given positions."""
    r = len(positions_desc)
    table = {}
    for v in range(1 << r):
        pat = 0
        for j, p in enumerate(positions_desc):
            if (v >> (r - 1 - j)) & 1:
                pat |= 1 << p
        table[pat] = v
    return table


class TypeCache:
    """All table sets.  A type is a node (lo, hi) of the window tree; it depends only on
    (M, w, T, g, ell, b), never on the data or on the multiplier, so it is shared by all batches."""

    def __init__(self, M, w, T, g, ell, b):
        self.M, self.w, self.T, self.g, self.ell, self.b = M, w, T, g, ell, b
        self.pos = [p for p in range(M.bit_length()) if (M >> p) & 1]     # ascending
        self.types = {}
        self.table_entries = 0
        self.tables = 0
        self.n_nonterminal = 0
        self.n_terminal = 0
        self.lookups_sig_max = 0
        self.lookups_code_max = 0
        self.sigbits_max = 0
        self.codebits_max = 0

    def get(self, lo, hi, depth=0):
        key = (lo, hi)
        ty = self.types.get(key)
        if ty is None:
            ty = self._make(lo, hi, depth)
            self.types[key] = ty
        return ty

    def _make(self, lo, hi, depth):
        w, b, g, ell = self.w, self.b, self.g, self.ell
        pos = self.pos
        i0 = bisect_left(pos, lo)
        i1 = bisect_left(pos, hi)
        rho = i1 - i0
        ty = TypeInfo()
        ty.lo, ty.hi, ty.rho, ty.depth = lo, hi, rho, depth
        q = pos[i0:i1][::-1]                      # q[0] = q_1 > q[1] = q_2 > ...
        if rho <= self.T:
            # ---- terminal type: code on M cap [lo', hi), chunks of b positions
            ty.terminal = True
            ty.lo_ = max(lo, 0)
            ty.codebits = rho
            ty.chunks = []
            for c0 in range(0, rho, b):
                ch = q[c0:c0 + b]
                cm = 0
                for p in ch:
                    cm |= 1 << p
                ty.chunks.append((cm, _deposit_table(ch), len(ch)))
                self.table_entries += 1 << len(ch)
                self.tables += 1
            self.n_terminal += 1
            self.lookups_code_max = max(self.lookups_code_max, len(ty.chunks))
            self.codebits_max = max(self.codebits_max, rho)
            return ty
        # ---- non-terminal type: cuts at the quantiles of the mask positions
        ty.terminal = False
        c = -(-rho // g)                          # ceil(rho'/g)
        G = -(-rho // c)                          # ceil(rho'/c) <= g
        assert 1 <= G <= g
        t = [hi] + [q[i * c - 1] for i in range(1, G)] + [lo]          # t[0] = hi, t[1..G]
        assert all(t[i - 1] > t[i] for i in range(1, G + 1))
        # M cap [t_i, t_(i-1)) has exactly c positions for i < G and between 1 and c for i = G
        for i in range(1, G + 1):
            cnt = bisect_left(pos, t[i - 1]) - bisect_left(pos, t[i])
            assert (cnt == c) if i < G else (1 <= cnt <= c)
        nat = [None] + [hi - t[1] + 1] + [t[i - 1] - t[i] for i in range(2, G + 1)]
        ells = [None] + [min(ell, nat[i]) for i in range(1, G + 1)]
        assert all(e >= 1 for e in ells[1:])
        # windows: bits [t_i + 1, t_i + 1 + ell_i) of beta_(-1)(x); disjoint and descending
        sel = []
        for i in range(1, G + 1):
            sel.extend(range(t[i] + ells[i], t[i], -1))
        assert all(x > y for x, y in zip(sel, sel[1:])), "windows are not disjoint"
        assert sel[0] <= w + 1 and sel[-1] >= 0
        sigbits = len(sel)
        assert sigbits == sum(ells[1:]) and sigbits <= g * ell
        offs = [None] * (G + 1)
        tot = 0
        for i in range(G, 0, -1):
            offs[i] = tot
            tot += ells[i]
        sob = [0] * sigbits
        for i in range(1, G + 1):
            for bb in range(offs[i], offs[i] + ells[i]):
                sob[bb] = i
        chunks = []
        for c0 in range(0, sigbits, b):
            ch = sel[c0:c0 + b]                   # positions in beta_(-1) coordinates, descending
            real = [p - 1 for p in ch if 1 <= p <= w]      # bits of H = beta_0(x) (one word)
            has_b0 = (ch[-1] == 0)                # bit 0 of beta_(-1): top bit of the low product word
            cm = 0
            for p in real:
                cm |= 1 << p
            tab = _deposit_table(real)
            if has_b0:
                tab = {k: v << 1 for k, v in tab.items()}
            chunks.append((cm, tab, len(ch), has_b0))
            self.table_entries += len(tab)
            self.tables += 1
        ty.c, ty.G, ty.t, ty.ells, ty.nat, ty.offs = c, G, t, ells, nat, offs
        ty.sigbits, ty.chunks, ty.sym_of_bit = sigbits, chunks, sob
        ty.child = [None, (t[1], hi)] + [(t[i], min(hi, t[i - 1] + 1)) for i in range(2, G + 1)]
        self.n_nonterminal += 1
        self.lookups_sig_max = max(self.lookups_sig_max, len(chunks))
        self.sigbits_max = max(self.sigbits_max, sigbits)
        return ty


_SHARED_CACHES = {}


def shared_cache(M, w, T, g, ell, b):
    key = (M, w, T, g, ell, b)
    tc = _SHARED_CACHES.get(key)
    if tc is None:
        if len(_SHARED_CACHES) > 4096:
            _SHARED_CACHES.clear()
        tc = _SHARED_CACHES[key] = TypeCache(M, w, T, g, ell, b)
    return tc


# ----------------------------------------------------------------------------- instances and tries
class Inst:
    __slots__ = ("gid", "ty", "words", "back", "depth", "root", "order", "nodes")

    def __init__(self, gid, ty, words, back, depth):
        self.gid, self.ty, self.words, self.back, self.depth = gid, ty, words, back, depth
        self.root = None       # trie root: a word index (leaf) or a Node
        self.order = None      # word indices in increasing order of the words
        self.nodes = None


class Node:
    """Branching node of a compressed signature trie.  depth = number of leading symbols shared by
    all its leaves; its children differ at symbol depth + 1."""
    __slots__ = ("depth", "kids", "rep", "min_k", "sub")

    def __init__(self, depth, first_kid, rep):
        self.depth = depth
        self.kids = [first_kid]      # each kid: int (word index = leaf) or Node
        self.rep = rep               # word index of one leaf below (the leftmost)
        self.min_k = None            # index in kids of the child with the smallest representative
        self.sub = None              # the new instance (all other representatives)


class GroupFailure(Exception):
    pass


# ----------------------------------------------------------------------------- MASKSORT
class MaskSort:
    def __init__(self, M, w, params=None, rng=None, a=None, share_tables=False):
        assert w >= 1 and 0 <= M < (1 << w)
        self.M, self.w = M, w
        self.P = params or Params()
        self.rng = rng or random.Random(0)
        self.a_fixed = a
        self.share_tables = share_tables
        self.rho = popcount(M)
        self.st = {}

    # ------------------------------------------------------------------ top level
    def sort(self, words):
        """Returns the sorted list (with multiplicities).  self.st holds the statistics."""
        P, w, M, rho = self.P, self.w, self.M, self.rho
        st = self.st = dict(n_words=len(words), w=w, rho=rho)
        # ---- step 0: deduplicate by hashing, keep multiplicities
        counts = {}
        for x in words:
            assert 0 <= x < (1 << w) and (x & ~M) == 0, "input word is not zero outside M"
            counts[x] = counts.get(x, 0) + 1
        D = list(counts)
        n = len(D)
        st["n"] = n
        if n < max(1, P.n0) or n < 2:
            st["branch"] = "mergesort(n<n0)"
            out = mergesort(D, st)
            return self._restore(out, counts)
        assert w >= math.log2(n) - 1e-9, "the word RAM needs w >= log n"
        R = self.R = resolve(n, rho, P)
        st.update(T=R.T, g=R.g, K=R.K, m=R.m, ell=R.ell, b=R.b, d=R.d, natural=R.natural,
                  K_bound=R.K_bound)
        if self.share_tables:
            self.tc = shared_cache(M, w, R.T, R.g, R.ell, R.b)
        else:
            self.tc = TypeCache(M, w, R.T, R.g, R.ell, R.b)
        root_ty = self.tc.get(-1, w, 0)
        # ---- step 1: rho <= log n + 4 -> the whole set is one terminal instance, range [-1, w)
        if root_ty.terminal:
            st["branch"] = "terminal(step1)"
            inst = Inst(0, root_ty, D, None, 0)
            self.a = None
            self._terminal_step([inst])
            out = [D[j] for j in inst.order]
            self._finish_stats()
            return self._restore(out, counts)
        # ---- step 2: rho >= (log n)^3 -> BB2 (black box, not implemented)
        if rho >= R.lg ** 3:
            st["bb2_condition"] = True
            if P.bb2 == "oracle":
                st["branch"] = "BB2(stand-in)"
                return self._restore(sorted(D), counts)
            assert P.bb2 == "bypass"
        # ---- step 3: splitting oracle, window width, one multiplier for all rounds
        st["branch"] = "rounds"
        if R.natural:
            assert R.g == 2 ** R.K and (rho >= R.lg ** 3 or 1 < rho / R.lg < R.lg ** 2)
            assert R.g ** R.K * R.lg >= rho                        # g^K >= p
            assert R.m * R.m <= n                                  # m <= sqrt(n)
        groups = oracle_split(D, R.m, self.rng, P.oracle)
        if P.checks:
            assert sum(len(gr) for gr in groups) == n
            assert all(1 <= len(gr) <= max(1, R.m) for gr in groups)
            assert all(max(g1) < min(g2) for g1, g2 in zip(groups, groups[1:]))
        st["groups"] = len(groups)
        st["group_max"] = max(len(gr) for gr in groups)
        if self.a_fixed is not None:
            self.a = self.a_fixed
        else:
            self.a = self.rng.randrange(1 << (w - 1), 1 << w)
        assert (1 << (w - 1)) <= self.a < (1 << w)
        st["a"] = self.a
        # ---- step 8: batches of total size in [sqrt n, 2 sqrt n)
        batches = []
        cur, tot = [], 0
        for gi, gr in enumerate(groups):
            cur.append(gi)
            tot += len(gr)
            if tot >= R.batch_min:
                batches.append(cur)
                cur, tot = [], 0
        if cur:
            batches.append(cur)
        sizes = [sum(len(groups[gi]) for gi in bt) for bt in batches]
        st["batches"] = len(batches)
        st["batch_size_min_but_last"] = min(sizes[:-1]) if len(sizes) > 1 else None
        st["batch_size_max"] = max(sizes)
        st["batch_size_last"] = sizes[-1]
        if R.natural:
            sq = math.sqrt(n)
            assert all(sq <= z < 2 * sq for z in sizes[:-1]) and sizes[-1] < 2 * sq
        st["rounds"] = []                 # per round index: aggregated over the batches
        st["rounds_max"] = 0
        st["failed_groups"] = 0
        st["failed_words"] = 0
        st["failures_identical_sig"] = 0
        st["failures_class_check"] = 0
        st["peak_live_items"] = 0
        st["multiplications"] = 0
        st["sig_lookups"] = 0
        st["trie_nodes"] = 0
        st["term_instances"] = 0
        st["term_words"] = 0
        st["term_ties"] = 0
        out = []
        for bt in batches:
            for part in self._process_batch(groups, bt):
                out.extend(part)
        self._finish_stats()
        if R.natural:
            assert st["rounds_max"] <= R.K, "more than K rounds with the prescribed parameters"
            assert R.K_bound is not None and R.K_bound <= R.K
        if R.K_bound is not None:
            assert st["rounds_max"] <= R.K_bound
        return self._restore(out, counts)

    def _restore(self, out, counts):
        res = []
        for v in out:
            res.extend([v] * counts[v])
        return res

    def _finish_stats(self):
        st, tc, R = self.st, self.tc, self.R
        st["types_nonterminal"] = tc.n_nonterminal
        st["types_terminal"] = tc.n_terminal
        st["tables"] = tc.tables
        st["table_entries"] = tc.table_entries
        st["sigbits_max"] = tc.sigbits_max
        st["codebits_max"] = tc.codebits_max
        st["lookups_sig_max"] = tc.lookups_sig_max
        st["lookups_code_max"] = tc.lookups_code_max
        for j, rd in enumerate(st.get("rounds", [])):
            if isinstance(rd["types"], set):
                rd["types"] = len(rd["types"])
            assert rd["types"] <= R.g ** j, "more than g^(j-1) types in round j"
        # signature length (SPEC): at most g*ell, and at most 4 log n + g(3 loglog n + 10)
        assert tc.sigbits_max <= R.g * R.ell
        if R.natural and st.get("branch") == "rounds" and R.rho < R.lg ** 3:
            bound = 4 * R.lg + R.g * (3 * math.log2(R.lg) + 10)
            st["sigbits_bound"] = bound
            assert tc.sigbits_max <= bound + 1e-9
        assert tc.codebits_max <= max(R.T, 0)

    # ------------------------------------------------------------------ one batch (steps 4-7)
    def _process_batch(self, groups, bt):
        P, R, st, tc, w = self.P, self.R, self.st, self.tc, self.w
        chk = P.checks
        failed = set()
        roots = {}
        current = []
        for gi in bt:
            inst = Inst(gi, tc.get(-1, w, 0), groups[gi], None, 0)
            if chk:
                self._check_instance(inst, None)
            roots[gi] = inst
            current.append(inst)
        batch_words = sum(len(i.words) for i in current)
        levels = []          # levels[j] = instances processed in round j+1 (surviving groups only)
        terminals = []
        live = batch_words
        rnd = 0
        prev_words = None
        prev_big = None
        while True:
            active = []
            for inst in current:
                (terminals if inst.ty.terminal else active).append(inst)
            if not active:
                break
            rnd += 1
            words_in = sum(len(i.words) for i in active)
            big = sum(1 for i in active if len(i.words) >= 2)
            if prev_words is not None:
                # item-count bound: words never grow from one round to the next
                assert words_in <= prev_words - prev_big
            new = self._round(active, failed)
            surv = [i for i in active if i.gid not in failed]
            new = [s for s in new if s.gid not in failed]
            new_words = sum(len(s.words) for s in new)
            # Proposition R(3)
            assert new_words <= words_in - big
            assert new_words == sum(len(i.words) - 1 for i in surv)
            while len(st["rounds"]) < rnd:
                st["rounds"].append(dict(words=0, instances=0, instances_ge2=0, new_words=0, new_instances=0,
                                         types=set(), max_rho=0, max_inst=0))
            rd = st["rounds"][rnd - 1]
            rd["words"] += words_in
            rd["instances"] += len(active)
            rd["instances_ge2"] += big
            rd["new_words"] += new_words
            rd["new_instances"] += len(new)
            rd["types"].update((i.ty.lo, i.ty.hi) for i in active)
            rd["max_rho"] = max(rd["max_rho"], max(i.ty.rho for i in active))
            rd["max_inst"] = max(rd["max_inst"], max(len(i.words) for i in active))
            st["multiplications"] += words_in
            levels.append(surv)
            live += new_words + sum(len(i.nodes) for i in surv)
            prev_words, prev_big = words_in, big
            current = new
        st["rounds_max"] = max(st["rounds_max"], rnd)
        st["peak_live_items"] = max(st["peak_live_items"], live)
        # ---- step 6: all terminal instances of the batch together
        terminals = [i for i in terminals if i.gid not in failed]
        if terminals:
            tw = sum(len(i.words) for i in terminals)
            assert tw <= batch_words, "terminal words exceed the batch size"
            self._terminal_step(terminals)
        # ---- step 7: unwind the rounds in reverse order
        for surv in reversed(levels):
            for inst in surv:
                if inst.gid in failed:
                    continue
                self._unwind(inst)
        res = []
        for gi in bt:
            if gi in failed:
                st["failed_groups"] += 1
                st["failed_words"] += len(groups[gi])
                res.append(mergesort(groups[gi], st))            # the group left the algorithm
            else:
                inst = roots[gi]
                res.append([inst.words[j] for j in inst.order])
        return res

    # ------------------------------------------------------------------ step 5: one round
    def _round(self, active, failed):
        P, R, st, w, a = self.P, self.R, self.st, self.w, self.a
        chk = P.checks
        maxsig = max(i.ty.sigbits for i in active)
        keys = []
        rH = []
        rb0 = []
        base_of = []
        wm1 = w - 1
        for iid, inst in enumerate(active):
            chunks = inst.ty.chunks
            hi_bits = iid << maxsig
            base_of.append(len(keys))
            st["sig_lookups"] += len(chunks) * len(inst.words)
            for x in inst.words:
                prod = a * x                      # ONE double-word product per word and round
                H = prod >> w                     # high word  = beta_0(x)
                b0 = (prod >> wm1) & 1            # top bit of the low word = bit 0 of beta_(-1)(x)
                sig = 0
                for cm, tab, nb, hb in chunks:    # O(1) table lookups, keys are single words
                    v = tab[H & cm]
                    if hb:
                        v |= b0
                    sig = (sig << nb) | v
                keys.append(hi_bits | sig)
                rH.append(H)
                rb0.append(b0)
        ibits = max(1, (len(active) - 1).bit_length())
        order = lsd_radix_sort(keys, maxsig + ibits, R.d, st, "sig_radix")
        sigmask = (1 << maxsig) - 1
        new = []
        pos = 0
        for iid, inst in enumerate(active):
            k = len(inst.words)
            seg = order[pos:pos + k]
            pos += k
            if chk:
                assert all(keys[r] >> maxsig == iid for r in seg)
            if inst.gid in failed:
                continue
            base = base_of[iid]
            try:
                self._verify_and_build(inst, seg, base, keys, rH, rb0, sigmask, new)
            except GroupFailure:
                failed.add(inst.gid)             # the whole group leaves the algorithm
                continue
            if chk:
                self._check_R1(inst, base, keys, rH, rb0, sigmask)
        return new

    def _cls(self, ty, L, H, b0):
        """beta_(t_L)(x) from the two-word value (H, b0)."""
        tL = ty.t[L]
        return (H >> tL) if tL >= 0 else ((H << 1) | b0)

    def _verify_and_build(self, inst, seg, base, keys, rH, rb0, sigmask, new):
        P, R, st, tc = self.P, self.R, self.st, self.tc
        ty = inst.ty
        G, t, sob = ty.G, ty.t, ty.sym_of_bit
        k = len(seg)
        # ---- VERIFY on adjacent pairs of the sorted signatures
        lcp = []
        prev = seg[0]
        for r in seg[1:]:
            xr = keys[prev] ^ keys[r]
            if xr == 0:
                L = G                                         # identical signatures: (L < G) fails
                if P.checks:
                    self._check_failure(ty, L, prev, r, keys, rH, rb0, sigmask)
                st["failures_identical_sig"] += 1
                raise GroupFailure()
            L = sob[msb(xr)] - 1                              # agree on exactly the first L symbols
            if L >= 1 and ((rH[prev] ^ rH[r]) >> t[L]) != 0:  # beta_(t_L)(x) != beta_(t_L)(x')
                if P.checks:
                    self._check_failure(ty, L, prev, r, keys, rH, rb0, sigmask)
                st["failures_class_check"] += 1
                raise GroupFailure()
            lcp.append(L)
            prev = r
        # ---- compressed trie of the signatures (stack construction from the LCP array)
        nodes = []
        stack = []
        last = seg[0] - base                                  # a leaf = the word's index in inst.words
        for idx in range(1, k):
            L = lcp[idx - 1]
            while stack and stack[-1].depth > L:
                nd = stack.pop()
                nd.kids.append(last)
                last = nd
            if stack and stack[-1].depth == L:
                stack[-1].kids.append(last)
            else:
                nd = Node(L, last, last if isinstance(last, int) else last.rep)
                stack.append(nd)
                nodes.append(nd)
            last = seg[idx] - base
        while stack:
            nd = stack.pop()
            nd.kids.append(last)
            last = nd
        inst.root = last
        inst.nodes = nodes
        st["trie_nodes"] += len(nodes)
        # ---- one new instance per branching node: representatives of the children, minimum removed
        words = inst.words
        for nd in nodes:
            i = nd.depth + 1                                  # the children differ at symbol i
            reps = [kd if isinstance(kd, int) else kd.rep for kd in nd.kids]
            mk = 0
            mw = words[reps[0]]
            for kk in range(1, len(reps)):                    # linear scan for the smallest representative
                xw = words[reps[kk]]
                if xw < mw:
                    mw, mk = xw, kk
            lo2, hi2 = ty.child[i]
            sub = Inst(inst.gid, tc.get(lo2, hi2, inst.depth + 1),
                       [words[reps[kk]] for kk in range(len(reps)) if kk != mk],
                       [kk for kk in range(len(reps)) if kk != mk], inst.depth + 1)
            nd.min_k = mk
            nd.sub = sub
            new.append(sub)
            if P.checks:
                self._check_instance(sub, ty)
                self._check_node(inst, nd, base, rH, rb0)
        if P.checks:
            assert sum(len(nd.kids) - 1 for nd in nodes) == k - 1

    # ------------------------------------------------------------------ step 6: terminal instances
    def _terminal_step(self, terms):
        P, R, st = self.P, self.R, self.st
        chk = P.checks
        maxcode = max(i.ty.codebits for i in terms)
        keys = []
        for iid, inst in enumerate(terms):
            ty = inst.ty
            hi = ty.hi
            chunks = ty.chunks
            words = inst.words
            xmin = words[0]
            for x in words:                                   # linear scan for min X
                if x < xmin:
                    xmin = x
            basehi = xmin >> hi
            pre = iid << 1
            st["code_lookups"] = st.get("code_lookups", 0) + len(chunks) * len(words)
            for x in words:
                side = (x >> hi) - basehi                     # 0 or 1 by (I1)
                code = 0
                for cm, tab, nb in chunks:                    # O(1) table lookups
                    code = (code << nb) | tab[x & cm]
                keys.append(((pre | side) << maxcode) | code)
            if chk:
                self._check_T(inst, xmin)
        ibits = max(1, (len(terms) - 1).bit_length())
        order = lsd_radix_sort(keys, maxcode + 1 + ibits, R.d, st, "term_radix")
        pos = 0
        ties = 0
        for inst in terms:
            k = len(inst.words)
            seg = order[pos:pos + k]
            base = pos                                        # records of an instance are contiguous
            words = inst.words
            idx = [r - base for r in seg]
            # one comparison per tie: at most two words share a key (Proposition T)
            j = 0
            while j + 1 < k:
                if keys[seg[j]] == keys[seg[j + 1]]:
                    ties += 1
                    assert j + 2 >= k or keys[seg[j + 2]] != keys[seg[j]], "three words share an F-value"
                    if words[idx[j]] > words[idx[j + 1]]:
                        idx[j], idx[j + 1] = idx[j + 1], idx[j]
                    j += 2
                else:
                    j += 1
            inst.order = idx
            pos += k
            if chk:
                assert all(words[idx[j]] < words[idx[j + 1]] for j in range(k - 1)), "terminal order wrong"
        st["term_instances"] = st.get("term_instances", 0) + len(terms)
        st["term_words"] = st.get("term_words", 0) + len(keys)
        st["term_ties"] = st.get("term_ties", 0) + ties

    # ------------------------------------------------------------------ step 7: unwinding
    def _unwind(self, inst):
        out = []
        stack = [inst.root]
        while stack:
            nd = stack.pop()
            if isinstance(nd, int):
                out.append(nd)
                continue
            sub = nd.sub
            kids = nd.kids
            back = sub.back
            for j in reversed(sub.order):                     # the others, in the order of their representatives
                stack.append(kids[back[j]])
            stack.append(kids[nd.min_k])                      # the removed child comes first
        inst.order = out
        if self.P.checks:                                     # Proposition R(4)
            ws = inst.words
            assert len(out) == len(ws)
            assert all(ws[out[j]] < ws[out[j + 1]] for j in range(len(out) - 1)), "R(4) violated"

    # ------------------------------------------------------------------ assertions
    def _beta(self, tau, x):
        """beta_tau(x) = floor(a x / 2^(w + tau)), tau >= -1 (checking code only)."""
        return (self.a * x) >> (self.w + tau)

    def _check_instance(self, inst, parent_ty):
        """(I1), (I2), Proposition R(2), the position recurrence."""
        R = self.R
        ty = inst.ty
        ws = inst.words
        assert len(ws) >= 1
        assert max(ws) - min(ws) < (1 << ty.hi), "(I1) violated"
        bl = {self._beta(ty.lo, x) for x in ws}
        assert len(bl) == len(ws), "(I2) violated"
        g = R.g
        if parent_ty is not None:
            assert ty.rho <= -(-parent_ty.rho // g) + 1, "R(2): more than ceil(rho'/g)+1 positions"
            assert ty.rho * g <= parent_ty.rho + 2 * g, "recurrence rho_(j+1) <= rho_j/g + 2 violated"
        j = inst.depth
        # rho_j <= rho/g^j + 2(1 + 1/g + ... + g^-(j-1))  (< rho/g^j + 4)
        if g >= 2:
            assert ty.rho * g ** j * (g - 1) <= R.rho * (g - 1) + 2 * g * (g ** j - 1)
            assert ty.rho * g ** j <= R.rho + 4 * g ** j

    def _check_node(self, inst, nd, base, rH, rb0):
        """The built node is a node of the trie of the nested classes: the representatives of its
        children share beta_(t_L) (L = depth) and have pairwise different beta_(t_(L+1))."""
        ty = inst.ty
        L = nd.depth
        reps = [kd if isinstance(kd, int) else kd.rep for kd in nd.kids]
        assert len(reps) >= 2
        for kd in nd.kids:
            assert isinstance(kd, int) or kd.depth > L
        if L >= 1:
            c0 = {self._cls(ty, L, rH[base + j], rb0[base + j]) for j in reps}
            assert len(c0) == 1, "R(1): children of a node in different classes"
        c1 = {self._cls(ty, L + 1, rH[base + j], rb0[base + j]) for j in reps}
        assert len(c1) == len(reps), "R(1): two children in the same class"

    def _check_R1(self, inst, base, keys, rH, rb0, sigmask):
        """Proposition R(1): for every level L the partition of X by the first L symbols equals the
        partition by beta_(t_L)."""
        ty = inst.ty
        k = len(inst.words)
        for L in range(1, ty.G + 1):
            sh = ty.offs[L]
            m1, m2 = {}, {}
            for j in range(k):
                r = base + j
                sp = (keys[r] & sigmask) >> sh
                cl = self._cls(ty, L, rH[r], rb0[r])
                assert cl == self._beta(ty.t[L], inst.words[j])
                assert m1.setdefault(sp, cl) == cl and m2.setdefault(cl, sp) == sp, "R(1) violated"
        # leaves of the trie = all words, each once
        cnt = 0
        stack = [inst.root]
        while stack:
            nd = stack.pop()
            if isinstance(nd, int):
                cnt += 1
            else:
                stack.extend(nd.kids)
        assert cnt == k

    def _check_failure(self, ty, L, r1, r2, keys, rH, rb0, sigmask):
        """A failing pair agrees on the first L symbols.  Let i <= L be the first level at which the
        classes differ: the SPEC claims that window i is then NOT truncated (ell_i = ell < natural)."""
        st = self.st
        for i in range(1, L + 1):
            if self._cls(ty, i, rH[r1], rb0[r1]) != self._cls(ty, i, rH[r2], rb0[r2]):
                s1 = ((keys[r1] & sigmask) >> ty.offs[i]) & ((1 << ty.ells[i]) - 1)
                s2 = ((keys[r2] & sigmask) >> ty.offs[i]) & ((1 << ty.ells[i]) - 1)
                assert s1 == s2
                assert ty.ells[i] == self.R.ell and ty.ells[i] < ty.nat[i], \
                    "collision in a truncated window"
                st["collision_levels"] = st.get("collision_levels", 0) + 1
                return
        raise AssertionError("failure without a class difference: (I2) or the trie logic is broken")

    def _check_T(self, inst, xmin):
        """Proposition T on one terminal instance."""
        ty = inst.ty
        lo_, hi = ty.lo_, ty.hi
        ws = sorted(inst.words)
        assert xmin == ws[0]
        width = hi - lo_
        prevF = prevkey = None
        run = 0
        for x in ws:
            side = (x >> hi) - (xmin >> hi)
            assert side in (0, 1), "side bit not in {0,1}"
            F = (x >> lo_) - ((xmin >> hi) << width)
            assert 0 <= F < (1 << (width + 1)), "F out of range"
            code = 0
            for cm, tab, nb in ty.chunks:
                code = (code << nb) | tab[x & cm]
            # the code is the projection of x onto M cap [lo', hi)
            direct = 0
            for p in range(hi - 1, lo_ - 1, -1):
                if (self.M >> p) & 1:
                    direct = (direct << 1) | ((x >> p) & 1)
            assert code == direct
            assert F == (side << width) | ((x >> lo_) & ((1 << width) - 1))
            key = (side, code)
            if prevF is not None:
                assert F >= prevF, "F is not non-decreasing"
                assert (F == prevF) == (key == prevkey) and (F > prevF) == (key > prevkey), \
                    "(side, code) does not determine F order-preservingly"
                run = run + 1 if F == prevF else 1
                assert run <= 2, "more than two words share an F-value"
            else:
                run = 1
            prevF, prevkey = F, key


def masksort(words, M, w, params=None, rng=None, a=None, share_tables=False, want_stats=False):
    ms = MaskSort(M, w, params, rng, a, share_tables)
    out = ms.sort(words)
    return (out, ms.st) if want_stats else out
