"""Test inputs.

(1) The key families of the project (../key_families/theory_v48 .. theory_v52), imported READ-ONLY
    from that folder (no bytecode is written there: sys.dont_write_bytecode is set before
    the imports, and the scripts are run with python -B).
(2) Masks and masked word families made here.
"""
import os
import random
import sys

sys.dont_write_bytecode = True          # never create __pycache__ inside the project folder
SRC = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "key_families")
for _sub in ("theory_v48", "theory_v49", "theory_v50", "theory_v51", "theory_v52"):
    _p = os.path.join(SRC, _sub)
    if _p not in sys.path:
        sys.path.append(_p)

import v48_validation as v48  # noqa: E402
from v49_validation import build_F  # noqa: E402
from v50_validation import build_D, fam_random_block, fam_regions  # noqa: E402
from v51_validation import fam_block_ordered, fam_noisy_descent, fam_shifted_bands  # noqa: E402
from v52_validation import fam_spread_blocks  # noqa: E402


def msb(z):
    return z.bit_length() - 1


def branching_mask(vals):
    s = sorted(set(vals))
    m = 0
    for x, y in zip(s, s[1:]):
        m |= 1 << msb(x ^ y)
    return m


def varying_mask(vals):
    m = 0
    v0 = vals[0]
    for x in vals:
        m |= x ^ v0
    return m


def _dup9(h, rng):
    vals = [rng.getrandbits(200) for _ in range(9)]
    return [rng.choice(vals) for _ in range(1 << h)]


PROJECT_FAMILIES = {
    "v48 uniform_64": lambda h, rng: [rng.getrandbits(64) for _ in range(1 << h)],
    "v48 uniform_256": lambda h, rng: [rng.getrandbits(256) for _ in range(1 << h)],
    "v48 uniform_4096": lambda h, rng: [rng.getrandbits(4096) for _ in range(1 << h)],
    "v48 sorted_256": lambda h, rng: sorted(rng.getrandbits(256) for _ in range(1 << h)),
    "v48 duplicates_9_values": _dup9,
    "v48 repeated_digit (A)": lambda h, rng: v48.fam_repeated_digit(h, 3 * h),
    "v48 rank_parity (B)": lambda h, rng: v48.fam_rank_parity(h, 3 * h),
    "v48 two_populations": lambda h, rng: v48.fam_two_populations(h),
    "v48 outliers_wide": lambda h, rng: v48.fam_outliers(h, rng),
    "v48 recursive_subtree": lambda h, rng: v48.fam_recursive(1 << h, 4 << h, rng),
    "v49 F_h (BFS)": lambda h, rng: build_F(h)[0],
    "v50 D_h (preorder)": lambda h, rng: build_D(h),
    "v50 random_block w=h^2": lambda h, rng: fam_random_block(h, h * h, rng),
    "v50 random_block w=h^1.5": lambda h, rng: fam_random_block(h, int(h ** 1.5), rng),
    "v50 regions sqrt": lambda h, rng: fam_regions(1 << h, 1 << (h // 2), rng),
    "v50 regions cuberoot": lambda h, rng: fam_regions(1 << h, 1 << (h // 3), rng),
    "v51 block_ordered beta=h": lambda h, rng: fam_block_ordered(h, h, rng)[0],
    "v51 noisy_descent s=4": lambda h, rng: fam_noisy_descent(h, 4, rng)[0],
    "v51 noisy_descent s=h/2": lambda h, rng: fam_noisy_descent(h, h // 2, rng)[0],
    "v51 shifted_bands Q=2": lambda h, rng: fam_shifted_bands(h, 2, rng)[0],
    "v51 shifted_bands Q=4": lambda h, rng: fam_shifted_bands(h, 4, rng)[0],
    "v52 spread_blocks k0=4 W=h^2": lambda h, rng: fam_spread_blocks(h, 4, h * h, rng)[0],
}


def project_family(name, h, seed=0):
    """The family `name` of the project (v48..v52) with n = 2^h keys; deterministic in (name, h, seed)."""
    rng = random.Random(f"{name}/{h}/{seed}")
    return PROJECT_FAMILIES[name](h, rng)


# ----------------------------------------------------------------------------- masks
def rand_mask(w, rho, rng, style):
    assert rho <= w
    if style == "uniform":
        P = rng.sample(range(w), rho)
    elif style == "clustered":                 # dense clusters separated by long gaps
        P = set()
        while len(P) < rho:
            c = rng.randrange(w)
            for p in range(c, min(w, c + rng.randint(1, 40))):
                if len(P) < rho:
                    P.add(p)
        P = list(P)
    elif style == "bottom":                    # contiguous at the bottom
        P = list(range(rho))
    elif style == "top":                       # contiguous at the top
        P = list(range(w - rho, w))
    elif style == "periodic":                  # every (w // rho)-th bit, starting at the top bit
        step = max(1, w // rho)
        P = [w - 1 - i * step for i in range(rho)]
        P = [p for p in P if p >= 0]
        extra = [p for p in range(w) if p not in set(P)]
        P += extra[:rho - len(P)]
    elif style == "two_clusters":              # half at the very top, half at the very bottom
        k = rho // 2
        P = list(range(k)) + list(range(w - (rho - k), w))
    elif style == "geometric":                 # gaps that grow geometrically from the bottom
        P = []
        p = 0
        gap = 1.0
        while len(P) < rho and p < w:
            P.append(int(p))
            p += max(1, int(gap))
            gap *= 1.0 + 4.0 / rho
        extra = [q for q in range(w) if q not in set(P)]
        P += extra[:rho - len(P)]
    else:
        raise ValueError(style)
    assert len(set(P)) == rho
    return sum(1 << p for p in P)


def positions_desc(M):
    return [p for p in range(M.bit_length() - 1, -1, -1) if (M >> p) & 1]


def deposit(v, pos_desc):
    """Deposit the len(pos_desc)-bit value v into the positions (most significant first)."""
    r = len(pos_desc)
    x = 0
    for j, p in enumerate(pos_desc):
        if (v >> (r - 1 - j)) & 1:
            x |= 1 << p
    return x


# ----------------------------------------------------------------------------- masked word families
def fam_uniform(n, M, w, rng):
    return [rng.getrandbits(w) & M for _ in range(n)]


def fam_shared_prefix(n, M, w, rng):
    """Every word = a base above a random cut, random below: branching at every scale."""
    base = rng.getrandbits(w) & M
    out = []
    for _ in range(n):
        cut = int(w * rng.random() ** 2)
        out.append((((base >> cut) << cut) | rng.getrandbits(cut)) & M if cut else base)
    return out


def fam_low_bits(n, M, w, rng, extra=2):
    """Words differ only in the lowest ~log n + extra positions of M (long common prefix of ones)."""
    pos = positions_desc(M)
    k = min(len(pos), max(2, n.bit_length() + extra))
    low = pos[-k:]
    common = M & ~sum(1 << p for p in low)
    return [common | deposit(rng.getrandbits(k), low) for _ in range(n)]


def fam_high_bits(n, M, w, rng, extra=2):
    """Words differ only in the highest ~log n + extra positions of M."""
    pos = positions_desc(M)
    k = min(len(pos), max(2, n.bit_length() + extra))
    high = pos[:k]
    tail = rng.getrandbits(w) & M & ~sum(1 << p for p in high)
    return [tail | deposit(rng.getrandbits(k), high) for _ in range(n)]


def fam_complete_trie(h, M):
    """Complete binary trie of depth h; the node with BFS index v branches at the v-th position of M."""
    pos = positions_desc(M)
    assert len(pos) >= (1 << h) - 1
    out = []
    for leaf in range(1 << h):
        node, key = 0, 0
        for d in range(h):
            bit = (leaf >> (h - 1 - d)) & 1
            if bit:
                key |= 1 << pos[node]
            node = 2 * node + 1 + bit
        out.append(key)
    return out


def fam_ranks(n, M, w, rng):
    """deposit(i) for i = 0..n-1 into the lowest positions of M, plus a constant on the others."""
    pos = positions_desc(M)
    k = min(len(pos), max(1, (n - 1).bit_length()))
    low = pos[-k:]
    return [deposit(i % (1 << k), low) for i in range(n)]


def fam_few_hot(n, M, w, rng, hot=2):
    pos = positions_desc(M)
    out = []
    for _ in range(n):
        x = 0
        for p in rng.sample(pos, min(hot, len(pos))):
            x |= 1 << p
        out.append(x)
    return out


def fam_clustered_values(n, M, w, rng):
    """A few random centres; every word = centre with its lowest positions re-randomised at a random depth."""
    pos = positions_desc(M)
    r = len(pos)
    centres = [rng.getrandbits(w) & M for _ in range(max(1, n // 64))]
    out = []
    for _ in range(n):
        c = rng.choice(centres)
        k = min(r, int(rng.expovariate(1.0 / max(1.0, r / 8.0))) + 1)
        low = pos[-k:]
        lowmask = sum(1 << p for p in low)
        out.append((c & ~lowmask) | deposit(rng.getrandbits(k), low))
    return out


def fam_per_scale(n, M, w, rng, parts=8):
    """Words agree with a base except in one random block of consecutive mask positions (one of `parts`
    blocks): the first difference of two words falls into every block."""
    pos = positions_desc(M)
    r = len(pos)
    base = rng.getrandbits(w) & M
    out = []
    for _ in range(n):
        j = rng.randrange(parts)
        blk = pos[(j * r) // parts:((j + 1) * r) // parts]
        if not blk:
            out.append(base)
            continue
        bm = sum(1 << p for p in blk)
        out.append((base & ~bm) | deposit(rng.getrandbits(len(blk)), blk))
    return out


MASKED_FAMILIES = {
    "uniform-on-M": fam_uniform,
    "shared-prefix": fam_shared_prefix,
    "low-bits": fam_low_bits,
    "high-bits": fam_high_bits,
    "ranks": fam_ranks,
    "few-hot": fam_few_hot,
    "clustered-values": fam_clustered_values,
    "per-scale": fam_per_scale,
}
