"""check_propk_within.py -- exhaustive checks of Procedure K INSIDE the hypotheses of Proposition K
(|X| <= 2^lam, lam >= 2) that exercise the split.  Added in revision 1 (findings A1rank-1,
A1referee-6, implementer's problems P1 and P2).

Facts used to choose the families (proved in the note, Section 9):
 * A split happens only if rho > lam (otherwise the root of either shape is a single block).
 * rho <= k - 1 and |X| >= k + 1 (Q non-empty), so a split inside the hypotheses needs
   lam + 2 <= k <= |X| - 1 <= 2^lam - 1.
 * At w = 4 we have rho <= 4, so inside the hypotheses a split happens only for lam = 3, rho = 4,
   5 <= |S| <= 7, |X| <= 8; then P = {3,2,1,0}, both shapes have the leaves (0,3] and (3,4] (the
   trees of shapes A and D coincide), and the lower window [0, p_3) = [0,1) is one bit wide, so a
   group has at most two members and no lower instance can be created.

Part A: w = 4, lam = 3: EVERY S with rho(S) = 4 and EVERY non-empty Q (subset of the other words)
        with |S| + |Q| <= 8; both shapes; check=True (per-instance (I1)-(I3) by brute force, K1,
        frontier bound, leaf assertions).  Asserted in addition: exactly one split per run, no
        lower instance, ranks equal to bisect, Lemma K2 (shape A) and Lemma K3 (shape D).
Part B: w = 4: every S and every non-empty Q with |X| <= 4 for lam = 2, and with |X| <= 5 for
        lam = 3: asserted that no split occurs (and ranks exact).
Part C: w = 5, lam = 3: 360 sampled S with rho(S) >= 4 and 5 <= |S| <= 7 (fixed seed), EVERY
        non-empty Q with |X| <= 8; both shapes; check=True.  Lower instances occur here.
Deterministic (fixed seeds).
"""
import bisect
import itertools
import random
import sys
import time

sys.dont_write_bytecode = True
from propk_ref import Stats, prop_k, k2_bound, k3_bound, branching_desc, Tree


class Agg:
    def __init__(self, name):
        self.name = name
        self.runs = self.ranks = self.inst = self.splits = 0
        self.upper = self.lower = self.blocks = self.singles = self.followers = 0
        self.answered = 0
        self.runs_with_lower = 0
        self.runs_with_followers = 0
        self.max_passes = 0
        self.k2 = self.k3 = 0.0

    def lines(self):
        return [
            f"{self.name}: {self.runs} runs, {self.ranks} ranks, all equal to bisect",
            f"  instances {self.inst}, splits {self.splits}, upper instances {self.upper}, lower instances {self.lower}"
            f" (runs with a lower instance {self.runs_with_lower}), block-leaf instances {self.blocks},"
            f" single-leaf instances {self.singles}, follower records {self.followers}"
            f" (runs with followers {self.runs_with_followers}), answers set in step S4 {self.answered}",
            f"  max radix passes per sort {self.max_passes}; max Sigma/K2-bound (shape A) {self.k2:.3f}; max Sigma/K3-bound (shape D) {self.k3:.3f}"
            + ("" if self.k2 and self.k3 else " (0.000 = shape not run in this part)"),
        ]


def run(agg, S, Q, lam, w, shape, check=True):
    st = Stats()
    ans = prop_k(S, Q, lam, w, shape, check=check, relaxed=False, stats=st)
    assert ans == [bisect.bisect_left(S, x) for x in Q], (S, Q, lam, shape)
    agg.runs += 1
    agg.ranks += len(Q)
    agg.inst += st.instances
    agg.splits += st.splits
    agg.upper += st.upper_instances
    agg.lower += st.lower_instances
    agg.blocks += st.block_instances
    agg.singles += st.single_instances
    agg.followers += st.followers
    agg.answered += st.answered_in_split
    agg.runs_with_lower += st.lower_instances > 0
    agg.runs_with_followers += st.followers > 0
    agg.max_passes = max(agg.max_passes, st.max_passes)
    if len(S) < 2:          # k = 1: answered in step K0, no instance (Sigma = 0)
        assert st.instances == 0
        return st
    X = len(S) + len(Q)
    rho = len(st.P)
    if shape == 'A':
        b1, b2 = k2_bound(X, rho, lam)
        for d, z in st.size_by_node.items():
            assert z <= X
        assert st.total_size <= b1 + 1e-9 and b1 <= b2 + 1e-9
        agg.k2 = max(agg.k2, st.total_size / b2)
    else:
        fine, coarse, _ = k3_bound(sorted(S + list(Q)), st.P, lam)
        assert st.total_size <= fine + 1e-9
        agg.k3 = max(agg.k3, st.total_size / fine)
    return st


def tree_signature(rho, lam, shape):
    """the list of (range, is_leaf) of all nodes, by a traversal from the root."""
    T = Tree(rho, lam, shape)
    out = []
    stack = [T.root()]
    while stack:
        nd = stack.pop()
        leaf = T.is_leaf(nd)
        out.append((T.rng(nd), leaf))
        if not leaf:
            stack.extend(T.children(nd))
    return sorted(out)


def main():
    t0 = time.time()
    lines = []
    # ---------------- Part A
    w, lam = 4, 3
    assert tree_signature(4, 3, 'A') == tree_signature(4, 3, 'D')
    lines.append("trees of shapes A and D for (w=4, lam=3, rho=4) coincide: " + str(tree_signature(4, 3, 'A')))
    Ss = []
    for mask in range(1, 1 << 16):
        S = [v for v in range(16) if (mask >> v) & 1]
        if 5 <= len(S) <= 7 and len(branching_desc(S)) == 4:
            Ss.append(S)
    for shape in 'AD':
        agg = Agg(f"Part A (w=4, lam=3, rho(S)=4, every Q with |X|<=8, shape {shape})")
        for S in Ss:
            comp = [v for v in range(16) if v not in S]
            for r in range(1, 9 - len(S)):
                for Q in itertools.combinations(comp, r):
                    st = run(agg, S, list(Q), lam, w, shape)
                    assert st.splits == 1, "exactly one split"
                    assert st.lower_instances == 0, "no lower instance at w = 4"
        lines += agg.lines()
    lines.append(f"  sets S with rho(S)=4 and 5<=|S|<=7: {len(Ss)}")
    lines.append(f"Part A time {time.time() - t0:.1f} s")
    # ---------------- Part B
    t1 = time.time()
    for lam, xmax in ((2, 4), (3, 5)):
        agg = Agg(f"Part B (w=4, lam={lam}, every S and Q with |X|<={xmax})")
        for k in range(1, xmax):
            for S in itertools.combinations(range(16), k):
                S = list(S)
                comp = [v for v in range(16) if v not in S]
                for r in range(1, xmax - k + 1):
                    for Q in itertools.combinations(comp, r):
                        for shape in 'AD':
                            st = run(agg, S, list(Q), lam, 4, shape, check=False)
                            assert st.splits == 0, "no split possible here"
        lines += agg.lines()
    lines.append(f"Part B time {time.time() - t1:.1f} s")
    # ---------------- Part C
    t2 = time.time()
    rng = random.Random(59001)
    w, lam = 5, 3
    want = {5: 60, 6: 100, 7: 200}
    samples = []
    for k, cnt in want.items():
        got = set()
        while len(got) < cnt:
            S = tuple(sorted(rng.sample(range(32), k)))
            if len(branching_desc(list(S))) >= 4:
                got.add(S)
        samples += sorted(got)
    rho5 = sum(1 for S in samples if len(branching_desc(list(S))) == 5)
    for rho in (4, 5):
        assert tree_signature(rho, 3, 'A') == tree_signature(rho, 3, 'D')
    for shape in 'AD':
        agg = Agg(f"Part C (w=5, lam=3, {len(samples)} sampled S with rho>=4, every Q with |X|<=8, shape {shape})")
        for S in samples:
            S = list(S)
            comp = [v for v in range(32) if v not in S]
            for r in range(1, 9 - len(S)):
                for Q in itertools.combinations(comp, r):
                    run(agg, S, list(Q), lam, w, shape)
        lines += agg.lines()
    lines.append(f"  sampled S: {len(samples)} ({rho5} with rho = 5); trees of shapes A and D coincide for rho in {{4,5}}")
    lines.append(f"Part C time {time.time() - t2:.1f} s")
    lines.append(f"total time {time.time() - t0:.1f} s")
    print("\n".join(lines))


if __name__ == "__main__":
    main()
