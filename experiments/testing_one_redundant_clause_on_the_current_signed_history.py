"""Check maximal partial words before and after one sign in one redundant row.

Solve is a candidate for path.read. The only precalculated hints it uses
are consequences of the raw decoded rows. It always rechecks the answer
on those rows, including every dropped one.
"""

from collections import defaultdict
from itertools import product
from random import Random

import choosing_the_next_pair_from_unfinished_signed_clauses as path
import testing_the_active_choice_against_a_hidden_pigeon_collision as G


def groups(rows):
    # The ordinary binary implication digraph, on both signs.
    adj = defaultdict(set)
    for c in rows:
        if len(c) == 2:
            u, v = c
            adj[-u].add(v)
            adj[-v].add(u)

    # Deliberately simple polynomial transitive closure for these tests.
    def reachable(v):
        st = [v]
        seen = set()
        while st:
            w = st.pop()
            if w not in seen:
                seen.add(w)
                st.extend(adj.get(w, ()))
        return seen

    reach = {v: reachable(v) for v in adj}
    out = {}
    for v, dests in reach.items():
        comp = {abs(w) for w in dests if v in reach.get(w, ())}
        if len(comp) > 1:
            out[abs(v)] = min(comp)
    return out


def solve(n, C, log=None):
    seed = G.Trials(n, C).start
    if seed is None:
        return None
    rows = [tuple(v for v in c if -v not in seed) for c in C if seed.isdisjoint(c)]
    cls = groups(rows)

    def omit(c):
        return len({cls[abs(v)] for v in c if abs(v) in cls}) >= 2

    keep = [c for c in rows if not omit(c)]
    # Keep the units themselves. No second discovery of parity constraints.
    A = G.Trials(n, keep)
    A.start = seed
    W = A.collect()
    if log is not None:
        log.append((len(cls), len(set(cls.values())), len(rows) - len(keep), len(W)))
    mask = frozenset().union(*W)
    if len(mask) != n or any(-v in mask for v in mask):
        return None
    word = tuple(int(i in mask) for i in range(1, n + 1))
    return (None, word) if G.verifies(C, word) else None


def linked(r, level, rng, fresh=True):
    W = [[1, 0]] + [[rng.randrange(2) for _ in range(2)] for i in range(r - 1)]
    ports = []
    A = [G.make(3, i, 1, rng, W[i] + W[(i + 1) % r]) for i in range(r)]
    C, w, D = G.link(A)
    n0 = len(A[0].bits)
    for i in range(r):
        # Each arm has 4 marks, 4 private y, 12 indicators, then 16 activations.
        private = next(
            u for u in sorted(D[i]) if all(u not in D[j] for j in range(r) if i != j)
        )
        z = private + 16
        ports.append(z)
        assert w[z - 1] == 1
    p = A[0].pads[0]
    assert p <= n0 and not w[p - 1]
    if level < 2:
        C.append((ports[0] if level == 0 else -ports[0], ports[1], p))
    else:
        # Padded directed cycles inside disjoint groups, positive edges across.
        # Every added row is already paid by the unique word.
        for i in range(r):
            j = (i + 1) % r
            if i % 2 == 0 and i + 1 < r:
                C.extend([(-ports[i], ports[j], p), (ports[i], -ports[j], p)])
            else:
                C.append((ports[i], ports[j], p))
        for _ in range(2 * r):
            i, j, k = rng.sample(ports, 3)
            C.append((i, j * rng.choice((-1, 1)), k * rng.choice((-1, 1))))
    assert G.verifies(C, w)
    return G.shuffle(C, w, D, rng) if fresh else (C, w, D)


def audit():
    # Same printed name order on the two signs. The goal bit is always (1,0).
    for s in [0, 1]:
        C, w, _ = linked(2, s, Random(7), False)
        n = len(w)
        assert w[:2] == (1, 0)
        A = G.Trials(n, C)
        candidates = A.collect()
        if not s:
            assert all(len(word) < n for word in candidates)
            assert not any(
                all((v > 0) == bool(w[abs(v) - 1]) for v in x) for x in candidates
            )
        else:
            assert len(candidates) == 1
        T = path.Calls(n, C)
        n0, C0 = path.decode(T.H, 2, T.run(2))
        assert n0 == n and C == C0
        log = []

        def run(k, R, log=log):
            return solve(k, R, log)

        def choice(test, n0=n0, C0=C0, T=T, w=w):
            Y, ok = path.labels(n0, C0, T.t, test)
            u = path.edge(T.D, 2, Y.get(1, 0))
            if ok:
                assert G.verifies(T.P, {i: b ^ w[0] for i, b in Y.items()})
                assert u == (1, T.D + 1, 1, 1)
            else:
                assert u == (1, T.D + 1, 0, 1)
            return ok, u

        first, old = choice(G.solve)
        second, new = choice(run)
        assert first == bool(s) and second
        print(
            "change",
            s,
            n,
            len(C),
            T.H,
            T.queries,
            len(candidates),
            sorted({len(x) for x in candidates}),
            log[0],
            old,
            new,
            flush=True,
        )

    rng = Random(1854)
    for r in range(2, 7):
        for s in [0, 1] + ([2] if r >= 3 else []):
            C, w, _ = linked(r, s, rng)
            log = []
            assert solve(len(w), C, log) == (None, w)
            assert log[0][:2] == (16 * r, r if s != 2 else (r + 1) // 2)
            print("linked", r, s, log[0])

    for _ in range(200):
        n = rng.randrange(9)
        C = [
            tuple(
                rng.choice((-1, 1)) * rng.randint(1, n)
                for _ in range(rng.randrange(5 if n else 1))
            )
            for __ in range(rng.randrange(15))
        ]
        res = solve(n, C)
        if res is not None:
            assert res[1] in [
                w for w in product(range(2), repeat=n) if G.verifies(C, w)
            ]


if __name__ == "__main__":
    audit()
