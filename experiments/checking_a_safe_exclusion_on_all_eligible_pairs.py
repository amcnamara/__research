"""Finite graph hypotheses and first-call stress tests. Python + NetworkX."""

from collections import Counter, defaultdict
from itertools import combinations, product
from math import comb
from random import Random

import networkx as nx
from choosing_a_pair_without_finding_a_propagation_witness import (
    FIXED,
    FREE,
    affine_rows,
    choose,
    conflict,
    decoded,
    forbidden,
    make,
    pivots,
    recover_from_witness,
    reduce_bit,
    restrict,
    try_overwrites,
)


def check_blocks(rows, pinned):
    n = len(rows) + pinned
    assert all(len(set(e)) == 3 and 0 <= min(e) and max(e) < n for e in rows)
    assert len(
        pivots(sum(1 << (x + 1) for x in e if x >= pinned) for e in rows)
    ) == len(rows)
    G = nx.Graph([(-i - 1, x) for i, e in enumerate(rows) for x in e])
    assert nx.girth(G) >= 10
    assert all(
        nx.shortest_path_length(G, i, j) >= 6 for i, j in combinations(range(5), 2)
    )
    # Primal edges between surviving vertices remain even if the third site is lost.
    N = [0] * n
    for e in rows:
        for i in e:
            N[i] |= sum(1 << j for j in e)
    for blocked in combinations(range(n), 3):
        need = (1 << n) - 1 - sum(1 << j for j in blocked)
        queue = need & -need
        seen = queue
        while queue and seen != need:
            t = queue & -queue
            new = N[t.bit_length() - 1] & need & ~seen
            queue = (queue ^ t) | new
            seen |= new
        assert seen == need
    print("block", n, len(rows), nx.girth(G), comb(n, 3), flush=True)


def closures(n, a, b, Q):
    """Check the exact local-completion premise over every merged pair and row.

    Each current row has two-point projections full. From the prescribed
    values on it and on S, every remaining forced scope uses a fresh point.
    """
    triples = sorted(
        {tuple(sorted(a if abs(x) == b else abs(x) for x in row)) for row in Q}
    )
    follows = {}
    for e in triples:
        assert len(set(e)) == 3
        for p in combinations(e, 2):
            assert p not in follows
            follows[p] = next(x for x in e if x not in p)
    paths = Counter()

    def close(start, check):
        W = set(start)
        D = list(start)
        on = 0
        i = 0
        while i < len(D):
            x = D[i]
            for j in range(i):
                y = D[j]
                z = follows.get((x, y) if x < y else (y, x))
                if z is not None and z not in W:
                    W.add(z)
                    D.append(z)
                    on += 1
            i += 1
        touched = {
            tuple(sorted((x, y, z)))
            for x, y in combinations(sorted(W), 2)
            if (z := follows.get((x, y))) is not None
        }
        # A row completed by the closure always uses one new point.
        assert len(touched) == check + on
        return W, on

    for i, j in combinations([u for u in range(1, n + 1) if u != b], 2):
        S, d = close([i, j], 0)
        assert d in (0, 1)
        for e in triples:
            if set(e) <= S:
                continue
            assert len(set(e) - S) >= 2
            _, steps = close(S.union(e), d + 1)
            paths[steps] += 1
    print("row extensions", len(triples), sorted(paths.items()), flush=True)


def unit_table(n, a, b, Q, L):
    # Independent check on all four choices using unit propagation on the
    # actual rows. The dummy implications can only set dummy bits to zero.
    touching = defaultdict(list)
    for row in Q + [L[-1]]:
        for x in row:
            touching[-x].append(row)
    counts = Counter()
    for i, j in combinations(range(1, n + 1), 2):
        if (i, j) == (a, b):
            continue
        for u, v in product(range(2), repeat=2):
            D = [i * (2 * u - 1), j * (2 * v - 1)]
            W = set(D)
            for x in D:
                for row in touching[x]:
                    if any(y in W for y in row):
                        continue
                    open_literals = [y for y in row if -y not in W]
                    assert open_literals
                    if len(open_literals) == 1:
                        w = open_literals[0]
                        W.add(w)
                        D.append(w)
            counts[len(W)] += 1
    assert sum(counts.values()) == 4 * (comb(n, 2) - 1)
    return sorted(counts.items())


def sign_test(t):
    n, H, a, b, Q, L, _ = make([], 0, t)
    eligible = [p for p in combinations(range(1, n + 1), 2) if p != (a, b)]
    if not t:
        closures(n, a, b, Q)
    counts = unit_table(n, a, b, Q, L)
    B = pivots(affine_rows(Q + L))
    assert len(B) == n and 0 not in B
    word = {i: t ^ (i == b) for i in range(1, n + 1)} | dict.fromkeys(
        range(n + 1, H + 1), 0
    )
    assert not restrict(Q + L, word)
    assert all(reduce_bit(B, 1 << i) == word[i] for i in range(1, n + 1))
    assert try_overwrites(H, Q + L, eligible[:2]) is None
    move = choose(Q + L, eligible)
    i, j, u, v = move
    assert (word[i], word[j]) != (u, v)
    assert conflict(Q + L, {i: u, j: v}) is False
    # Exact minimum. Omit both key positions and every dummy.
    one = a if t else b
    triple = next(row for row in Q if one in map(abs, row))
    bad = {abs(x): 1 - word[abs(x)] for x in triple if abs(x) != one}
    tau = {i: word[i] for i in range(1, n + 1) if i not in (a, b)}
    assert recover_from_witness(n, H, Q, L, bad, tau) == word
    print(
        "opposite",
        t,
        n,
        H,
        len(Q),
        len(L),
        len(eligible),
        counts,
        move,
        bad,
        len(tau),
        flush=True,
    )
    return word


def hidden_source():
    rows = [
        tuple((1 - 2 * b) * i for i, b in enumerate(x, 1))
        for x in product(range(2), repeat=3)
    ]
    for k in (0, 1):
        n, H, a, b, Q, L, T = make(rows[k:], 3, k)
        B = pivots(affine_rows(Q + L))
        assert len(B) == n - 3 and 0 not in B
        words = 0
        for bits in product(range(2), repeat=3):
            D = pivots(
                list(B.values()) + [(1 << i) | v for i, v in zip(T, bits, strict=True)]
            )
            assert 0 not in D and len(D) == n
            word = {i: reduce_bit(D, 1 << i) for i in range(1, n + 1)} | dict.fromkeys(
                range(n + 1, H + 1), 0
            )
            assert bool(restrict(Q + L, word)) == bool(
                restrict(rows[k:], dict(enumerate((v ^ k for v in bits), 1)))
            )
            words += not restrict(Q + L, word)
        assert words == k
        # No formula-specific order in the choice.
        p = list(range(1, H + 1))
        R = Random(50 + k)
        R.shuffle(p)
        p = [None] + p
        F = [tuple(p[abs(x)] * (1 if x > 0 else -1) for x in r) for r in Q]
        R.shuffle(F)
        history = [
            (p[-i] - 1, p[abs(j)] - 1, 1, int(j < 0))
            if p[-i] < p[abs(j)]
            else (p[abs(j)] - 1, p[-i] - 1, int(j < 0), 1)
            for i, j in L
        ]
        # An ordered prefix including the first active pair suffices for this test.
        e = sorted(p[i] - 1 for i in range(1, n + 1))
        forbiddenpair = tuple(sorted([p[a] - 1, p[b] - 1]))
        eligible = (pair for pair in combinations(e, 2) if pair != forbiddenpair)
        i, j, u, v = decoded(F, history, eligible)
        inv = {x: i for i, x in enumerate(p)}
        X, Y = inv[i + 1], inv[j + 1]
        assert 0 in pivots(list(B.values()) + [(1 << X) | u, (1 << Y) | v])
        print(
            "embedded", k, n, H, len(Q), len(L), len(B), words, (i, j, u, v), flush=True
        )


def small():
    from keeping_one_solution_by_deleting_a_single_pair_pattern import forced, search

    for bit in (0, 1):
        F = forced(bit)

        def live(x, F=F):
            return x if not restrict(F, dict(enumerate(x, 1))) else None

        tied = search(8, live, lambda h, e, w: (*e[0], 1, 1))
        assert bool(tied) == (not bit)
        assert try_overwrites(8, F, [(1, 2)]) is not None
    R = Random(94)
    hits = 0
    for _ in range(1000):
        n = 5
        F = []
        for _ in range(R.randrange(1, 8)):
            s = R.sample(range(1, n + 1), R.choice((1, 2, 3)))
            for _ in range(R.randint(1, 4)):
                F.append(tuple(i * R.choice((1, -1)) for i in s))
        E = list(combinations(range(1, n + 1), 2))
        R.shuffle(E)
        cut = choose(F, E)
        if cut:
            for w in product(range(2), repeat=n):
                u = dict(enumerate(w, 1))
                assert restrict(F, u) or not restrict([forbidden(*cut)], u)
            hits += 1
    print("direct", hits)


if __name__ == "__main__":
    for block, skip in [(FREE, 5), (FIXED, 0)]:
        check_blocks(block, skip)
    small()
    W = sign_test(0)
    V = sign_test(1)
    assert all(W[i] != V[i] for i in range(1, 157))
    hidden_source()
