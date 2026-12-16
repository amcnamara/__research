"""Affine tests with signed SAT permissions and monotone circuits at the leaves.

This checks the double count independently of the large finite projection.
The all-ones input takes a correct shortcut of rank one eighth of the input
size. A different path uses three disjoint pivot clauses. Zero bits in the
actual SAT permission vector are represented by set bits in a deletion mask.
"""

from collections import Counter, defaultdict
from itertools import combinations, product
from math import comb
from random import Random

import z3
from check_binary_rank_selectors_on_both_affine_sat_restrictions import (
    decode_corner,
    permission_index,
)
from reading_a_sat_word_from_a_short_negative_support import Gates, prepare
from two_genuine_negative_rows_for_a_whole_sat_proof import Permissions
from two_independent_permission_sets_for_a_shared_linear_sketch import (
    EDGES,
    coordinates,
    mask,
    members,
    syndrome,
)


def span(S, x):
    return S | {y ^ x for y in S}


def count():
    # All 60 partial assignments with four of six variables free.
    # Track attainable pairs of spans, not just the two greedy bases.
    V = 6
    sites = list(range(1, V + 1))
    S = [decode_corner(V, i) for i in range(8 * comb(V, 3))]
    rng = Random(9)
    records = Counter()
    for case in range(12):
        if case == 0:
            labels = {i: 1 << (i // 8) for i in range(24)}
        else:
            labels = {
                i: rng.randrange(1, 8) for i in sorted(rng.sample(range(len(S)), 13))
            }
        charges = defaultdict(set)
        for pair in combinations(sites, 2):
            for sig in product((1, -1), repeat=2):
                fixed = {a * b for a, b in zip(pair, sig, strict=True)}
                U = [x for i, x in labels.items() if fixed.intersection(S[i])]
                empty = frozenset({0})
                options = {(empty, empty)}
                A = B = empty
                for x in U:
                    choices = set()
                    for a, b in options:
                        if x not in a:
                            choices.add((span(a, x), b))
                        if x not in b:
                            choices.add((a, span(b, x)))
                    options.update(choices)
                    if x not in A:
                        A = span(A, x)
                    elif x not in B:
                        B = span(B, x)
                best = max(len(a) * len(b) for a, b in options)
                records["greedy loss"] += len(A) * len(B) < best
                live = [(a, b) for a, b in options if len(a) * len(b) == best]
                for i, c in enumerate(S):
                    if any(abs(e) in pair for e in c):
                        continue
                    records["columns"] += 1
                    x = labels.get(i, 0)
                    # Someone can append i to an optimal partition.
                    if any(x not in a or x not in b for a, b in live):
                        full = frozenset(fixed.union(c))
                        assert i not in charges[full]
                        charges[full].add(i)
                        records["bad"] += 1
        for full, indices in charges.items():
            # Recover the safe status and independently realise each
            # simultaneous charge on two sides.
            assert len(full) == 5 and len(indices) <= 6
            records["max"] = max(records["max"], len(indices))
            for j in indices:
                old = full.difference(S[j])
                assert len(old) == 2 and all(
                    old.intersection(S[i]) for i in indices - {j}
                )
            assert any(
                all(
                    coordinates(
                        [
                            labels[j]
                            for j, a in zip(indices, choice, strict=True)
                            if a == b
                        ]
                    )[0]
                    is None
                    for b in (0, 1)
                )
                for choice in product((0, 1), repeat=len(indices))
            )
        assert sum(map(len, charges.values())) <= comb(6, 1) * 2**5 * 6
    assert records["greedy loss"] and records["max"] <= 6
    print("restoration", dict(records))


V = 40
N = 8 * comb(V, 3)
R = 10


def pos(*c):
    j = permission_index(V, c)
    assert decode_corner(V, j) == tuple(sorted(c, key=abs))
    return j


def part(x):
    assert 11 <= abs(x) <= 40
    return (abs(x) - 11) // 10


def tripartite(c):
    return len({part(i) for i in c}) == 3


def chart():
    # All signs of non-tripartite free triples escape both correction
    # spans. The safe catalogue touches only the positive literal 10.
    rng = Random(20261216)
    C = [0] * N
    A, B = [], []
    for X in combinations(range(10, V + 1), 3):
        tag = 10 not in X and not tripartite(X)
        for e in product((1, -1), repeat=3):
            row = [i * s for i, s in zip(X, e, strict=True)]
            j = pos(*row)
            C[j] = 1 + 2 * rng.getrandbits(R - 2) + (tag << (R - 1))
            if row[0] == 10 and len(B) < R - 1:
                bank = A if len(A) < R - 1 else B
                if coordinates([C[k] for k in bank] + [C[j]])[0] is None:
                    bank.append(j)
    assert len(B) == len(A) == R - 1
    assert not set(A) & set(B)
    return C, A, B


def program():
    # Each colour uses one vertex class. Alias y for right endpoints in
    # the next class via two padded binary clauses. Padding signs occur in
    # pairs, so neither equality nor a conflict depends on the pad values.
    def x(i, a):
        return 11 + 10 * a + i

    def y(i, a):
        assert 1 <= i <= 4
        return 15 + 10 * ((a + 1) % 3) + i

    def pad(a):
        return 20 + 10 * ((a + 2) % 3)

    required = [tuple(x(i, a) for a in range(3)) for i in range(5)]
    for i, a, s, t in product(range(1, 5), range(3), (-1, 1), (-1, 1)):
        required.append((s * x(i, a), -s * y(i, a), t * pad(a)))
    changes = [
        [(-x(i, a), -y(j, a), s * pad(a)) for a, s in product(range(3), (-1, 1))]
        for i, j in EDGES
    ]
    allrows = required + [c for section in changes for c in section]
    assert all(tripartite(c) for c in allrows)
    assert len({pos(*c) for c in allrows}) == len(allrows)
    return mask(pos(*c) for c in required), [mask(pos(*c) for c in L) for L in changes]


pivots = [pos(i, i + 1, i + 2) for i in (1, 4, 7)]


def graph_masks(C, A, B):
    common, edge = program()
    p = mask(pivots)
    f = coordinates([C[i] for i in A])[1]
    g = coordinates([C[i] for i in B])[1]
    out = []
    for G in range(1024):
        z = common
        for j in members(G):
            z |= edge[j]
        assert z & mask(A + B + pivots) == 0
        w = G.bit_count()
        if w == 6:
            z |= mask(A[i] for i in members(f(syndrome(C, z))))
        if w > 6:
            z |= mask(A)
        if w == 8:
            z |= mask(B[i] for i in members(g(syndrome(C, z))))
        if w > 8:
            z |= mask(B)
        if w in (6, 8):
            assert syndrome(C, z) == 0
        out.append(z | p)
    assert syndrome(C, p) == 0 and syndrome(C, out[0]) != 0
    assert all(
        not (z & ~out[G | (1 << j)]) for G, z in enumerate(out) for j in range(10)
    )
    return p, out


def verify(out):
    P = Permissions(V)
    H = [set(members(z)) for z in out]
    sys = {i: P.install({i})[0] for i in set.union(*H)}
    oracle = {
        mask(i for i, (a, b) in enumerate(EDGES) if w[a] != w[b])
        for w in product(range(3), repeat=5)
    }
    yes = 0
    solver = z3.Solver()
    for G, S in enumerate(H):
        solver.push()
        solver.add([sys[j] for j in S])
        status = solver.check()
        hit = any(G & ~b == 0 for b in oracle)
        assert status == (z3.sat if hit else z3.unsat)
        if hit:
            model = solver.model()
            assert all(z3.is_true(model.eval(sys[j], model_completion=True)) for j in S)
            yes += 1
        solver.pop()
    assert yes == 958
    pure = [mask(i for i, e in enumerate(EDGES) if skip not in e) for skip in range(5)]
    balanced = sorted(b for b in oracle if b.bit_count() == 8)
    assert len(balanced) == 15
    print(
        "permissions, SAT, UNSAT, pure, balanced",
        N,
        yes,
        len(out) - yes,
        len(pure),
        len(balanced),
    )
    return pure + balanced


def signed(C, x, out, G):
    # Four nested tests. The first is true exactly when the all-false
    # assignment witnesses the input. Its codimension is N/8.
    D = Gates(N)
    tables = prepare(D, [gate ^ 1 for gate in D.X])

    def terms(j):
        for i, table in enumerate(tables):
            yield table[
                mask(
                    k for k, c in enumerate(C[5 * i : 5 * i + 5]) if ((c | 1) >> j) & 1
                )
            ]

    sums = [D.fold(D.xor, terms(j)) for j in range(R)]
    P = [D.X[p] ^ 1 for p in pivots]
    q0 = D.all(D.X[pos(*c)] for c in combinations(range(1, V + 1), 3))
    q1 = sums[0] ^ 1  # Include every raw bit, even those outside the free names.
    q2 = D.xor(P[2], sums[1]) ^ 1
    q3 = D.all(g ^ 1 for g in sums[2:])
    # Different leaves test different necessary conditions for SAT.
    spare = [pos(1, 2, j) // 8 for j in range(4, 8)] + [
        pos(11, 12, 13) // 8,
        pos(21, 22, 23) // 8,
    ]

    def full(i):
        return 255 << (8 * spare[i])

    def clause(i):
        return D.any(D.X[8 * spare[i] : 8 * spare[i] + 8])

    root = D.mux(
        q0,
        1,
        D.mux(q1, clause(0), D.mux(q2, clause(1), D.mux(q3, clause(2), clause(3)))),
    )
    Y = [out[g] for g in G]
    Pm = Permissions(V)
    Pm.check(set(members(x)), True)
    assert all(0 == x & ~y for y in Y)
    for i in (4, 5):
        assert not full(i) & out[-1]
    for s in (1, 2, 3):
        extra = sum(full(4 + i) for i in members(s))
        for base in (x, Y[0]):
            Y.append(base | extra)
    supporters = [1, *range(len(G) + 1, len(Y) + 1)]
    for idx in supporters:
        Pm.check(set(members(Y[idx - 1])), False)
    # Force each of the four latter leaves to reject in turn. At q3
    # flip a genuinely measured bit without changing earlier tests.
    changes = [1 << pivots[1], mask(pivots[1:]), 0]
    i = next(i for i, c in enumerate(C) if c >> 2)
    z = 1 << i
    z ^= 1 << (pivots[2] if C[i] & 2 else pivots[1])
    changes.append(z)
    cases = [x, *Y, 0] + [(x ^ b) | full(i) for i, b in enumerate(changes)]
    rows = [
        bytearray(
            1 - (int(t) >> (i % 8) & 1)
            for t in z.to_bytes(N // 8, "little")
            for i in range(8)
        )
        for z in cases
    ]
    tab = D.evaluate(rows)

    def path(j):
        return tuple((tab[a] >> j) & 1 for a in (q0, q1, q2, q3))

    assert all(
        path(i) == (0, 0, 0, 1) and (tab[root] >> i) & 1 for i in range(1 + len(G))
    )
    assert path(len(Y) + 1)[0] and (tab[root] >> (len(Y) + 1)) & 1
    for i, prefix in enumerate(((0, 1), (0, 0, 1), (0, 0, 0, 1), (0, 0, 0, 0))):
        j = len(Y) + 2 + i
        assert path(j)[: len(prefix)] == prefix and not (tab[root] >> j) & 1
    live = D.reachable(root)
    used = D.reachable(root, tab)
    assert all(used[D.X[i]] or used[D.X[i] ^ 1] for i in range(N))
    profiles = {tab[i] & mask(supporters) for i, b in enumerate(used) if b}
    assert 0 not in profiles
    least = next(
        test
        for k in range(1, 8)
        for test in combinations(supporters, k)
        if all(mask(test) & a for a in profiles)
    )
    assert len(least) > 1
    print("adaptive test path, rank at all ones", path(0), N // 8)
    print(
        "live binary, visited, smallest among seven",
        sum(live[D.offset :]),
        sum(used),
        least,
    )


if __name__ == "__main__":
    count()
    C, A, B = chart()
    x, out = graph_masks(C, A, B)
    print(
        "free triples, all signs in both spans, correction sets",
        comb(30, 3),
        10**3,
        len(A),
        len(B),
    )
    signed(C, x, out, verify(out))
