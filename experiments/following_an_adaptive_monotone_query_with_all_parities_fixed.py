"""Three rank leaves at a common dense parity vector.

One extra adaptive gate can lose on either side of a pivot. Each side
has its own set of switches and three independent correction sets.
These tiny leaves check the transfer only, not the asymptotic lower bound.
"""

from collections import Counter
from itertools import combinations, product
from math import comb
from random import Random

import z3
from check_binary_rank_selectors_on_both_affine_sat_restrictions import (
    decode_corner,
    permission_index,
)
from reading_a_sat_word_from_a_short_negative_support import Gates
from two_genuine_negative_rows_for_a_whole_sat_proof import Permissions
from two_independent_permission_sets_for_a_shared_linear_sketch import (
    coordinates,
    members,
)

V = 45
N = 8 * comb(V, 3)
R = 5


def index(*c):
    j = permission_index(V, c)
    assert decode_corner(V, j) == tuple(sorted(c, key=abs))
    return j


def data(b, i):
    return 3 + 7 * b + i


def value(b, i):
    return 24 + 7 * b + i


def predicate(u):
    # Select the columns whose absence bits are zero. Look for a
    # kernel word with the first coefficient one.
    return any(
        all((w & (i + 1)).bit_count() % 2 == 0 for i in members(127 ^ u))
        for w in (1, 3, 5, 7)
    )


def base():
    # Fix the first three variables to (0,0,1).
    S = {
        index(a, b, c)
        for a, b, c in product((1, -1), (2, -2), (3, -3))
        if (a, b, c) != (1, 2, -3)
    }

    def parity(p, q, r):
        for signs in product((-1, 1), repeat=3):
            if signs.count(-1) % 2:
                S.add(index(p * signs[0], q * signs[1], r * signs[2]))

    for b in range(3):
        for i, j in ((1, 2), (1, 4), (2, 4), (3, 4)):
            parity(value(b, i), value(b, j), value(b, i ^ j))
        S.update(index(-data(b, i), -value(b, i), 1) for i in range(1, 8))
    parity(*(value(b, 1) for b in range(3)))
    S.add(index(value(0, 1), 1, 2))
    return S


def release(cols):
    def syndrome(S):
        acc = 0
        for i in S:
            acc ^= cols[i]
        return acc

    switches = []
    safe = iter(index(3, i, j) for i, j in combinations(range(4, 25), 2))
    layers = {0, 4, 5, 7}
    for b in range(3):
        controls = [index(data(b, i), 1, 2) for i in range(1, 8)]
        switches.append(controls)
        G = []
        for _ in range(3):
            chosen = []
            while len(chosen) < R:
                e = next(safe)
                if coordinates([cols[i] for i in chosen + [e]])[0] is None:
                    chosen.append(e)
            G.append((chosen, coordinates([cols[i] for i in chosen])[1]))
        print("switches and three disjoint sets", controls, [v for v, _ in G])
        result = {}
        for u in range(128):
            if u.bit_count() not in layers:
                continue
            S = {controls[i] for i in members(u ^ 127)}
            for l, (seq, lookup) in zip((5, 4, 0), G, strict=True):
                if u.bit_count() < l:
                    S.update(seq)
                elif u.bit_count() == l:
                    S.update(seq[i] for i in members(lookup(syndrome(S))))
            assert syndrome(S) == 0
            result[u] = S
        assert all(S <= result[0] for S in result.values())
        assert not result[127]
        yield controls, result


def test_joins(results, static):
    P = Permissions(V)
    domains = {}
    labels = Counter()
    for u in results[0]:
        domains.setdefault((u.bit_count(), predicate(u)), u)
    solver = z3.Solver()
    solver.add(P.install(static))

    def check(x, y, z):
        want = predicate(x) and (predicate(y) or predicate(z))
        solver.push()
        solver.add(
            P.install(
                set().union(*(R[u] for u, R in zip((x, y, z), results, strict=True)))
            )
        )
        assert solver.check() == (z3.sat if want else z3.unsat)
        solver.pop()
        labels[want] += 1

    for x in results[0]:
        check(x, 0, 127)
        check(127, x, 0)
        check(127, 0, x)
    for xyz in product(domains.values(), repeat=3):
        check(*xyz)
    print("representative types and signed joins", len(domains), dict(labels))


def proof(cols, static, controls, results):
    P = Permissions(V)
    free = [index(1, 2, i) // 8 for i in (26, 27, 28, 29)]
    assert all(all(8 * i + j not in static for j in range(8)) for i in free)
    D = Gates(N)
    parity = [
        D.fold(D.xor, (a for a, v in zip(D.X, cols, strict=True) if v >> b & 1))
        for b in range(R)
    ]
    constant = 0
    for i, c in enumerate(cols):
        if i not in static:
            constant ^= c
    flag = D.all(w ^ int(not (constant >> b & 1)) for b, w in enumerate(parity))
    residual = [D.any(D.X[8 * i : 8 * i + 8]) for i in free[:2]]
    pivot = [D.X[i] for i in controls[2]]
    low = D.both(D.all(pivot), D.X[controls[0][0]])
    high = D.either(D.any(pivot), D.X[controls[1][0]])
    active = static.union(*(r[0] for r in results))
    freebits = []
    for i, c in enumerate(cols):
        if (
            i not in active
            and i // 8 not in free
            and coordinates([cols[q] for q in freebits] + [c])[0] is None
        ):
            freebits.append(i)
            if len(freebits) == R:
                break
    solve = coordinates([cols[q] for q in freebits])[1]
    rows = []
    tests = []
    for miss in (True, False):
        z = next(
            u for u in results[2] if u.bit_count() in (4, 5) and predicate(u) == miss
        )
        test = D.mux(flag, low if miss else high, high if miss else low)
        root = D.mux(test, *residual)

        def row(a, b, z=z):
            return static | results[0][a] | results[1][b] | results[2][z]

        x = row(127, 0) if miss else row(127, 127)
        y = row(0, 0) if miss else row(127, 0)
        assert x < y
        P.check(x, True)
        start = len(rows)
        for mask in range(8):
            J = (y if mask & 1 else x) | {
                8 * free[i + 2] + j
                for i, j in product(range(2), range(8))
                if mask >> (1 + i) & 1
            }
            if mask:
                P.check(J, False)
            rows.append(J)
        # Violate each residual triple in turn at the original sketch.
        for b in range(2):
            J = set(range(8 * free[b], 8 * free[b] + 8))
            residue = 0
            for i in J:
                residue ^= cols[i]
            J.update(freebits[i] for i in members(solve(residue)))
            assert not J & x
            P.check(x | J, False)
            rows.append(x | J)
        tests.append((start, miss, z, test, root))
    T = D.evaluate([bytearray(i not in row for i in range(N)) for row in rows])
    for start, miss, z, test, root in tests:
        assert T[flag] >> start & 3 == 3
        assert T[test] >> start & 3 == int(not miss) * 3
        assert T[root] >> start & 3 == 3
        assert T[flag] >> (start + 8) & 3 == 3
        assert T[test] >> (start + 8) & 3 == int(not miss) * 3
        assert T[root] >> (start + 8) & 3 == (1 if miss else 2)
        tab = [v >> start for v in T]
        visited = D.reachable(root, tab)
        assert all(visited[w] or visited[w ^ 1] for w in D.X)
        profile = {tab[i] & 254 for i, b in enumerate(visited) if b}
        assert 0 not in profile
        few = min(
            s.bit_count() for s in range(2, 256, 2) if all(k & s for k in profile)
        )
        print(
            "false negative at pivot, z, visited, negatives in pool",
            miss,
            z,
            sum(visited),
            few,
        )
    print("permissions, charged gates including duals", N, 2 * len(D.left))


if __name__ == "__main__":
    rng = Random(16122026)
    cols = [1 + 2 * rng.randrange(1 << (R - 1)) for _ in range(N)]
    static = base()
    controls, results = zip(*release(cols), strict=True)
    test_joins(results, static)
    proof(cols, static, controls, results)
