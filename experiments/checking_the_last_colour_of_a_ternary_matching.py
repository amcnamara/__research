"""Check incompatible horizontal sums and the forced alternative on a growing matching."""

from collections import Counter
from itertools import product
from random import Random

from extending_two_nearby_colours_on_a_ternary_circulant import near, signed
from retaining_a_matching_of_requested_ternary_colours import (
    f,
    pairs,
    read,
    solve,
    step,
)
from retaining_one_ternary_reading_while_choosing_another import (
    frames,
    legal,
    order,
    partitions,
    positive,
    read_many,
)
from testing_two_prescribed_readings_on_the_original_dense_clauses import (
    Field,
    Selector,
    calls,
    controls,
    fixture,
    graph,
    joint_check,
    packet,
    ports,
    probe,
    width,
)


def model(m, r=26):
    assert m >= 3 and m % 2 and r >= 26 and not r % 2
    n = 4 * r * m + 4
    k = 2 * m - 1
    L = n // 2
    T = L // 2
    U = [(2 * i + 1, 2 * i) for i in range(n)]
    a = [(1 + 2 * m * j) % n for j in range(L)]
    top = [(x + k) % n for x in a]
    q = [U[x][0] for x in top]
    delta = dict.fromkeys(range(2 * n), 0)
    for j, x in enumerate(a):
        u, v, d = (
            (0, 0, 0)
            if j in (0, 1)
            else (0, 0, 2)
            if j == T
            else (0, 0, 1)
            if j == T + 1
            else (1, 2, 0)
        )
        delta[U[a[j - 1]][1]] = u
        delta[U[top[j - 1]][1]] = v
        delta[U[x][0]] = d
    assert all(U[(x - k) % n][0] == q[(j - T - r - 2) % L] for j, x in enumerate(a))
    return n, k, U, q, delta


def sample(m, seed, r=26):
    n, k, _U, q, d = model(m, r)
    C, K = fixture(n, k, d, q[5], q[6], seed)
    J = [[K[9 * e + 1 + 3 * ((t + 2) % 3)] for t in range(3)] for e in q]
    return C, J


def demand(J, t, j=10):
    return [A[0] for i, A in enumerate(J) if i not in (j, 5, 6)] + (
        [J[j][t]] if t is not None else []
    )


def expected(j, T, r):
    if j in (5, 6):
        return ()
    if j == 2 * T - 1 or j < T - r:
        return (1,)
    if T < j < 2 * T - r:
        return (2,)
    return ()


def direct(m, r):
    # Independently multiply nine by nine Boolean relations, without elimination.
    from functools import cache

    import numpy as np

    n, k, U, q, d = model(m, r)
    T = n // 4
    L = 2 * T

    @cache
    def relation(u, v, b, p, z):
        def ok(x, y, X, Y):
            return (x + y) % 3 == (X + Y) % 3 and (x == y or X == Y)

        return np.array(
            [
                [
                    any(
                        ok((x + u) % 3, p, X, w) and ok((y + v) % 3, (w + b) % 3, Y, z)
                        for w in range(3)
                    )
                    for X, Y in pairs
                ]
                for x, y in pairs
            ]
        )

    ops = []
    for e in q:
        top = e // 2
        i = (top - k) % n
        ops.append((d[U[i - k - 1][1]], d[U[i - 1][1]], d[U[i][0]]))
    M = relation(1, 2, 0, 0, 0)
    assert np.array_equal(M @ M, M @ M @ M @ M)

    def check(j, x, t):
        A = [0] * L
        A[j] = x
        A[5], A[6] = t, -t % 3
        X = np.eye(9, dtype=bool)
        for a, op in enumerate(ops):
            X = X @ relation(*op, A[(a - T - r - 2) % L], A[a])
        return bool(X.trace())

    count = Counter()
    for j in range(L):
        if j in (5, 6):
            continue
        vals = tuple(x for x in range(3) if any(check(j, x, t) for t in range(3)))
        assert vals == expected(j, T, r), (j, T, r, vals)
        count[vals] += 1
    assert count[1,] + count[2,] == L - 2 * r - 2
    print("single changes", m, r, L, sorted(count.items()), flush=True)


def min_cost(U, k, d, assign, pref):
    # Least Hamming distance among *all* compatible choices of equalities.
    n = len(U)
    i = next(i for i, (j, t) in enumerate(U) if j not in assign)
    H = {(w, w): 0 for w in pairs}
    for _ in range(n // 2):
        u, v, c = d[U[i - k - 1][1]], d[U[i - 1][1]], d[U[i][0]]
        a = U[i - k][0]
        j = (i + k) % n
        p, q = (assign[a] + d[a]) % 3, assign[U[j][0]]
        T = step(u, v, c, p, q)
        K = {}
        for (origin, (x, y)), val in H.items():
            for (X, Y), b in T[x, y]:
                cost = val
                cost += X != b if pref[i] else (x + u) % 3 != p
                cost += Y != q if pref[j] else (y + v) % 3 != (b + c) % 3
                key = origin, (X, Y)
                K[key] = min(K.get(key, n + 1), cost)
        H = K
        i = (i + k + 1) % n
    return min((t for (x, y), t in H.items() if x == y), default=n + 1)


def compare(C, J):
    M = f.RainbowSource(C)
    rare = {
        s.sites[b.bit_length() - 1] * (-1 if m & b else 1): i
        for i, (s, (b, m)) in enumerate(zip(M.source.cores, M.local))
    }
    sides, E = f.identify(M.triples, parallel=True)
    part = next(iter(partitions(sides, E)))
    _, D = frames(E, part)
    rows, P, form, d, e, g, h, S, _v = next(positive(E, D, rare[J[0]]))
    k, U = order(P)
    k -= 1
    links = {
        label: (j, (a * x + b) % 3)
        for j, (a, b) in form.items()
        for (x, y), label in E[j][2].items()
    }
    fixed = dict(links[rare[l]] for l in J)
    I, _ = f.choose(*f.equations(rows))
    assert len(I) == len(P)
    line = {row[2]: i % 2 for row, i in zip(P, I)} | {
        row[3]: i % 2 for row, i in zip(P, I)
    }
    costs = [
        min(
            min_cost(
                U, k, d, fixed | {g: t, h: (-S - t) % 3}, [side ^ line[a] for a, b in U]
            )
            for t in range(3)
        )
        for side in (0, 1)
    ]
    assert min(costs) > 3 and max(costs) <= len(P)
    assert read_many(C, J) is None
    return width(P, e), costs


def programming():
    # At the first copy the boundary state is 20. At the second it is 00.
    # In the first, the second lower cell is forced to the bit being tested.
    for bit in range(2):
        content = (bit, bit, 0, bit)
        A = [((2, 0), ())]
        B = {(0, 0)}
        for q in content:
            A = [
                ((X, Y), w + ((int((x + 1) % 3 == 0), int(X == b)),))
                for (x, y), w in A
                for (X, Y), b in step(1, 2, 0, 0, q)[x, y]
            ]
            B = {t for r in B for t, _ in step(1, 2, 0, q, 0)[r]}
        assert (0, 0) in B
        choices = {w[1] for r, w in A if r == (2, 0)}
        assert choices == {(1 - bit, bit)}
    print("two local strings with forced opposite choices")


def coded(J, m, r, bits):
    # J contains one triple per column. No constraint on q[5], q[6].
    assert 16 + 8 * len(bits) <= r * m + 1 - r - 2
    values = [0] * len(J)
    values[10] = 1
    for j, t in enumerate(bits):
        u = 18 + 8 * j
        values[u : u + 4] = t, t, 0, t
    return [z[t] for j, (z, t) in enumerate(zip(J, values)) if j not in (5, 6)]


def signed_trials():
    last = []
    for m, r in ((3, 26), (5, 28), (7, 30)):
        for s in (37, 38):
            C, J = sample(m, s, r)
            H = demand(J, 1)
            W = read(C, H, A := [])
            D, X = joint_check(C, H, W)
            print("hits", m, r, s, len(C), len(H), J[10], A, compare(C, H), flush=True)
            assert read(C, demand(J, 0)) is False
            assert read(C, demand(J, 2)) is False
            if m == 3:
                K = Selector(X, D, s - 37)
                b = 2 * len(X)
                assert K.variables[b : b + 2] == bytes((38 - s, s - 37))
                probe(Field(K.Q), K)
                last.append(K.variables[b + 1])
                R = read(C, demand(J, None))
                joint_check(C, H, R)
                for j in (11, len(J) // 2 + 10):
                    block = demand(J, 1 if j == 11 else 2, j)
                    joint_check(C, block, read(C, block))
                # These three changes give an extension for every pair
                # in the zero list. Check every colour at selected pairs too.
                for bits in product(range(2), repeat=3):
                    G = coded(J, m, r, bits)
                    joint_check(C, G, read(C, G))
                print("matching blocks", s, 8, flush=True)
                for a, b in ((0, 10), (10, 11), (10, len(J) // 2 + 10)):
                    vals = signed(C, J[a][0], J[b][0], backend=near)
                    assert set(vals) == set(product(J[a], J[b]))
                    for keys, X in vals.items():
                        joint_check(C, keys, X)
    return last


def cycles():
    # Direct brute force with more than one long circuit and a missing entry.
    rng = Random(1816)
    count = 0
    for n, k in ((8, 3), (12, 3), (12, 5)):
        U = [(2 * i + 1, 2 * i) for i in range(n)]
        P = ports(graph(n, k + 1))
        for trial in range(18):
            g, h = 1, 5
            d = {j: rng.randrange(3) for j in range(2 * n)}
            d[0] = (d[0] - sum(d.values())) % 3
            S = rng.randrange(3)
            J = {a: rng.randrange(3) for a, b in U[6::2]}
            W = solve(U, k, d, g, h, S, J, [])
            # Directly enumerate free wires in vertex order.
            answer = False
            for t, u in product(range(3), repeat=2):
                B = J | {g: t, h: (-S - t) % 3, 9: u}

                def extend(j, A, n=n, P=P, d=d):
                    if j == n:
                        return True
                    row = P[j]
                    free = [e for e in row if e not in A]
                    for x in product(range(3), repeat=len(free)):
                        L = A | dict(zip(free, x))
                        if legal([row], d, L) and extend(j + 1, L):
                            return True
                    return False

                if extend(0, B):
                    answer = True
                    break
            assert bool(W) == answer
            if W:
                assert legal(P, d, W)
            count += 1
    print("independent multiple circuits", count, flush=True)


if __name__ == "__main__":
    programming()
    for a, b in ((3, 26), (3, 28), (5, 26)):
        direct(a, b)
    last = signed_trials()
    cycles()
    controls()
    calls(packet(), last)
