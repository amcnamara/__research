"""Use a binary test together with ternary measured questions on one strip."""

from itertools import combinations, product
from math import comb

from checking_a_cycle_of_locally_complete_ternary_strips import fixture, literal
from finding_a_cover_by_one_ternary_equation_per_square import STATES
from keeping_one_unseen_release_in_the_ternary_strip import Paired
from programming_a_single_ternary_strip_by_matching_requests import (
    close,
    design,
    pad,
    prescribe,
    values,
)
from recovering_the_clause_matrix_of_a_single_ternary_strip import probe
from releasing_one_vertex_of_a_programmed_matching import Model
from routing_low_degree_queries_to_active_ternary_sites import circuit, isolate
from testing_two_prescribed_readings_on_the_original_dense_clauses import graph, ports


def word(shape, H, bits, K):
    """Lift with construction labels, using one local word per selected colour."""
    k, U, V, _, d, gates = shape
    X = H | values(gates, bits)
    assert close(V, U, k, d, X)
    colors = [(X[j] + 2 * (j % 2)) % 3 for j in range(2 * len(U))]
    for x, y, z, t in ports(graph(len(U), k + 1)):
        colors.extend(
            STATES[(X[x] + d[x]) % 3, (X[y] + d[y] + 1) % 3, X[z], (X[t] + 2) % 3]
        )
    W = bytearray(len(K) + 1)
    for i, c in enumerate(colors):
        for v in range(3):
            for r in range(3):
                a = K[9 * i + 3 * v + r + 1]
                W[abs(a)] = (a > 0) == (r == (v - c) % 3)
    return W


def printed(seed):
    # Complete dual-rail rows. No arithmetic graph is needed for the sensors.
    signs = [1] * 8 + [-1] * 8
    rows = [{i, 8 + i} for i in range(8)] * 2
    shape = design(16, signs)
    k, U, _, Q, d, gates = shape
    H = prescribe(gates, Q, signs, rows)
    C, K = fixture(len(U), k, d, Q[0], Q[2], seed)
    J = [literal(K, e, t) for e, t in H.items()]
    D = pad(C, J)
    sensors = {
        (i, j): tuple(literal(K, probe(shape, i, j), (1 - t) % 3) for t in range(3))
        for i, j in combinations(range(8), 2)
    }
    keys = [z[2] for z in sensors.values()]
    assert len(set(keys) - set(J)) == 28 and min(keys) < 0 < max(keys)
    stats = []
    for weight in (0, 1, 3, 6):
        b = [int(i < weight) for i in range(8)]
        w = word(shape, H, b + [1 - x for x in b], K)
        w.extend(bytes(2 * len(J)))
        assert all(any(w[abs(e)] == (e > 0) for e in clause) for clause in D)
        sums = {}
        for (i, j), triple in sensors.items():
            assert [a for a, e in enumerate(triple) if w[abs(e)] == (e > 0)] == [
                b[i] + b[j]
            ]
            sums[i, j] = b[i] + b[j]
        v = sum(sums[i, i + 1] for i in range(0, 8, 2)) % 3
        parity = sum(w[abs(e)] == (e > 0) for e in keys) % 2
        assert (v, parity) == (weight % 3, comb(weight, 2) % 2)
        assert (not (v or parity)) == (weight == 0)
        stats.append((weight, v, parity))
    print(
        "signed",
        seed,
        len(C),
        len(D),
        len(K),
        keys[:3],
        sum(v < 0 for v in keys),
        stats,
        flush=True,
    )


def sum_row(L):
    return [(dict.fromkeys(range(L), 1), 0)]


def interpolation():
    # On n active guard positions we only observe weights divisible by three.
    # Reduce the binomial evaluation matrix modulo two by independent columns.
    for n in range(201):
        m = n // 3
        pivots = {}
        for j in range(m + 1):
            w = sum((comb(3 * i, j) % 2) << i for i in range(m + 1))
            while w and (w.bit_length() - 1) in pivots:
                w ^= pivots[w.bit_length() - 1]
            assert w
            pivots[w.bit_length() - 1] = w
        assert len(pivots) == m + 1
    tested = 0
    for L in range(1, 7):
        for p in range(2 * L + 1):
            frozen = set(range(p))
            d = (2 * L - p) // 3
            if d:
                assert isolate(L, sum_row(L), frozen, d - 1) is None
            P = isolate(L, sum_row(L), frozen, d)
            assert P and max(map(len, P)) == d
            for x in product(range(2), repeat=2 * L - p):
                if sum(x) % 3 == 0:
                    assert (sum(all(x[i - p] for i in row) for row in P) % 2) == (
                        not any(x)
                    )
            tested += 1
    # Every one-row constraint on four trits, with all paired names present.
    rows = set()
    for v in product(range(3), repeat=4):
        if not any(v):
            continue
        B = [(dict(enumerate(v)), 0)]
        assert isolate(4, B, (), 1) is None
        if isolate(4, B, (), 2) is not None:
            rows.add(v)
    # Test all Boolean inputs independently, using the symmetric separator.
    for b in product(range(2), repeat=8):
        z = sum(b) % 3
        y = sum(i * j for i, j in combinations(b, 2)) % 2
        assert (not (y or z)) == (not any(b))
    assert rows == {(1,) * 4, (2,) * 4}
    print("interpolation", 201, tested, "one-row separators", len(rows), flush=True)


def blocks(d):
    cols = list(product(range(3), repeat=d))[1:]
    # The unit columns give the input, then every
    # other coordinate is determined. Kernel dimension d.
    L = len(cols)
    units = [cols.index(t) for t in cols if sum(t) == 1]
    units.reverse()
    rows = []
    for j, t in enumerate(cols):
        if j not in units:
            rows.append(
                ({j: -1} | {u: v for u, v in zip(units, t, strict=True) if v}, 0)
            )
    for x in product(range(3), repeat=d):
        z = [sum(a * b for a, b in zip(t, x, strict=True)) % 3 for t in cols]
        assert all(sum(v * z[i] for i, v in f.items()) % 3 == 0 for f, _ in rows)
        assert z.count(1) == (3 ** (d - 1) if any(x) else 0)
    assert len(rows) == L - d
    return rows


def rank_budget():
    for d in range(1, 6):
        R = blocks(d)
        L = 3**d - 1
        for D in (1, 2, 5):
            m = 2 * D * L
            assert 3 ** (2 * D * d) <= sum(2**i * comb(m, i) for i in range(2 * D + 1))
        if d == 1:
            assert isolate(L, R, (), 1)
            A = R + [({i + L: v for i, v in f.items()}, 0) for f, _ in R]
            assert isolate(2 * L, A, (), 1) is None and isolate(2 * L, A, (), 2)
    print("nonzero columns of lengths", [3**d - 1 for d in range(1, 6)], flush=True)


def translated():
    # A direct function-space certificate saves the full 2^1024 enumeration.
    for d in (1, 2, 4):
        assert isolate(512, [({i: 1}, 0) for i in range(312)], (), 2 * d) is None
    # Independent truth check, including irregular frozen sets.
    from random import Random

    rng = Random(13)
    yes = 0
    for _ in range(150):
        L = rng.randint(1, 4)
        frozen = {i for i in range(2 * L) if rng.randrange(4) == 0}
        rows = [
            (dict(enumerate(rng.choices(range(3), k=L))), 0)
            for _ in range(rng.randrange(6))
        ]
        d = rng.randrange(4)
        free = set(range(2 * L)) - frozen
        pts = [
            x
            for x in product(range(2), repeat=2 * L)
            if not any(x[i] for i in frozen)
            and all(
                sum(c * (x[2 * i] + x[2 * i + 1]) for i, c in f.items()) % 3 == 0
                for f, _ in rows
            )
        ]
        # Column span on all admissible points. The first row is the origin.
        basis = {}
        for r in range(d + 1):
            for term in combinations(sorted(free), r):
                v = sum(int(all(x[i] for i in term)) << j for j, x in enumerate(pts))
                while v:
                    p = v.bit_length()
                    if p not in basis:
                        basis[p] = v
                        break
                    v ^= basis[p]
        P = isolate(L, rows, frozen, d)
        assert (P is not None) == (1 in basis)
        if P is not None:
            yes += 1
            assert max(map(len, P)) <= d
            for j, x in enumerate(pts):
                assert sum(all(x[i] for i in term) for term in P) % 2 == (j == 0)
    print("independent columns", yes, 150 - yes, flush=True)


def two_rows():
    # Row operations and coordinate permutations put every rank-two
    # system in one of the following lists. Repeated columns are retained.
    from itertools import combinations_with_replacement

    stats = []
    for L in (5, 6):
        total = yes = 0
        for rest in combinations_with_replacement(product(range(3), repeat=2), L - 2):
            cols = ((1, 0), (0, 1), *rest)
            R = [(dict(enumerate(row)), 0) for row in zip(*cols, strict=True)]
            total += 1
            p = isolate(L, R, (), 2)
            if p is not None:
                yes += 1
                for b in product(range(2), repeat=2 * L):
                    if any(
                        sum(b[i] * cols[i // 2][j] for i in range(2 * L)) % 3
                        for j in range(2)
                    ):
                        continue
                    assert sum(all(b[i] for i in term) for term in p) % 2 == (
                        not any(b)
                    )
        stats.append((L, total, yes))
    assert stats == [(5, 165, 29), (6, 495, 0)]
    print("two rows", stats, flush=True)


def private(seed):
    # Here the verifier is given only the new shuffled clauses, together
    # with the signed request positions and the parity test. Check both
    # alternative core fillings and the parity of opposite rails.
    from checking_matching_requests_without_the_construction_labels import shuffle
    from programming_a_single_ternary_strip_by_matching_requests import encode
    from reading_dense_ternary_equations_on_the_actual_strip import Strip
    from recovering_the_clause_matrix_of_a_single_ternary_strip import recover
    from routing_low_degree_queries_to_active_ternary_sites import (
        Frontier,
        forward,
        product_test,
        terms,
    )

    C, J, L = encode(3, [1, -1], [{0, 2}, {0, 2}], seed)
    D, tr = shuffle(pad(C, J), seed + 14)
    R = recover(D)
    t = tr(L[1][1])
    a, b = map(tr, (L[0][1], L[2][1]))
    S = Strip(R, {abs(t): int(t > 0)})
    U = Frontier([], {}, {})
    totals = []
    for r in (0, 1):
        bits = (r, 1, 1 - r)
        old = S.recover(bits.__getitem__, lambda _i: 0)
        new = S.recover(bits.__getitem__, lambda _i: 1)
        i = next(i for i in sorted(R.names) if new[i] != old[i])
        for change, y in product(range(2), repeat=2):
            tests = [
                {(abs(a),): 1, (abs(b),): 1, (): y + int(a < 0) + int(b < 0)},
                {(i,): 1, (): old[i] ^ change},
            ]
            P = terms(
                lambda ask, bits=bits: S.reader(bits.__getitem__, ask),
                product_test(tests, field=2),
                S.tape,
                field=2,
            )
            w = forward(P, {}, 3, S.tape, U, field=2)
            assert (w is not False) == bool(y)
            if w is not False:
                W = S.recover(bits.__getitem__, lambda k, w=w: w.get(k, 0))
                assert W[i] == old[i] ^ change
                assert sum(W[abs(e)] == (e > 0) for e in (a, b)) == y
                totals.append((r, change))
    print("private", seed, len(D), a, b, totals, flush=True)


def dense():
    # On the pinned false target all charge bits are one.
    M = Model(2, [(), ()])
    A = Paired(M, 4)
    targets = dict.fromkeys(range(M.h), 2)
    q = {(x,): 1 for x in M.pay}
    assert circuit(A, {}, [q], targets, sum_row(4), field=2) is None
    # One coordinate at zero instead of the sum. This has the same rank
    # but six independent free Boolean inputs.
    rows = [({0: 1}, 0)]
    for v in (0, 1):
        w = circuit(A, {}, [q | {(): v}], targets, rows, field=2)
        assert w is not None and bool(w) == (v == 0)
        if w:
            assert w[M.digits[0][0]] == w[M.digits[1][0]] == 0
            assert all(w[i] == 1 for i in M.pay)
    print(
        "binary reader one rank",
        "excluded sum from guarantee",
        "one coordinate hit / empty",
        flush=True,
    )


if __name__ == "__main__":
    interpolation()
    rank_budget()
    translated()
    two_rows()
    dense()
    for seed in (37, 38):
        private(seed)
        printed(seed)
