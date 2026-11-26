"""Exact finite checks for the homogeneous grid and its positive cut weights."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import prod
from random import Random


@cache
def spaces(d):
    """Reduced echelon bases, stored as binary vectors with smallest pivot first."""
    result = []
    for size in range(d + 1):
        for pivots in combinations(range(d), size):
            choices = [(i, j) for i, p in enumerate(pivots)
                       for j in range(p + 1, d) if j not in pivots]
            for mask in range(1 << len(choices)):
                basis = [1 << p for p in pivots]
                for k, (i, j) in enumerate(choices):
                    if mask >> k & 1:
                        basis[i] |= 1 << j
                result.append(tuple(basis))
    return result


def apply(matrix, x):
    value = 0
    for j, column in enumerate(matrix):
        if x >> j & 1:
            value ^= column
    return value


def rank(vectors):
    pivots = {}
    for x in vectors:
        while x:
            k = x.bit_length()
            if k not in pivots:
                pivots[k] = x
                break
            x ^= pivots[k]
    return len(pivots)


def matrix(d, entries):
    columns = [0] * d
    for i, j in entries:
        columns[j] |= 1 << i
    return tuple(columns)


def grid_profile(d, matrices):
    return Counter((len(basis), rank(apply(A, x) for A in matrices for x in basis))
                   for basis in spaces(d))


def kernel_pairs(profile, d, s):
    return sum(count * prod((1 << s) - (1 << k) for k in range(i))
               * (1 << (s * (d - j))) for (i, j), count in profile.items())


def check_grid():
    rng = Random(271828)
    comparisons = 0
    for d in range(1, 4):
        identity = tuple(1 << i for i in range(d))
        for _ in range(12):
            matrices = [identity] + [tuple(rng.randrange(1 << d) for _ in range(d))
                                     for _ in range(2)]
            profile = grid_profile(d, matrices)
            for s in range(1, 4):
                pairs = sum(1 << (s * (d - rank(apply(A, x) for A in matrices for x in xs)))
                            for xs in product(range(1 << d), repeat=s))
                assert pairs == kernel_pairs(profile, d, s)
                comparisons += 1
            s = d * d + 5
            invariant = sum(count for (i, j), count in profile.items() if i == j)
            normalized = Fraction(kernel_pairs(profile, d, s), 1 << (s * d))
            assert abs(normalized - invariant) <= Fraction(invariant, 16)

    # A literal character sum for X=Y=F_2^2, four independent third-group bits.
    signed_sum = 0
    for x, y, z in product(range(4), range(4), range(16)):
        xy = sum(((x >> i & 1) & (y >> j & 1)) << (2 * i + j)
                 for i, j in product(range(2), repeat=2))
        signed_sum += (-1) ** ((xy & z).bit_count() % 2)
    assert Fraction(signed_sum, 256) == Fraction(kernel_pairs({(0, 0): 1, (1, 1): 1}, 1, 2), 16)
    return comparisons


def quiver_matrices(reverse):
    # Vertex coordinates 0,1. One auxiliary has coordinates 2,3 in the
    # forward direction. Add coordinates 4,5 in the reverse direction if needed.
    d = 6 if reverse else 4
    blocks = [(0,), (1,), (2, 3)] + ([(4, 5)] if reverse else [])
    matrices = [matrix(d, [(i, i) for i in block]) for block in blocks]
    arrows = [(2, 0), (1, 3)] + ([(4, 1), (0, 5)] if reverse else [])
    return matrices + [matrix(d, [edge]) for edge in arrows]


def check_quiver():
    tables = []
    for reverse in (False, True):
        d = 6 if reverse else 4
        mats = quiver_matrices(reverse)
        table = [[0, 0], [0, 0]]
        for basis in spaces(d):
            dim = len(basis)
            if rank(apply(A, x) for A in mats for x in basis) != dim:
                continue
            bits = [int(rank((*basis, 1 << k)) == dim) for k in (0, 1)]
            table[bits[0]][bits[1]] += 1
        tables.append(table)
        s = 2 * d + 6
        normalized = Fraction(kernel_pairs(grid_profile(d, mats), d, s), 1 << (s * d))
        count = sum(map(sum, table))
        assert count * (1 - Fraction(2 * d, 1 << s)) <= normalized <= count + Fraction(1, 64)
    W, S = tables
    assert W == [[2, 5], [1, 2]] and S == [[4, 5], [5, 4]]
    assert all(W[a][b] ** 2 == S[a][b] * Fraction(5) ** (b - a)
               for a, b in product(range(2), repeat=2))

    # Verify actual path choices first, then all corrected spin contributions.
    unary = [sum(list(p) == sorted(p) and p[-1] <= bit
                 for p in product(range(2), repeat=4)) for bit in range(2)]
    assert unary == [1, 5]
    checked = 0
    for n in range(2, 5):
        edges = list(combinations(range(n), 2))
        for multiplicities in product(range(3), repeat=len(edges)):
            imbalance = [0] * n
            for (v, w), m in zip(edges, multiplicities):
                imbalance[v] -= m
                imbalance[w] += m
            constant = 5 ** sum(max(v, 0) for v in imbalance)
            for bits in product(range(2), repeat=n):
                symmetric = prod(S[bits[v]][bits[w]] ** m for (v, w), m in zip(edges, multiplicities))
                directed = prod(W[bits[v]][bits[w]] ** (2*m) for (v, w), m in zip(edges, multiplicities))
                paths = prod((unary[bits[v]] if delta < 0 else unary[1 - bits[v]]) ** abs(delta)
                             for v, delta in enumerate(imbalance))
                assert directed * paths == constant * symmetric
                checked += 1
    return tables, checked


def circuit_penalty(n, gates):
    terms = Counter()

    def add(coef, *variables):
        terms[tuple(sorted(set(variables)))] += coef

    for z, gate in enumerate(gates, start=n):
        if len(gate) == 1:
            a, = gate
            add(1)
            add(-1, a)
            add(-1, z)
            add(2, a, z)
        else:
            a, b = gate
            add(1, a, b)
            add(-2, a, z)
            add(-2, b, z)
            add(3, z)
    add(1)
    add(-1, n + len(gates) - 1)
    return terms


def cut_instance(terms, reference):
    signed = Counter()
    for scope, coef in terms.items():
        if len(scope) == 1:
            signed[scope[0], reference] -= 2 * coef
        elif len(scope) == 2:
            a, b = scope
            signed[a, b] += coef
            signed[a, reference] -= coef
            signed[b, reference] -= coef
    constant = -2 * terms[()]
    v0 = reference + 1
    heavy = sum(map(abs, signed.values())) + abs(constant) + 1
    edges = [(v, v + v0, heavy) for v in range(v0)]
    edges.extend((a, b if coef > 0 else b + v0, abs(coef))
                 for (a, b), coef in signed.items() if coef)
    target = v0 * heavy - sum(min(0, c) for c in signed.values()) - constant
    return edges, target


def check_circuits():
    circuits = [(1, []), (1, [(0,)]), (2, [(0, 1)]), (1, [(0, 0)]),
                (1, [(0,), (0, 1)]), (2, [(0, 1), (2,)]),
                (2, [(1,), (0, 2)]), (1, [(0,), (0, 1), (2,)])]
    tested = 0
    counts = []
    for n, gates in circuits:
        solutions = 0
        for xs in product(range(2), repeat=n):
            values = list(xs)
            for gate in gates:
                if len(gate) == 1:
                    values.append(1 - values[gate[0]])
                else:
                    values.append(values[gate[0]] & values[gate[1]])
            solutions += values[-1]
        counts.append(solutions)
        terms = circuit_penalty(n, gates)
        qb = n + len(gates)
        edges, target = cut_instance(terms, qb)
        width = 2 * (qb + 1)
        hist = Counter()
        for bits in product(range(2), repeat=width):
            score = sum(w for u, v, w in edges if bits[u] != bits[v])
            hist[score] += 1
            if all(bits[i] != bits[i+qb+1] for i in range(qb+1)):
                x = [bit ^ bits[qb] for bit in bits[:qb]]
                p = sum(c * prod(x[i] for i in scope) for scope, c in terms.items())
                assert score == target - 2*p
            else:
                assert score < target
            tested += 1
        assert max(hist) <= target and hist[target] == 2 * solutions
        # Exact low-temperature tail using a common positive denominator.
        delta = Fraction(1, 16)
        L = 4 * (width + 5)
        assert (sum(hist.values()) - hist[target]) * Fraction(4, 5) ** L <= delta
    return counts, tested


if __name__ == "__main__":
    print("literal tuple/grid identities:", check_grid())
    tables, comparisons = check_quiver()
    print("directed and symmetric submodule tables:", tables)
    print("acyclic compensated spin weights:", comparisons)
    counts, comparisons = check_circuits()
    print("circuit solution counts:", counts)
    print("weighted-cut spin assignments:", comparisons)
