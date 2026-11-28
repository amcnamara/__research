"""Exact slice optima and determinantal controls for ternary clone matrices."""

from itertools import combinations, product
from fractions import Fraction
from math import comb, e, log
from random import Random

from spanning_tree_clause_selection import determinant


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def gram(rows):
    columns = list(zip(*rows))
    return [[dot(x, y) for y in columns] for x in columns]


def submatrix(matrix, rr, cc):
    return [[matrix[i][j] for j in cc] for i in rr]


def elementary(matrix, k):
    # Newton identities for the coefficient of z^k in det(I+zM).
    if k == len(matrix):
        return determinant(matrix)
    traces, coefficients, power = [], [1], matrix
    for j in range(1, k+1):
        traces.append(sum(row[i] for i, row in enumerate(power)))
        total = sum((-1)**i * traces[i] * coefficients[j-1-i] for i in range(j))
        assert total % j == 0
        coefficients.append(total//j)
        if j < k:
            columns = list(zip(*matrix))
            power = [[dot(row, col) for col in columns] for row in power]
    return coefficients[-1]


def greedy_minor(matrix, k):
    rr, cc = list(range(len(matrix))), list(range(len(matrix[0])))
    current = elementary(gram(matrix), k)
    initial = current
    for choosing_columns in (True, False):
        choices = cc if choosing_columns else rr
        while len(choices) > k:
            trials = []
            for reject in choices:
                remaining = [v for v in choices if v != reject]
                small = submatrix(matrix, rr, remaining) if choosing_columns else submatrix(matrix, remaining, cc)
                trials.append((elementary(gram(small), k), reject))
            # Every minor survives precisely size-k of the trial deletions.
            assert sum(value for value, _ in trials) == (len(choices)-k)*current
            current, rejected = max(trials)
            choices.remove(rejected)
    result = abs(determinant(submatrix(matrix, rr, cc)))
    assert result**2 == current
    assert current*comb(len(matrix), k)*comb(len(matrix[0]), k) >= initial
    return result


def batch_checks():
    rng = Random(7740)
    determinants = []
    for side in (3, 5):
        n, t = 3*side, side
        underlying = [(x, side+(x+h) % side, 2*side+(x+2*h) % side)
                      for h in range(t) for x in range(side)]
        assert len({pair for row in underlying for pair in combinations(row, 2)}) == 3*len(underlying)
        for signed, trim in ((False, 0), (True, 0), (True, 2)):
            keep = rng.sample(underlying, len(underlying)-trim)
            rows = []
            for sites in keep:
                row = [0]*n
                for v in sites:
                    row[v] = rng.choice((-1, 1)) if signed else 1
                rows.append(row)
            g = gram(rows)
            squared = sum((v-int(i==j)*t)**2 for i, row in enumerate(g) for j, v in enumerate(row))
            deficit = sum((t-g[i][i])**2 for i in range(n))
            assert squared == deficit + 6*len(rows)
            assert deficit <= 3*t*trim
            determinants.append(greedy_minor(rows, 5 if side == 3 else 10))
    assert max(determinants) > 1
    return determinants


def slice_case(rows, forms, corrections, weights):
    n = len(rows[0])
    reduced = [[a-sum(u*w[j] for u, w in zip(correct, forms)) for j, a in enumerate(row)]
               for row, correct in zip(rows, corrections)]
    stacked = reduced + forms
    for k in range(1, n+1):
        for rr in combinations(range(len(stacked)), k):
            for cc in combinations(range(n), k):
                assert abs(determinant(submatrix(stacked, rr, cc))) <= 1
    # Check the attainable vertices of the slab objective's linearity cells.
    # The original sum of slacks is affine on each cell, so these suffice.
    bitwords = list(product((0, 1), repeat=n))
    targets = {tuple(dot(w, x) for w in forms) for x in bitwords}
    endpoints = [((sum(row)-1)//2, (sum(row)+1)//2) for row in rows]
    def loss(x):
        slacks = [max(0, l-dot(row, x), dot(row, x)-u) for (l, u), row in zip(endpoints, rows)]
        native = [int(abs(dot(row, tuple(2*y-1 for y in x))) == 3) for row in rows]
        assert slacks == native
        return dot(weights, native)
    vertices = 0
    global_best = None
    for target in targets:
        candidates = {(tuple(int(i == j) for j in range(n)), bit) for i in range(n) for bit in (0, 1)}
        for row, correct, interval in zip(reduced, corrections, endpoints):
            candidates.update((tuple(row), b-dot(correct, target)) for b in interval)
        solutions = set()
        for active in combinations(sorted(candidates), n-len(forms)):
            matrix = forms + [a for a, _ in active]
            det = determinant([list(row) for row in matrix])
            if not det:
                continue
            assert abs(det) == 1
            rhs = list(target) + [b for _, b in active]
            vertex = tuple(determinant([[rhs[i] if j == h else v for j, v in enumerate(row)]
                                        for i, row in enumerate(matrix)])//det for h in range(n))
            if all(0 <= v <= 1 for v in vertex):
                solutions.add(vertex)
        assert solutions and all(tuple(dot(w, x) for w in forms) == target for x in solutions)
        optimum = min(loss(x) for x in solutions)
        assert optimum == min(loss(x) for x in bitwords if tuple(dot(w, x) for w in forms) == target)
        vertices += len(solutions)
        global_best = optimum if global_best is None else min(global_best, optimum)
    assert global_best == min(map(loss, bitwords))
    return global_best, vertices


def slice_checks():
    # An integer sum of two site bits, plus a row that breaks their symmetry.
    rows = [[1, 1, 1, 0], [1, 1, -1, 0], [1, 1, 0, 1], [1, 1, 0, -1], [1, 0, 1, 1]]
    opt, count = slice_case(rows, [[1, 1, 0, 0]], [[1]]*4+[[0]], [3, 2, 1, 1, 4])
    assert opt == 0
    # Every sign word fails one of four tests, even when the weights differ.
    rows = [[1, a, b] for a, b in product((-1, 1), repeat=2)]
    opt, count2 = slice_case(rows, [[1, 0, 0], [0, 1, 0]], [row[:2] for row in rows], [4, 1, 2, 3])
    assert opt == 1
    return count+count2


def check_partial_decoder():
    values = [Fraction(i, 8) for i in range(9)]
    cases = 0
    for a in values[1:5]:
        minimum = None
        for x, y, z in product(values, repeat=3):
            mono = x*y*z + (1-x)*(1-y)*(1-z)
            if min(x, y, z) >= a:
                minimum = mono if minimum is None else min(minimum, mono)
            if mono < a*a:
                assert min(x, y, z) < a and max(x, y, z) > 1-a
            cases += 1
        assert minimum == a*a
    return cases


def check_rank_bound():
    cases = 0
    for blocks in range(1, 7):
        size = 2*blocks
        for changed in range(blocks+1):
            # Triangular 2-by-2 TU blocks; one added entry per altered block.
            matrix = [[0]*size for _ in range(size)]
            for b in range(blocks):
                i = 2*b
                matrix[i][i:i+2] = [1, 1]
                matrix[i+1][i:i+2] = [int(b < changed), -1]
            value = abs(determinant(matrix))
            assert value == 2**changed <= 2**changed*comb(size, changed)
            cases += 1
    alpha = .992
    assert -alpha*log(alpha)-(1-alpha)*log(1-alpha) < .047
    assert alpha*log(3*alpha/e)-.047-.004-2*(.004+2/8192) > .028
    return cases


if __name__ == '__main__':
    values = batch_checks()
    print(f'{slice_checks()} integral slice word vertices, two exact minimum losses; '
          f'{check_partial_decoder()} sharp partial-decoding comparisons; '
          f'six trimmed/signed batch Gram and greedy minor checks, determinants {values}; '
          f'{check_rank_bound()} rank perturbations.')
