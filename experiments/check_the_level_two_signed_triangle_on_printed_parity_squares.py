"""Compare the literal first-level Gram with the three second-level inner products."""

from collections import defaultdict
from itertools import combinations, permutations, product
from random import Random

from check_magic_square_rows_in_the_folded_pivot_test import (
    DEN, UNIT, ZERO, atoms, scope_and_missing, small_square, square_contexts,
)
from check_the_error_cost_of_short_clause_refutations import printed_squares
from contextual_plane_relaxation import I4, mul, trace


def transpose(a):
    return tuple(a[4*j+i] for i in range(4) for j in range(4))


def dot(a, b):
    return sum(u*v for u, v in zip(a, b))


def triangle_controls():
    contexts = square_contexts()
    mats = [a for _, _, matrices, _ in contexts[:3] for a in matrices]
    inner_products = changed = 0
    for rp, cp in product(permutations(range(3)), repeat=2):
        def edge(i, j):
            return mats[3*rp[i]+cp[j]]
        signs = [1-2*int(cp[i] == 2) for i in range(3)]
        assert signs[0]*signs[1]*signs[2] == -1
        for directions in product((0, 1), repeat=3):
            vec = {}
            for (i, j), bit in zip(combinations(range(3), 2), directions):
                a, b = edge(i, j), edge(j, i)
                vec[i, j] = vec[j, i] = mul(b, a) if bit else mul(a, b)
                assert dot(vec[i, j], vec[i, j]) == 4
            signed_sum = 0
            for i in range(3):
                j, k = (h for h in range(3) if h != i)
                unpermuted = dot(vec[i, j], vec[i, k])
                row = mul(edge(i, j), edge(i, k))
                col = mul(edge(j, i), edge(k, i))
                assert dot(row, col) == 4*signs[i]
                assert dot(row, col) == trace(mul(transpose(row), col))
                signed_sum += signs[i]*unpermuted
                changed += unpermuted != dot(row, col)
                inner_products += 1
            assert signed_sum <= 6  # Three unit Hilbert-Schmidt vectors, scaled by dimension four.
    assert changed
    return inner_products, changed


def level_one_controls():
    rng = Random(679037)
    original = small_square(square_contexts())
    rows_checked = comparisons = forms = 0
    for copies, bad in ((1, 1), (3, 2), (5, 1)):
        raw, rows, groups = printed_squares(copies, bad)
        by_clone = {u: original.ops[(v-1) % 9+1] if v <= 9*bad else UNIT
                    for v, group in groups.items() for u in group}
        incident = defaultdict(list)
        nonzero = []
        for clause in rows:
            scope, missing = scope_and_missing(clause)
            block = atoms(tuple(by_clone.get(v, UNIT) for v in scope))
            assert block[missing] == ZERO
            for i, v in enumerate(scope):
                incident[v].append((block, i))
            nonzero.extend(a for a in block if a != ZERO)
            rows_checked += 1
        for group in incident.values():
            assert len(group) == 5
            for (left, x), (right, y) in combinations(group, 2):
                overlaps = [(i, j, dot(a, b)) for i, a in enumerate(left) if a != ZERO
                            for j, b in enumerate(right) if b != ZERO]
                assert sum(o for _, _, o in overlaps) == 4*DEN**2
                assert all(o >= 0 and (o == 0 or (i >> x & 1) == (j >> y & 1))
                           for i, j, o in overlaps)
                comparisons += 1
        for _ in range(60):
            # Factorized three-copy Gram vs the explicit scalar-coordinate feature norm.
            blocks = [rng.choices(nonzero, k=3) for _ in range(6)]
            coeff = [rng.randint(-4, 4) for _ in blocks]
            gram = sum(x*y*dot(a, d)*dot(b, e)*dot(c, f)
                       for x, (a, b, c) in zip(coeff, blocks)
                       for y, (d, e, f) in zip(coeff, blocks))
            actual = defaultdict(int)
            for w, abc in zip(coeff, blocks):
                enabled = [[(i, v) for i, v in enumerate(a) if v] for a in abc]
                for (i, u), (j, v), (k, z) in product(*enabled):
                    actual[i, j, k] += w*u*v*z
            assert gram == sum(a*a for a in actual.values())
            forms += 1
    return rows_checked, comparisons, forms


def numerical_budget():
    assert 4 + 7 == 11 and 41 < 7**2
    assert 4*11 == 44 and 2*44 == 88
    assert 4*3*(44+1)**2 == 24300
    assert 4*24300 < 312**2
    assert 2*88 + 4 + 312 + 88 == 580
    assert 2*580 + 128 < 1300
    assert 81*2600**2 == 547560000
    assert 240*547560000 < 2**37


if __name__ == "__main__":
    print("Pauli inner products and changes under the required four-letter permutations", triangle_controls())
    print("Literal rows, named pair tables and three-copy first-level Gram forms", level_one_controls())
    numerical_budget()
