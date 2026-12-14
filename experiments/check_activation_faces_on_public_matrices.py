"""Exact decision faces, without taking the assignment as part of a query."""

from itertools import combinations, permutations, product

from rational_factors_after_a_positive_shift import rationalize
from sympy import Matrix, Rational, ones, sqrt
from visible_clauses_on_two_fixed_demand_matrices import Public


def trials():
    p = Public(4)
    v = [sum(1 << j for j in range(4) if x[j // 2] == j % 2) for x in product((0, 1), repeat=2)]
    for bit in (0, 1):
        slots = [(1, 2 * (-1) ** bit, z) for z in (3, -3, 4, -4)]
        yes, no = [], []
        for mask in range(16):
            rows = [s for j, s in enumerate(slots) if mask >> j & 1]
            rhs = p.trial(p.mask(rows), 1, bit, (0,))
            active, pins = p.decode(rhs)
            assert set(active) == set(rows) and pins == {1: 0, 2: bit}
            ok = [x for x in product((0, 1), repeat=4) if all(p.project(rhs, x))]
            assert ok == [
                (0, bit, *x)
                for x, b in zip(product((0, 1), repeat=2), v, strict=True)
                if not mask & b
            ]
            (yes if ok else no).append(mask)
        assert sorted(15 ^ b for b in v) == [
            m for m in yes if all(m == f or m & f != m for f in yes)
        ]
        assert no == [3, 7, 11, 12, 13, 14, 15]
        # The extra vertex cannot belong to any nonempty intersection of zero faces.
        assert all(m and all(m & b for b in v) for m in no)
        assert min(Rational(f.bit_count(), 2**90) for f in no) == Rational(1, 2**89)
        print("trial", bit, "yes", yes, "no", no)
    return Matrix([[(f & b).bit_count() for b in v] for f in no]), no


def nested_square(h):
    # In row coordinates (a,b,c,d), a+d=b+c. A triangle encloses the inner square.
    eps = Rational(1, 4)
    t = Rational(1, 5)
    v = Matrix([[1 + x, 1 + y, 1 - y, 1 - x] for x, y in ((-1, -1), (-t, 1), (1, -t))])
    a = h - eps * ones(*h.shape)
    u = a[:, :3] * v[:, :3].inv()
    assert a.rank() == 3 and u * v == a and min(u) >= 0 and min(v) >= 0
    unit = h - ones(*h.shape)
    # Four entries with no two contained in a single positive rectangle.
    support = unit[[1, 2, 4, 5], :]
    assert support.rank() == 3
    witness = next(
        c
        for c in permutations(range(4))
        if all(support[i, c[i]] == 1 for i in range(4))
        and all(not support[i, c[j]] * support[j, c[i]] for i, j in combinations(range(4), 2))
    )
    print("rank three at 1/4 and four at 1, rectangle witness", witness)
    return u, v


def basis_transfer(h, masks):
    u, v = nested_square(h)
    # Nonconstant irrational division of a factor. The proof also allows arbitrary reals.
    col = u[:, 0]
    part = Matrix([t * sqrt(2) / (3 + i) for i, t in enumerate(col)])
    more = part.row_join(col - part).row_join(u[:, 1:])
    extra = v[0, :].col_join(v)
    assert more.rank() == 4 and extra.rank() == 3
    first = Matrix([[t * sqrt(2) / (3 + i) for i, t in enumerate(v[0, :])]])
    split = first.col_join(v[0, :] - first).col_join(v[1:, :])
    assert split.rank() == 4
    cases = [
        (u, v, 3),
        (more, extra, 91),
        (u[:, 0].row_join(u), split, 5),
    ]
    # In the last case the first two copies must have the same row coefficient.
    for x, y, bits in cases:
        left, right, cost = rationalize(h, Rational(1, 4), x, y, bits)
        assert cost["needs_core"]
        if bits == 5:
            assert cost["needs_kernel"]
        # The equations include their constant column. Pick a basis, enforce all seven.
        incidence = Matrix([[int(f >> i & 1) for i in range(4)] for f in masks])
        equations = incidence.row_join(-left).row_join(-ones(len(masks), 1) / 2**bits)
        keep = equations.T.rref()[1]
        assert equations[list(keep), :].rank() == equations.rank()
        for j, b in enumerate((5, 9, 6, 10)):
            point = Matrix([(b >> i) & 1 for i in range(4)] + list(right[:, j]) + [1])
            assert (equations * point).is_zero_matrix
        assert min(left) >= 0
        print("dyadic shift exponent", bits, cost, "selected equations", keep)
    # At much lower precision the pivot can collapse.
    from rational_factors_after_a_positive_shift import fixed_grid, positive

    x, y = positive(u, v, Rational(1, 8), 4)
    assert fixed_grid(x, 0) * fixed_grid(y, 0) != h - ones(*h.shape) / 8


def planted():
    """Four cubic XOR predicates. Each failed predicate loses exactly one signed slot."""
    p = Public(7)
    edges = list(combinations(range(4), 2))
    count = 0
    distinct = set()
    for perm in permutations(range(2, 8)):
        star = [[perm[j] for j, e in enumerate(edges) if i in e] for i in range(4)]
        clauses = [
            tuple(v * (-1) ** b for v, b in zip(triple, t, strict=True))
            for i, triple in enumerate(star)
            for t in product((0, 1), repeat=3)
            if sum(t) % 2 != int(i == 0)
        ]
        mask = p.mask(clauses)
        distinct.add(mask)
        live, pins = p.decode(p.trial(mask, 0, 0))
        assert pins == {1: 0} and len(live) == 16
        for tail in product((0, 1), repeat=6):
            x = (0,) + tail
            loss = sum(all(x[abs(l) - 1] == int(l < 0) for l in c) for c in live)
            assert loss == sum(
                sum(x[j - 1] for j in t) % 2 != int(i == 0) for i, t in enumerate(star)
            )
            assert loss in (1, 3)
            count += 1
    assert len(distinct) == 120 and count == 46080
    sample = p.trial(next(iter(distinct)), 0, 0)
    assert all(not all(p.project(sample, x)) for x in product((0, 1), repeat=7))
    print("planted K4", len(distinct), "distinct masks,", count, "violations checked")


if __name__ == "__main__":
    basis_transfer(*trials())
    planted()
