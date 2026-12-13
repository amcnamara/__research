"""Literal affine/Gram controls, including the raw miniature numbered print."""
from itertools import product
from math import prod
from random import Random

from shared_integer_from_numbered_cubic_tables import (
    EmptyTable, Space, gram_screen, local, moments, monomials, progressions,
    project_signed, read_projection, totals, trial,
)


def check_basis():
    count = 0
    for n in (1, 2, 3):
        points = list(product((0, 1), repeat=n))
        for mask in range(1, 1 << len(points)):
            good = [v for i, v in enumerate(points) if mask >> i & 1]
            for q, d in product((3, 5), range(1, n+1)):
                cols = list(monomials(range(n), d))
                relations = list(local(good, n, d, q))
                span = Space(q)
                for v in good:
                    def evaluate(a):
                        return sum(prod(v[i] for i in term)*z for term, z in a.items())
                    assert not any(evaluate(a) % q for a in relations)
                    span.add({(i,): prod(v[j] for j in t) for i, t in enumerate(cols)})
                assert len(span.rows)+len(relations) == len(cols)
                count += 1
    print('local nullspaces', count)


def check_orientations():
    rng = Random(284)
    count = 0
    names = (12, 17, 4, 5, 2, 11)
    for signs in product((-1, 1), repeat=len(names)):
        for q in (3, 5):
            p = Space(q)
            weight = rng.randrange(7)
            partial = {(): signs.count(-1)-weight}
            for i, sign in zip(names, signs):
                j = i+100
                p.add({(i,): 1, (j,): -1})
                partial[j,] = sign
            p.add(partial)
            ori, value = p.signed(names)
            assert ori == tuple(x*signs[0] for x in signs)
            assert value == (weight if signs[0] == 1 else len(names)-weight) % q
            assert p.signed(names[:-1]) is None
            p.add({(names[0],): 1})
            assert p.signed(names) is None
            count += 1
    print('normalized orientations and rank controls', count)


def check_tables():
    # A split with a genuine auxiliary. Project only on its three leaves.
    three = {(0, 1, 2): [(0, 0, 0), (0, 1, 1), (1, 0, 1)],
             (2, 3): [(0, 1), (1, 0)]}
    for q in (3, 5):
        assert project_signed(three, (0, 1, 3), q) == ((1, 1, 1), 1)
        assert project_signed(three, (0, 1), q) is None
        # Opposite representative at the second leaf.
        mixed = three | {(1, 4): [(0, 1), (1, 0)]}
        assert project_signed(mixed, (0, 4, 3), q) == ((1, -1, 1), 1)
        try:
            moments(three | {(0,): [(1,)], (1,): [(1,)]}, q)
            raise AssertionError
        except EmptyTable:
            pass
    assert gram_screen(three, 5, {}, total=((0, 1, 3), 1))
    assert not gram_screen(three, 5, {}, total=((0, 1, 3), 2))
    assert trial(three, 4, {}, candidates=[(0, 1, 3)])
    assert list(progressions(4)) == [(0,), (0, 2), (1,), (1, 3), (2,), (3,)]
    # The joint step survives at fourteen. On the false branch the
    # common residue is 14 mod 15, which has no representative at 13.
    for n in (13, 14):
        projections = {q: ((1,)*n, q-1) for q in (3, 5)}
        assert totals(n, projections) == ([] if n == 13 else [14])
    print('split, opposite bit, total equation, 13 and 14 bounds')


def physical():
    import numpy as np
    from check_prescribed_cubic_moments_from_written_matrix_rows import (
        extract, small_layout, rows_of, syndrome, cube,
    )
    m, _ = small_layout()
    rows = rows_of(m)
    signs = []
    for u, toggle in product(range(4), range(2)):
        word = np.frombuffer(m.lift(cube(2, u)), dtype=np.uint8).copy()
        word[m.marker] ^= toggle
        assert sum(map(int, word)) <= m.t
        rhs = syndrome(rows, word)
        tensor, marker = extract(rows, rhs, m.marker, {})
        got = read_projection(tensor, marker, {})
        assert got == word[m.marker]
        signs.append(got)
    print('small printed control only', len(rows), 'replies', signs)


if __name__ == '__main__':
    check_basis()
    check_orientations()
    check_tables()
    physical()
