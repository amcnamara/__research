"""Use signed bases with arbitrary aliases, mixed columns, and exact real tests."""
from fractions import Fraction
from itertools import product
from random import Random

import numpy as np

from centered_integer_from_arbitrary_projected_charge_rows import (
    acquire, crt, difference_screen, raw_values, read,
)
from check_prescribed_cubic_moments_from_written_matrix_rows import (
    cube, rows_of, small_layout, syndrome,
)
from check_repeated_terms_against_fourteen_total_vectors import change_basis
from one_weighted_integer_on_numbered_demand_clusters import screen


def points(q):
    return [(1, i) for i in range(q)]+[(0, 1)]


def blockers():
    return list(product(points(3), points(5)))


def obstruction():
    def dot(a, b):
        return sum(x*y for x, y in zip(a, b, strict=True))
    zeros = []
    for a, b in product(product(range(3), repeat=2), product(range(5), repeat=2)):
        zeros.append(sum(crt(dot(a, x), dot(b, y)) == 0 for x, y in blockers()))
    assert set(zeros) == {1, 4, 6, 24}
    print('blocked full rows', len(zeros), {v: zeros.count(v) for v in set(zeros)})
    # For the wrong pin and t on the distinguished cluster the target is -t.
    hits = []
    for t in range(-7, 8):
        v = crt(t, 2*t)
        assert v % 3 == t % 3 and v % 5 == (2*t) % 5
        choices = [x for x in range(min(13*t, 0), max(13*t, 0)+1) if (x+t)%15 == 0]
        assert bool(choices) == (abs(t) != 1)
        if choices:
            alpha = Fraction(choices[0], 13*t) if t else 0
            assert 0 <= alpha <= 1 and alpha*13*t == choices[0]
        else:
            assert abs(v) == 7
        hits.append((t, v, len(choices)))
    print('t, U coefficient, attainable wrong totals', hits)
    assert crt(2, 4) == -1 and Fraction(13, 26) == Fraction(1, 2)


def tiny():
    rng = Random(1289)
    checks = 0
    # One arbitrary three-bit vector, with genuine singleton Gram checks.
    for x in product(range(2), repeat=3):
        tables = {(i,): [(b,)] for i, b in enumerate(x)}
        ids = tuple(range(3))
        for _ in range(6):
            coeff = tuple(rng.randint(-3, 3) for _ in ids)
            assert list(raw_values(tables, 3, ids, coeff)) == [
                sum(a*b for a, b in zip(coeff, x))]
            checks += 1
    print('literal raw totals', checks)
    m, _ = small_layout()
    rows = rows_of(m)
    result = []
    for d, u, change in product(range(3), range(4), range(2)):
        word = np.frombuffer(m.lift(cube(2, u)), dtype=np.uint8).copy()
        word[m.marker] ^= change
        rhs = syndrome(rows, word)
        bit = read(rows, rhs, m.marker, m.t, {}, full=(d == 1), difference=(d == 2))
        assert bit == word[m.marker]
        result.append(bit)
    print('written entry', len(rows), result)


def arbitrary(seed, n, sign, trial):
    """Try arbitrary generators, including zero columns in one prime."""
    rng = Random(seed)
    pools, x = [], {}
    for j in range(n):
        pool = tuple(range(len(x), len(x)+120+13*int(j == 0)))
        pools.append(pool)
        for i in pool:
            x[i] = rng.choice((-1, 1))
    ids = rng.sample(list(x), len(x))
    rows = {q: [] for q in (3, 5)}
    for q, k in [(3, 4), (5, 5)]:
        for h in range(k):
            c = [rng.randrange(q) for _ in pools]
            if h == 0:
                c[0] = 1
                for j in range(1, n):
                    if j % 3 != int(q == 3):
                        c[j] = 1
            for j in range(1, n):
                if j % 3 == int(q == 3):
                    c[j] = 0
            row = {(i,): c[j]*x[i] for j, pool in enumerate(pools) for i in pool}
            row[()] = c[0]*(sign+trial) + sum(c[j]*(x[i] < 0)
                                                for j, pool in enumerate(pools) for i in pool)
            rows[q].append(row)
    fields = change_basis(rows, seed+1)
    return check(rows=fields, pools=pools, orientation=x, ids=ids, trial=trial, sign=sign)


def check(rows, pools, orientation, ids, trial, sign):
    def coefficients(order, c):
        coefficients = {i: a*orientation[i] for i, a in zip(order, c, strict=True)}
        out = []
        for pool in pools:
            a, = {coefficients[i] for i in pool}
            out.append(a)
        return out

    def options(tables, length, order, raw):
        atom = coefficients(order, raw)
        assert max(map(abs, raw)) <= 3
        shift = sum(a for i, a in zip(order, raw, strict=True) if orientation[i] < 0)
        b = shift+60*sum(atom)
        d = 13*atom[0]
        return range(b+min(0, d), b+max(0, d)+1)

    assert difference_screen(None, len(ids), rows, ids, options) == (trial == sign)
    answers = []
    for full in (False, True):
        w, rhs = acquire(rows, ids, full=full)
        assert not full or all(w)
        assert max(map(abs, w)) <= (15 if full else 7)
        atom = coefficients(ids, w)
        a = atom[0]
        assert abs(a) == 1
        base = 60*sum(map(abs, atom))
        assert sum(map(abs, w)) == 2*base+13
        assert all((r+a*(sign+trial)-13*int(a < 0)) % q == 0 for q, r in rhs.items())
        values = [j for j in range(base, base+14) if all(j % q == r for q, r in rhs.items())]
        target = base+13*(sign if a > 0 else 1-sign)
        assert values == ([target] if trial == sign else [])
        assert Fraction(62*sum(map(abs, w)), 2*(2*len(w)+1)**2) < 1
        answers.append((a, max(map(abs, w)), sum(max(0, -u) for u in w),
                        sum(map(abs, w)), rhs, values))
    return answers


def check_direct():
    ids = tuple(range(133))
    # Triple aliases are not needed for testing the affine offsets.
    for b in range(2):
        p = {q: [{(i,): 1 for i in ids} | {(): b}] for q in (3, 5)}
        answer = acquire(p, ids, full=True)
        assert answer == ((1,)*len(ids), {q: (-b)%q for q in (3, 5)})
    t = {(0,): [(1,)], (1,): [(0,)], (2,): [(0,)]}
    for off, want in [(0, True), (1, False)]:
        # All columns equal up to sign, one negative.
        p = {q: [{(0,): 1, (1,): 1, (2,): -1, (): -1+off}] for q in (3, 5)}
        assert difference_screen(t, 3, p, (0, 1, 2)) == want
        assert screen(t, 3, (0, 1, 2), acquire(p, (0, 1, 2), full=True)) == want


if __name__ == '__main__':
    obstruction()
    check_direct()
    sizes = (1, 4, 7, 12)
    runs = [arbitrary(seed, n, s, b)
            for seed, n, s, b in product(range(5), sizes, range(2), range(2))]
    assert {a[0] for pair in runs for a in pair} == {1, -1}
    print('mixed changes of basis and site sign', len(runs))
    tiny()
