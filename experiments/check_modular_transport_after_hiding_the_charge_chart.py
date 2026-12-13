"""Join coarsened three-bit tables after forgetting site roles and numbering.

Each interval of seven actual clause records certifies one forbidden
variable triple and three AND tables. All unused consequences are omitted.
The learner gets just tables on renamed bits. No symbol list is passed.
"""
from itertools import combinations, product
from random import Random

from modular_transport_from_three_diagonal_bits import collect, eliminate, record
from normalized_cubic_slices_on_a_signed_three_sat_input import Program, holds
from moving_a_ternary_charge_past_a_prescribed_cubic_probe import ChargeTorus


def thin(p, sign, seed, activation=()):
    names = p.labels()
    r = list(range(len(names)))
    Random(seed).shuffle(r)
    ix = lambda x: r[2*x-1]
    out = {}
    record(out, (ix(2),), [(sign,)])
    for i in activation:
        record(out, (ix(abs(i)),), [(int(i > 0),)])
    for k, row in enumerate(p.rows):
        bits = tuple(abs(x) for x in row)
        start = 2*p.n+7*k
        actual = names[start:start+7]
        assert all(set(z) == set(bits) and holds(row, z) for z in actual)
        assert len({tuple(z[x] for x in bits) for z in actual}) == 7
        record(out, tuple(map(ix, bits)), [tuple(z[x] for x in bits) for z in actual])
        for j, k in combinations(range(3), 2):
            if row[j] > 0 or row[k] > 0:
                continue
            a, b = bits[j], bits[k]
            i, = [i for i, w in enumerate(actual) if w[a] and w[b]]
            record(out, (ix(a), ix(b), r[start+i]),
                   [(x, y, x*y) for x, y in product((0, 1), repeat=2)])
    return out, r, ix


def bits(p, r, assignment):
    assert all(holds(row, assignment) for row in p.rows)
    return {-1: 1, **{i: int(w.items() <= assignment.items())
                      for i, w in zip(r, p.labels(), strict=True)}}


def word(tables, rows, value):
    assert all(tuple(value[i] for i in s) in good for s, good in tables.items())
    assert all(sum(value[i] for i in a) == sum(value[i] for i in b) for a, b in rows)


def check(p, sign, large=False):
    for trial in (0, 1):
        tables, r, _ = thin(p, trial, 899+sign)
        e, a, t = collect(tables, shorten=large)
        rank = eliminate(e+a, 3)
        result = eliminate(e+a+t, 3)
        alt = eliminate(e+a+t, 5)
        print('true, trial, labels, tables, eq, sums, lifts, base, F3, F5',
              sign, trial, len(r), len(tables), len(e), len(a), len(t), rank,
              result, alt)
        assert result[0] == (sign == trial)
        assert rank[0] and alt[0]
        if trial == sign:
            z = (p.assignment(dict.fromkeys(p.edges, 0), 0) if large else p.genuine([]))
            word(tables, e+a+t, bits(p, r, z))


def physical():
    from check_prescribed_cubic_moments_from_written_matrix_rows import (
        np, extract, rows_of, small_layout, syndrome, cube,
    )
    from modular_transport_from_three_diagonal_bits import test_marker
    m, ker = small_layout()
    rows = rows_of(m)
    for f in range(2):
        good, bad = [np.frombuffer(m.lift(cube(2, 1) ^ q), dtype=np.uint8)
                     for q in (0, ker)]
        good[m.marker] ^= f
        bad[m.marker] ^= f
        rhs = syndrome(rows, good)
        assert int(good.sum()) <= m.t < int(bad.sum())
        assert rhs == syndrome(rows, bad) and good[m.marker] != bad[m.marker]
        tensor, marked = extract(rows, rhs, m.marker, {})
        retained = [b for b in (0, 1) if test_marker(tensor, marked, b)]
        assert retained == [int(good[m.marker])]
        print('complete small chart, rows, short, long, retained',
              len(rows), int(good.sum()), int(bad.sum()), retained)


def main():
    physical()
    for sign in (0, 1):
        check(Program(sign), sign)
    for sign in (0, 1):
        check(ChargeTorus(10, sign, 32), sign, True)


if __name__ == '__main__':
    main()
