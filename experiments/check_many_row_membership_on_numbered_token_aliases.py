"""Probe a proposed sign vector before deciding whether to compute it."""
from itertools import product

import numpy as np

from check_prescribed_cubic_moments_from_written_matrix_rows import (
    small_layout, rows_of, syndrome, cube,
)
from check_shuffled_diagonal_supports_of_shared_demands import run
from check_the_same_integer_on_two_numbered_charge_graphs import necessary
from modular_transport_from_three_diagonal_bits import record
from numbered_color_consequences_of_cubic_tables import consequences
from numbered_token_components_across_distinct_demand_sites import recover, orientations
from shared_integer_from_numbered_cubic_tables import Space, totals
from signed_directions_in_several_numbered_field_rows import read, verify, propagate
from two_injections_for_growing_cubic_charge_demands import Injections


def through_tokens(p, mark):
    ids, groups, perm, _ = run(p, mark, 276373)
    t = {}
    written = necessary(p.rows, mark)
    for scope, values in written.items():
        record(t, tuple(perm[j] for j in scope), values)
    for a, b in groups:
        record(t, (a[0], b[0]), ((0, 1), (1, 0)))
        for side in (a, b):
            for j in side[1:]:
                record(t, (side[0], j), ((0, 0), (1, 1)))
    info = {}
    support, = orientations(t, ids, info)
    assert [a for a, _ in support] == list(ids) and support[0][1]
    signs = tuple(2*v-1 for _, v in support)
    proof = recover(t, support, p.L)
    assert proof.bounds == (15, 28)
    # Sparse shortcut: derive equations on the original Latin alphabets,
    # then carry every exposed singleton through its actual label bijection.
    fields = consequences(written, {})
    projected = {}
    for q, space in fields.items():
        renamed = Space(q)
        for pivot, row in space.rows.items():
            if len(pivot) == 1:
                renamed.add({tuple(perm[x] for x in mon): a for mon, a in row.items()})
        for a, b in groups:
            renamed.add({(a[0],): 1, (b[0],): 1, (): -1})
            for side in (a, b):
                for j in side[1:]:
                    renamed.add({(side[0],): 1, (j,): -1})
        projected[q] = renamed.on(ids)
    proposed = verify(projected, ids, signs)
    assert proposed == propagate(projected, ids, {}) and proposed is not None
    flips = sum(j not in set(perm[:2*p.n]) for j in ids)
    assert flips == 41 and signs.count(-1) == 19
    for j in range(len(ids)):
        assert verify(projected, ids, signs[:j]+(-signs[j],)+signs[j+1:]) is None
    raw = totals(len(ids), proposed)
    lo, hi = proof.bounds
    surviving = [w for w in raw if lo <= w <= hi]
    assert surviving == ([28] if mark == 0 else [])
    print('token proposals', info, ids[:3], signs.count(-1), flips, mark,
          [proposed[q][1] for q in (3, 5)], raw, proof.bounds, surviving)


def miniature():
    m, _ = small_layout()
    rows = rows_of(m)
    answers = []
    for u, toggle in product(range(4), range(2)):
        word = np.frombuffer(m.lift(cube(2, u)), dtype=np.uint8).copy()
        word[m.marker] ^= toggle
        rhs = syndrome(rows, word)
        log = {}
        got = read(rows, rhs, m.marker, m.t, log)
        assert set(log) == {('miniature',)}
        assert got == word[m.marker]
        answers.append(got)
    assert read(rows, rhs, m.marker, m.t+1, {}) is None
    bad = rows.copy()
    bad[0, 0] = bad[0, 1]
    assert read(bad, rhs, m.marker, m.t, {}) is None
    print('physical miniature', len(rows), m.t, answers)


if __name__ == '__main__':
    miniature()
    for b in range(2):
        through_tokens(Injections(0), b)
