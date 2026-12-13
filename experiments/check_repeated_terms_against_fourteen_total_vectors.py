"""Both one-integer calls use the very same numbered systems as the cluster test."""
from fractions import Fraction
from itertools import combinations, product
from random import Random

import numpy as np

from check_prescribed_cubic_moments_from_written_matrix_rows import (
    small_layout, rows_of, syndrome, cube,
)
from check_tensions_and_integer_lists_on_the_numbered_clusters import reader
from numbered_charge_projections_from_graph_tensions import Tension
from one_weighted_integer_on_numbered_demand_clusters import acquire, certify, read, screen


def counts(n, paired, full):
    """All cluster weights with |coefficient at T|=1. Pin potential zero at vertex 0."""
    edges = tuple(combinations(range(n), 2))
    result = []
    for cap in (1, 2, 3):
        values = [u for u in range(-cap, cap+1) if u or not full]
        hits = 0
        for t in (1, -1):
            for a in product(range(3), repeat=n-1):
                p = (0,)+a
                ways = 1
                for j, (i, k) in enumerate(edges):
                    ways *= sum(((u-p[i]+p[k]) % 3 == 0) *
                                (sum((2*r-u-t) % 5 == 0 for r in values)
                                 if paired else (j != 0 or u == t))
                                for u in values)
                hits += ways
        result.append(hits)
    return tuple(result)


def change_basis(projected, seed):
    rng = Random(seed)
    mixed = {}
    for q, rows in projected.items():
        rows = [dict(r) for r in rows]
        for _ in range(3*len(rows)):
            i, j = rng.sample(range(len(rows)), 2)
            s = rng.randrange(1, q)
            for x, v in rows[i].items():
                rows[j][x] = (rows[j].get(x, 0)+s*v) % q
        rng.shuffle(rows)
        mixed[q] = rows
    return mixed


def check_integer(p, raw, ids, trial, full):
    log = {}
    weights, rhs = acquire(raw, ids, full=full, log=log)
    c = dict(zip(ids, weights, strict=True))
    assert all(weights) or not full
    flipped = sum(max(-a, 0) for a in weights)
    magnitude = []
    for pool in p.pools:
        a, = {c[2*abs(p.mask[j])-1]*(1 if p.mask[j] > 0 else -1) for j in pool}
        magnitude.append(a)
    unit = magnitude[0]
    assert abs(unit) == 1 and max(map(abs, magnitude)) <= 2+full
    for q, r in rhs.items():
        assert r == ((13 if unit < 0 else 0)-unit*(trial+p.sign)) % q
    base = 60*sum(map(abs, magnitude))
    possible = [v for v in range(base, base+14) if all(v % q == r for q, r in rhs.items())]
    target = base+13*(p.sign if unit > 0 else 1-p.sign)
    assert possible == ([target] if trial == p.sign else [])
    assert sum(map(abs, weights)) == 2*base+13
    # Exact slack charged even with all repeated directions.
    assert Fraction(62*(2*base+13), 2*(2*p.n+1)**2) < 1
    corrupt = list(weights)
    corrupt[0] += 1
    assert certify(raw, ids, corrupt) is None
    return unit, flipped, 2*base+13, rhs, possible


def literal(n, paired, sign):
    p = Tension(tuple(combinations(range(n), 2)), paired, sign, 202618+n+sign)
    for trial in (sign, 1-sign):
        fields = p.numbered(trial, {})
        ref = {}
        reader(p, trial, fields, ref)
        assert ref['cost'] == 14
        for full in (False, True):
            data = check_integer(p, fields, p.ids, trial, full)
            print('size, coupled, sign, trial, full, orientation, complemented copies, length,',
                  'residues, survivors', n, paired, sign, trial, full, *data, flush=True)
            roots = set()
            for seed in range(4):
                ids = list(p.ids)
                Random(seed).shuffle(ids)
                raw = change_basis(fields, seed)
                roots.add(check_integer(p, raw, ids, trial, full)[0])
            assert roots


def direct():
    # Check the unmodified Gram equation at every assignment on three bits.
    checked = 0
    for x in product(range(2), repeat=3):
        tables = {(i,): [(a,)] for i, a in enumerate(x)}
        coeff = (-3, 2, -1)
        w = sum(abs(a) for a, b in zip(coeff, x) if b == int(a > 0))
        for j in range(7):
            got = screen(tables, 3, range(3), (coeff, {3: j % 3, 5: j % 5}))
            assert got == (j == w)
            checked += 1
    print('literal weighted Gram checks', checked)
    m, _ = small_layout()
    rows = rows_of(m)
    answers = []
    for u, toggle in product(range(4), range(2)):
        word = np.frombuffer(m.lift(cube(2, u)), dtype=np.uint8).copy()
        word[m.marker] ^= toggle
        rhs = syndrome(rows, word)
        got = read(rows, rhs, m.marker, m.t, {}, full=bool(u % 2))
        assert got == word[m.marker]
        answers.append(got)
    print('written matrix', len(rows), answers)


if __name__ == '__main__':
    for size, coupled in product((3, 4), (False, True)):
        value = tuple(counts(size, coupled, full) for full in (False, True))
        print('vectors', size, coupled, value)
        assert value == {
            (3, False): ((6, 16, 32), (2, 8, 24)),
            (3, True): ((4, 82, 690), (0, 12, 234)),
            (4, False): ((18, 208, 1200), (0, 0, 576)),
            (4, True): ((0, 1090, 87200), (0, 0, 9702)),
        }[size, coupled]
        for sign in (0, 1):
            literal(size, coupled, sign)
    direct()
