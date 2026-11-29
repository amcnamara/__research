"""Test the quantum signature constants with actual incidences and exact Born probabilities."""

import argparse
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from random import Random

from checked_lean_closure import checked_lean


def dot(v, w):
    return sum(x*y for x, y in zip(v, w))


def normdiff(v, w):
    return sum((x-y)**2 for x, y in zip(v, w))


def vector_sum(items):
    return tuple(map(sum, zip(*items)))


def variance_identity():
    rng = Random(917232)
    controls = 0
    for parties, draws, dimension in product(range(2, 7), (1, 2, 3, 5, 8), (1, 4)):
        for _ in range(3):
            values = [[tuple(rng.randrange(-5, 6) for _ in range(dimension)) for _ in range(draws)]
                      for _ in range(parties)]
            pairs = list(combinations(range(parties), 2))
            independent = sum(normdiff(values[i][r], values[j][s])
                              for i, j in pairs for r, s in product(range(draws), repeat=2))
            equal = sum(normdiff(values[i][r], values[j][r]) for i, j in pairs for r in range(draws))
            party_sums = list(map(vector_sum, values))
            draw_sums = [vector_sum(tuple(row[r] for row in values)) for r in range(draws)]
            slack = sum(normdiff(party_sums[i], party_sums[j]) for i, j in pairs)
            slack += (parties-1)*sum(normdiff(x, y) for x, y in combinations(draw_sums, 2))
            assert parties*independent - (parties-1)*draws*equal == slack >= 0
            controls += 1
    return controls


def outer(v):
    norm = sum(x*x for x in v)
    return tuple(tuple(F(x*y, norm) for y in v) for x in v)


def complement(p):
    return tuple(tuple(F(i == j) - cell for j, cell in enumerate(row)) for i, row in enumerate(p))


def determinant_masses():
    axes = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
    tetra = [(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]
    frame = [outer(v) for v in axes*39 + tetra*2]
    assert len(frame) == 125
    for i, j in product(range(3), repeat=2):
        assert sum(p[i][j] for p in frame) == F(125, 3)*(i == j)
    basis = list(permutations(range(3)))
    signs = {perm: (-1)**sum(perm[i] > perm[j] for i, j in combinations(range(3), 2)) for perm in basis}
    def born(measurements):
        total = 0
        for x, y in product(basis, repeat=2):
            a, b, c = (p[u][v] for p, u, v in zip(measurements, x, y))
            total += signs[x]*signs[y]*a*b*c
        return total/6
    unique = list(dict.fromkeys(frame))
    outcomes = 0
    for group in product(unique, repeat=3):
        total = 0
        for bits in product((0, 1), repeat=3):
            prob = born([p if bit else complement(p) for p, bit in zip(group, bits)])
            assert 0 <= prob <= 1
            if group[0] == group[1] == group[2]:
                assert prob == (F(1, 3) if sum(bits) == 1 else 0)
            total += prob
            outcomes += 1
        assert total == 1
    eye = tuple(tuple(F(i == j) for j in range(3)) for i in range(3))
    pair_diff = {(p, q): born((p, complement(q), eye)) + born((complement(p), q, eye))
                 for p, q in product(unique, repeat=2)}
    return frame, pair_diff, outcomes


def qubit_masses():
    # The Bloch vector for (x,z) is (sqrt(3)*x,0,z), so every pair inner product is rational.
    north, south = (F(0), F(1)), (F(0), F(-1))
    trine = [north, (F(1, 2), F(-1, 2)), (F(-1, 2), F(-1, 2))]
    frame = [north, south]*61 + trine
    assert len(frame) == 125 and vector_sum(frame) == (0, 0)
    diff = {}
    for (x, z), (y, w) in product(set(frame), repeat=2):
        assert 3*x*x+z*z == 3*y*y+w*w == 1
        # Direct singlet contraction in the computational basis.
        p00, p11, u00, u11 = (1+z)/2, (1-z)/2, (1+w)/2, (1-w)/2
        both = (p00*u11+p11*u00-2*3*x*y/4)/2
        gap = 1-2*both
        assert gap == (1+3*x*y+z*w)/2
        diff[(x, z), (y, w)] = gap
    return frame, diff


def printed_layers(size):
    rows = [((i, size+(i+ell) % size, 2*size+(i+2*ell) % size), ell)
            for ell in range(5) for i in range(size)]
    ports = [[] for _ in range(3*size)]
    for r, (sites, _) in enumerate(rows):
        for pos, site in enumerate(sites):
            ports[site].append((r, pos))
    assert len({sites for sites, _ in rows}) == len(rows)
    assert all(sorted(rows[r][1] for r, _ in v) == list(range(5)) for v in ports)
    connected = {0}
    while True:
        enlarged = connected | {x for sites, _ in rows if connected.intersection(sites) for x in sites}
        if enlarged == connected:
            break
        connected = enlarged
    assert len(connected) == 3*size
    # Count actual layer triples and marked hidden names on every single-variable port.
    by_role = Counter()
    for v, port in enumerate(ports):
        for r, j in port:
            sites, ell = rows[r]
            assert sites[j] == v
            by_role[v//size, ell] += 1
    assert set(by_role.values()) == {size}
    marked = sum(by_role[0, l]*by_role[0, m]*sum(by_role[k, n] for k in range(3))
                 for l, m, n in product(range(5), repeat=3))
    total = sum(by_role.values())**3
    assert F(marked, total) == F(1, 9)
    return len(rows), total, F(marked, total)


def graded_games():
    frames = [qubit_masses()]
    tri, tri_probs, outcomes = determinant_masses()
    frames.append((tri, tri_probs))
    records = []
    for parties, (frame, table) in enumerate(frames, 2):
        selection = Counter(frame)
        equal = sum(n*table[p, p] for p, n in selection.items())/125
        independent = sum(n*m*table[p, q] for p, n in selection.items() for q, m in selection.items())/125**2
        assert equal == F(2, parties)
        assert independent == F(2*(parties-1), parties**2)
        for size in (5, 13, 31):
            rows, total, exposure = printed_layers(size)
            delta = independent*exposure
            assert (equal/delta) == F(9*parties, parties-1)
            records.append((parties, rows, total, str(equal), str(delta)))
    return outcomes, records


def line_couplings():
    rng = Random(838127)
    controls = 0
    for shared, first, parties in product((1, 3, 25), (2, 5), (2, 3)):
        vals = [[[rng.randrange(8) for _ in range(first)] for _ in range(shared)] for _ in range(parties)]
        equal = independent = 0
        for i, j in combinations(range(parties), 2):
            for z in range(shared):
                a = vals[i][z]
                equal += sum(x != y for x, y in product(a, vals[j][z]))
                for w in range(shared):
                    independent += sum(x != y for x, y in product(a, vals[j][w]))
        assert (parties-1)*equal*shared <= parties*independent
        controls += 1
    return controls


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--lean', help='path to the pinned Lean compiler')
    args = parser.parse_args()
    print('Finite vector sum-of-squares identities and partial line couplings', variance_identity(),
          line_couplings(), flush=True)
    print('Literal three-qutrit Born probabilities and printed games', graded_games(), flush=True)
    if args.lean:
        with checked_lean(args.lean, 'ThreeDeviceVarianceCoefficients') as (version, count, query):
            output = query('import ThreeDeviceVarianceCoefficients\n#print axioms ThreeDevice.Variance.variance_gram_coefficient')
            assert '[propext, Quot.sound]' in output
            print('Uniform coefficient identity', version, count, output.strip(), flush=True)

