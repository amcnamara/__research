"""Exact finite moments and native controls for a fluctuating winding wall."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random

from check_affine_xor_path_evidence import direct_loss
from check_toroidal_cold_clause_partition import grid_shape, torus_clauses
from correlated_bond_information import log_bounds
from directed_walls_on_the_cold_torus import DirectedWallProposal, GROUND, PeriodicStrip
from optimal_source_words_from_regular_leaf_pairs import fwht
from straight_walls_on_the_cold_torus import column_defects, occupation_histogram, wall_moment
from toroidal_cold_clause_partition import COLD, TorusClauseLoss


def winding_paths(width):
    """Enumerate signed simple arcs in ordinary row coordinates; lift the resulting wall."""
    walls = {}
    odd_period = 0
    for row, steps in product(range(4), product(range(-3, 4), repeat=width)):
        if sum(steps) % 4:
            continue
        if sum(steps) % 8:
            odd_period += 1
            continue
        first, = (x for x in GROUND if column_defects(x, 1) == 1 << row and not (x & 1))
        col, height = first, row
        cols = []
        for step in steps:
            cols.append(col)
            direction = 1 if step >= 0 else -1
            for _ in range(abs(step)):
                col ^= 1 << ((height+int(direction == 1)) % 4)
                height += direction
            assert column_defects(col, 1) == 1 << (height % 4)
        assert col == first
        index = sum(x << (4*j) for j, x in enumerate(cols)) >> 1
        assert index not in walls
        walls[index] = width+sum(map(abs, steps))
    assert odd_period
    return walls, odd_period


def atoms(width):
    walls, odd = winding_paths(width)
    costs = []
    for index in range(1 << (4*width-1)):
        cols = tuple((2*index >> (4*j)) & 15 for j in range(width))
        steps = [(a ^ b).bit_count() for a, b in zip(cols, (*cols[1:], cols[0]))]
        vertical = [column_defects(x, 1).bit_count() for x in cols]
        is_wall = max(vertical) == 1 and max(steps) < 4
        assert is_wall == (index in walls)
        if is_wall:
            assert walls[index] == width+sum(steps)
        trivial = sum(column_defects(x, 0).bit_count() for x in cols)+sum(steps)
        costs.append((trivial, sum(vertical)+sum(steps)))
    return costs, walls, odd


def exact_excess(target, proposal):
    """Sum (P-Q)^2/Q as one exact rational, grouping common atoms before addition."""
    z, q = sum(target), sum(proposal)
    classes = Counter(zip(target, proposal))
    terms = [F(count*(u*q-v*z)**2, v) for (u, v), count in classes.items()]
    while len(terms) > 1:
        pairs = [terms[i]+terms[i+1] for i in range(0, len(terms)-1, 2)]
        terms = pairs + (terms[-1:] if len(terms) % 2 else [])
    return terms[0]/(q*z*z), len(classes)


def finite(width, t, data, histogram, rng):
    costs, walls, _ = data
    n = len(costs)
    proposal = DirectedWallProposal(width, t)
    target = PeriodicStrip(width, t, "target")
    p, q = t.as_integer_ratio()
    powers = [p**k*q**(8*width-k) for k in range(8*width+1)]
    y = [powers[a] for a, _ in costs]
    x = [powers[b] for _, b in costs]
    wall = [0]*n
    for index, length in walls.items():
        wall[index] = p**length*q**(4*width-length)
    assert sum(wall) == proposal.wall.total and sum(y) == proposal.trivial.total
    assert sum(x) == target.total

    transformed = fwht([a*b for a, b in zip(fwht(y), fwht(wall))])
    assert all(v > 0 and v % n == 0 for v in transformed)
    emitted = [v//n for v in transformed]
    assert sum(emitted) == sum(wall)*sum(y)
    if width == 3 and t == F(1, 2):
        direct = [0]*n
        for k in walls:
            for i, weight in enumerate(y):
                direct[i ^ k] += wall[k]*weight
        assert direct == emitted
    for index in (0, n-1, *(rng.randrange(n) for _ in range(12))):
        cols = tuple((2*index >> (4*j)) & 15 for j in range(width))
        assert proposal.score(cols) == F(emitted[index], sum(wall)*sum(y))
    excess, classes = exact_excess(x, emitted)
    assert exact_excess(x, x)[0] == 0
    z0, z1, straight = wall_moment(histogram, t)
    assert (z0, z1) == (proposal.trivial.partition, target.partition)
    if t == COLD:
        coefficient = 1 if width == 3 else 6
        assert abs(excess/t**4-coefficient) < F(1, 10**8)
        if width == 3:
            assert abs(straight-9) < F(1, 10**8)
        else:
            assert F(199999999, 10**8) <= straight/(1 << 512) < 2
    else:
        assert int(10**8*excess) == (20119531 if width == 3 else 27246251)
    assert 1+excess < straight
    return classes, (excess.numerator.bit_length(), excess.denominator.bit_length())


def concentration_controls():
    t = F(1, 100)
    assert F(2)/(1+t)**4 > F(19, 10)
    assert F(19, 10)**2/(1+F(19, 10)**2*t**4) > F(7, 2)
    assert (1+t*t)/(1-F(5, 4)*t*t*(1+t)**4) < F(101, 100)
    assert 2+F(101, 100)*F(5, 4)*t*(1+t)**4 < F(21, 10)
    assert 2*F(101, 100)**2+2*F(21, 10)**2*t*t < F(21, 10)
    lo, hi = log_bounds(F(5, 4))
    assert F(7, 10)-3*hi > F(1, 40)
    assert 3*lo-F(21, 40) > F(1, 8)
    comparisons = 0
    for t in (F(1, 100), COLD):
        a = 1+2*t+2*t*t+2*t**3+t**4
        b = 2*t*(1+t)**2
        for x in range(16):
            same = sum(t**((x ^ y).bit_count()) for y in range(16)
                       if (x in GROUND) == (y in GROUND))
            assert (same, (1+t)**4-same) == (a, b)
            comparisons += 1
        for row in range(4):
            marked = [x for x in range(16) if (column_defects(x, 0) ^ (1 << row)).bit_count() == 3]
            assert len(marked) == 8 and sum(x.bit_count() == 2 for x in marked) == 4
    return comparisons


def native(width, rng):
    grid = grid_shape(4, width)
    seam = {e for e, cross in enumerate(grid.crossings) if cross & 2}
    clauses = torus_clauses(grid, True, seam)
    model = TorusClauseLoss(clauses, grid)
    assert len(model.free) == 48*width and len(clauses) == 96*width
    for t in (F(1, 2), COLD):
        proposal = DirectedWallProposal(width, t)
        for _ in range(8):
            word = proposal.draw_word(model, rng)
            assert set(word) == set(model.names)
            defect = [word[a] ^ word[b] ^ int(e in seam) for e, (a, b) in enumerate(grid.edges)]
            assert all(sum(defect[e] for e in cell) % 2 == 0 for cell in grid.joins.rotations)
            assert all(sum(defect[3*(r*width+j)] for j in range(width)) % 2 == 0 for r in range(4))
            assert all(sum(defect[3*(r*width+j)+1] for r in range(4)) % 2 for j in range(width))
            loss = 8*width+sum(b for e, b in enumerate(defect) if e % 3 != 2)
            assert direct_loss(clauses, word) == loss
    return 16


def main():
    rng = Random(4181)
    print(f'{concentration_controls()} transfer orbit sums and both uniform tilted tail bounds.')
    for width in (3, 4):
        data = atoms(width)
        hist = occupation_histogram(width)
        for t in (F(1, 2), COLD):
            classes, bits = finite(width, t, data, hist, rng)
            print(f'w={width}, t=2^-{t.denominator.bit_length()-1}, {len(data[0])} atoms,'
                  f' {classes} classes, exact excess numerator/denominator bits {bits}.', flush=True)
        print(f'{len(data[1])} walls, {data[2]} odd-period paths rejected,'
              f' {native(width, rng)} complete native draws.')


if __name__ == '__main__':
    main()
