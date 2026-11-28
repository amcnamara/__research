"""Exact min-plus profiles and finite-temperature bounds for slow winding walls."""

from fractions import Fraction as F
from itertools import product
from random import Random

from check_affine_xor_path_evidence import direct_loss
from check_toroidal_cold_clause_partition import grid_shape, torus_clauses
from clipped_winding_repairs_on_the_cold_torus import axis_distance
from correlated_bond_information import log_bounds
from directed_walls_on_the_cold_torus import lift_columns
from straight_walls_on_the_cold_torus import column_defects
from toroidal_cold_clause_partition import COLD, TorusClauseLoss


CYCLE = (0, 1, 3, 7, 15, 14, 12, 8)


def slow_wall(width, length):
    regular = width//(8*length)*(8*length)
    return tuple(CYCLE[(j//length) % 8] if j < regular else CYCLE[0] for j in range(width))


def trivial_loss(word):
    return sum(column_defects(x, 0).bit_count()+(x ^ y).bit_count()
               for x, y in zip(word, (*word[1:], word[0])))


def minimum_profile(target, limit):
    """Minimum input energy for each exact number of edits, with the two periods closed."""
    n = len(target)
    large = 8*n+1
    opt = [large]*(limit+1)
    for root in range(0, 16, 2):
        scores = {(root, 0): 0}
        for j, (a, b) in enumerate(zip(target, (*target[1:], target[0]))):
            step = {}
            for (x, used), paid in scores.items():
                delta = x ^ a
                edit = used+column_defects(delta, 1).bit_count()
                energy = paid+column_defects(x, 0).bit_count()
                for y in ((root,) if j+1 == n else range(16)):
                    total = edit+(delta ^ y ^ b).bit_count()
                    if total <= limit:
                        key = (y, total)
                        step[key] = min(step.get(key, large), energy+(x ^ y).bit_count())
            scores = step
        for (_, d), cost in scores.items():
            opt[d] = min(opt[d], cost)
    return opt


def attaining_word(width, length, changes):
    target = slow_wall(width, length)
    if changes == 0:
        return target
    # Each block uses L*(4q+1) columns. Concentrate the free full periods in
    # the first block to test the extreme uneven segmentation as well.
    periods = (width//length-changes)//4
    correction = []
    for index in range(changes):
        q = periods if index == 0 else 0
        correction.extend([CYCLE[index % 8]]*(length*(4*q+1)))
    assert len(correction) == width and correction[0] == 0
    return tuple(a ^ b for a, b in zip(target, correction))


def costs():
    checks = 0
    for n, length in ((8, 1), (16, 1), (16, 2), (24, 3), (32, 2), (48, 3),
                      (18, 2), (30, 3)):
        target = slow_wall(n, length)
        limit = n+n//length
        opt = minimum_profile(target, limit)
        best = 8*n+1
        for d, value in enumerate(opt):
            best = min(best, value)
            if d < n:
                assert best > 8*n
                continue
            r = d-n
            lower = F(3*n, 2)+F(n, length)-(1+F(3*length, 2))*r
            if n % (8*length):
                lower -= 22*length
            assert best >= lower
            if n % (8*length) == 0 and r % 8 == 0:
                y = attaining_word(n, length, r)
                assert axis_distance(y, target) == d
                assert trivial_loss(y) == best == lower
            checks += 1

    # Independent full enumeration includes a target with three-defect columns.
    for target in ((0, 1, 3), (0, 1, 3, 1), (0, 5, 12, 4)):
        n = len(target)
        opt = minimum_profile(target, 8*n)
        direct = [8*n+1]*(8*n+1)
        for spin in range(0, 1 << (4*n), 2):
            y = tuple((spin >> (4*j)) & 15 for j in range(n))
            d = axis_distance(y, target)
            direct[d] = min(direct[d], trivial_loss(y))
        assert direct == opt
        checks += len(direct)
    return checks


def segments():
    checks = 0
    for length in range(1, 10):
        period = [1 << ((j//length+3) % 4) for j in range(4*length)]
        for start, mask in product(range(len(period)), range(16)):
            if mask.bit_count() % 2 != 1:
                continue
            cost = 0
            for size in range(1, 2*len(period)+1):
                cost += (period[(start+size-1) % len(period)] ^ mask).bit_count()
                assert 2*cost >= 3*(size-length)
                checks += 1
    return checks


def thermodynamics():
    t, s = COLD, F(2, 5)
    matrix = [[s**(column_defects(x, 0).bit_count()+(x ^ y).bit_count())
               for y in range(16)] for x in range(16)]
    vector = [F(1)]*16
    for _ in range(8):
        vector = [sum(k*v for k, v in zip(row, vector)) for row in matrix]
    assert all(sum(k*v for k, v in zip(row, vector)) <= F(13, 10)*v0
               for row, v0 in zip(matrix, vector))
    k = F(129, 128)
    lo2 = log_bounds(2)[0]
    # In bits, (k-1)*256 = 2. Prove strictly more than 1/4 bit
    # without rounding an order-one number after an extreme subtraction.
    assert ((F(7, 4)*lo2) > k*log_bounds(1/s)[1]+log_bounds(F(13, 10))[1]
            + 8*log_bounds(1+t)[1])
    assert 2-4*F(127, 512) == k

    length = 1 << 126
    b = 13*t
    # 4 H_2(b/4) <= b log_2(4e/b) < 256b when 4e < 13.
    # The exponential series through degree three has tail at most
    # (1/4!)/(1-1/5), since later consecutive ratios are at most 1/5.
    e_upper = 1+1+F(1, 2)+F(1, 6)+F(1, 24)/(1-F(1, 5))
    assert 4*e_upper < 13
    deficit = 256*(F(1, length)+(1+F(3*length, 2))*b)+256*b+16*t
    assert deficit < F(1, 1 << 116)
    assert lo2 > F(1, 2)  # log_2(1+t) < 2t
    return deficit


def native():
    rng = Random(167)
    grid = grid_shape(4, 32)
    clauses = torus_clauses(grid, True, {e for e, cross in enumerate(grid.crossings) if cross & 2})
    model = TorusClauseLoss(clauses, grid)
    seen = 0
    for length in (1, 2, 4):
        target = slow_wall(32, length)
        for r in range(0, 32//length+1, 8):
            y = attaining_word(32, length, r)
            assert axis_distance(y, target) == 32+r
            assert 2*trivial_loss(y) == 3*32+2*32//length-(2+3*length)*r
            word = lift_columns(model, target, rng)
            assert direct_loss(clauses, word) == 8*32+32+32//length
            assert set(word) == set(model.names)
            seen += 1
    return seen


if __name__ == '__main__':
    deficit = thermodynamics()
    print(f'16 thermal row certificates and rate deficit below 2^-116 ({float(deficit):.4g} bits).')
    print(f'{segments()} constant-segment inequalities, {costs()} exact budget controls,'
          f' 67584 exhaustively scored sources and {native()} complete 32-column native words.')
