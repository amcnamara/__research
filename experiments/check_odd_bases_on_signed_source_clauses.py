"""Exact signed-row, orbit, basis, printing and distance tests."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb
from random import Random

from check_parity_scores_at_five_row_junctions import realize_source_word
from check_positive_clause_balancing import loss
from girth_in_the_truth_heat_bath_barrier import incidence_girth
from odd_bases_on_signed_source_clauses import (
    basis_fiber, far_right_sides, greedy_basis, join_cells, odd_equation,
    separated_triples, signed_row, twisted_cell_row,
)


def points(fiber):
    origin, directions = fiber
    result = [origin]
    for direction in directions:
        result += [x ^ direction for x in result]
    return result


def orbit_controls():
    checked = 0
    for rhs, choice, word in product(range(2), range(3), range(8)):
        row = signed_row((1, 2, 3), rhs, choice)
        mask, bit = odd_equation(row)
        assert (mask, bit) == (7, rhs)
        assert not (loss([row], 0) or loss([row], 7))
        assert sum(loss([row], word ^ shift) for shift in (0, 3, 5, 6)) == (
            (word.bit_count() % 2) ^ rhs)
        checked += 1
    return checked


def basis_controls():
    scopes = [(1 + i, 3 + j, 5 + (i ^ j)) for i, j in product(range(2), repeat=2)]
    patterns, orders, atoms = set(), 0, 0
    for syndrome in range(16):
        rows = [signed_row(row, syndrome >> i & 1, i) for i, row in enumerate(scopes)]
        for order in permutations(range(4)):
            keep = greedy_basis(rows, order)
            words = points(basis_fiber(rows, keep))
            predicted = [x for x in range(64) if all(
                ((x & odd_equation(rows[i])[0]).bit_count() % 2) == odd_equation(rows[i])[1]
                for i in keep)]
            assert sorted(words) == predicted
            mismatches = [sum(((x & mask).bit_count() % 2) != b
                              for mask, b in map(odd_equation, rows)) for x in words]
            assert len(set(mismatches)) == 1
            assert 4 * sum(loss(rows, x) for x in words) == mismatches[0] * len(words)
            if syndrome.bit_count() % 2 == 0:
                assert all(loss(rows, x) == 0 for x in words)
            patterns.add((syndrome.bit_count() % 2, tuple(sorted(keep))))
            orders += 1
            atoms += len(words)
    return len(patterns), orders, atoms


def chain_controls(rng):
    cell = [signed_row((1 + i, 3 + j, 5 + (i ^ j)), int(i == j == 1), i + j)
            for i, j in product(range(2), repeat=2)]
    rows = join_cells([cell, cell])
    checks = atoms = 0
    for _ in range(32):
        order = rng.sample(range(len(rows)), len(rows))
        keep = greedy_basis(rows, order)
        assert 8 in keep
        projected = Counter((w & 63, (w >> 6) & 63) for w in points(basis_fiber(rows, keep)))
        local = []
        for offset in (0, 4):
            local_order = [i - offset for i in order if offset <= i < offset + 4]
            local.append(points(basis_fiber(cell, greedy_basis(cell, local_order))))
        assert projected == Counter(product(*local))
        atoms += sum(projected.values())
        checks += 1
    native = sum(realize_source_word(rows, w, d)
                 for w, d in product((0, (1 << 13) - 1), (False, True)))
    return checks, atoms, native


def geometry_controls():
    output = []
    for girth in (4, 6, 8, 10, 12):
        rows = separated_triples(65, 5, girth)
        assert all(a <= 65 < b <= 130 < c <= 195 for a, b, c in rows)
        assert max(Counter(v for row in rows for v in row).values()) <= 5
        pairs = [pair for row in rows for pair in combinations(row, 2)]
        assert len(pairs) == len(set(pairs))
        actual = incidence_girth(195, rows)
        assert actual > girth
        output.append((girth, len(rows), actual if actual <= 195 + len(rows) else "forest"))
    small = [(1 + a, 4 + b, 7 + ((a + b) % 3)) for a, b in product(range(3), repeat=2)]
    for cutoff in (1, 2, 3):
        syndrome, distance = far_right_sides(small, cutoff)
        masks = [sum(1 << (v - 1) for v in row) for row in small]
        distances = [sum(((x & u).bit_count() % 2) != (syndrome >> i & 1)
                         for i, u in enumerate(masks)) for x in range(512)]
        assert min(distances) == distance
        size = len({tuple((x & u).bit_count() % 2 for u in masks) for x in range(512)})
        if sum(comb(9, j) for j in range(cutoff)) * size < 512:
            assert distance >= cutoff
    # The first certified-density size in the theorem also passes an integer union bound.
    assert (1 << 3) * sum(comb(384, j) for j in range(168)) < 1 << 384
    return output


def twisted_controls(rng):
    checked = 0
    for h in (1, 2, 3):
        d = 1 << h
        size = d * d
        for a, b in product(range(size), repeat=2):
            row = twisted_cell_row(h, a, b)
            for v in range(d):
                sign_product = ((b >> h) & v).bit_count() + ((a >> h) & (v ^ (b % d))).bit_count()
                total = (((a ^ b) >> h) & v).bit_count() + odd_equation(row)[1]
                assert (sign_product - total) % 2 == 0
                checked += 1
    # Stream all actual signed million-row sites at the first dimension with the strict bound.
    h = 5
    size = 1 << (2 * h)
    bits = [rng.randrange(2) for _ in range(3 * size)]
    miss = 0
    rotated = [0] * 4
    corners = Counter()
    for a, b in product(range(size), repeat=2):
        row = twisted_cell_row(h, a, b)
        u, v, w = row
        truth = ((bits[abs(u)-1] ^ (u < 0)) | ((bits[abs(v)-1] ^ (v < 0)) << 1)
                 | ((bits[abs(w)-1] ^ (w < 0)) << 2))
        miss += int(truth.bit_count() % 2 == 0)
        for i, shift in enumerate((0, 3, 5, 6)):
            rotated[i] += int(truth == shift)
        corners[(u < 0, v < 0, w < 0)] += 1
    assert sum(rotated) == miss and len(corners) == 6
    assert miss * 5 >= 2 * size**2
    assert Fraction(1, 32) < Fraction(1, 25)
    return checked, size**2, miss, rotated


if __name__ == '__main__':
    rng = Random(729)
    print("Literal corner rotations", orbit_controls())
    print("Distinct signed bases, all orders, fiber atoms", basis_controls())
    print("Connected global orders, product atoms, individual native rows", chain_controls(rng))
    print("Requested girth, clauses and measured girth", geometry_controls())
    print("Signed matrix products, large Latin rows, mismatches and four losses", twisted_controls(rng))
