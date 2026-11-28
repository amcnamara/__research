"""Exact and literal tests of the random-basis decoder on connected YES sources."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb, prod
from random import Random

from random_column_bases_on_affine_sat import (
    columns_of, coordinate_forms, edge_cells, greedy_indices, old_from_information_set,
    primal_word, random_basis_draw, read_old_singletons, singleton_majority,
)
from reading_one_affine_path_syndrome import (
    column_degree_and_rank, evidence, expanded_checks, loss, physical_extension, syndrome_word,
)


def cycle(size):
    return [(i, (i+1) % size) for i in range(size)]


def grid(side):
    return [(i, j) for i in range(side**2)
            for j in (i+1, i+side) if j < side**2 and
            (j == i+side or j // side == i // side)]


def literal_comparison(clauses, rows, cols, forms, order, ones=0):
    word, pivots = primal_word(rows, cols, order, ones)
    free = greedy_indices([mask for mask, _ in forms], reversed(order))
    assert set(free).isdisjoint(pivots) and len(pivots) + len(free) == len(forms)
    old = old_from_information_set(forms, free, ones)
    assert read_old_singletons(clauses, word) == old
    assert word == syndrome_word(clauses, old)
    assert all(((mask & word).bit_count() & 1) == rhs for mask, rhs in rows)
    assert word.bit_count() == 3*len(clauses) + 4*loss(clauses, old)
    return free, word


def single_clause_orders():
    count = 0
    for clause in ((1, 2, 3), (-1, -3, 2), (1, -1, 2), (-1, -1, -1)):
        clauses = [clause]
        rows, forms = evidence(clauses), coordinate_forms(clauses)
        cols = columns_of(rows, 7)
        for order in permutations(range(7)):
            literal_comparison(clauses, rows, cols, forms, order)
            count += 1
    return count


def support_checks(rng):
    """Compare the support criterion to zero-row rank and construct a column order."""
    count = orders = 0
    for clauses in ([(-1, 2, 3)], [(1, -1, 2), (-4, -4, -4)],
                    [(1, 2, 3), (-2, 4, 5)], edge_cells(cycle(3), 2277)):
        n = max(abs(v) for c in clauses for v in c)
        present = {abs(v) for c in clauses for v in c}
        forms = coordinate_forms(clauses)
        masks = [mask for mask, _ in forms]
        rows = evidence(clauses)
        cols = columns_of(rows, len(forms))
        for old in range(1 << n):
            word = syndrome_word(clauses, old)
            zeros = [i for i in range(len(forms)) if not word >> i & 1]
            rank = len(greedy_indices(masks, zeros))
            covered = {abs(v) for c in clauses if not loss([c], old) for v in c}
            assert rank == len(covered)
            if len(clauses) == 24:
                assert covered == present
            if covered == present and (n < 12 or rng.randrange(32) == 0):
                order = [i for i in range(len(forms)) if word >> i & 1] + zeros
                assert primal_word(rows, cols, order)[0] == word
                orders += 1
            count += 1
    return count, orders


def isolated_cell():
    directions = list(range(1, 8))
    shapes = Counter(tuple(sorted(greedy_indices(directions, order)))
                     for order in permutations(range(7)))
    assert len(shapes) == 28 and set(shapes.values()) == {180}
    count = 0
    for plant in range(8):
        clauses = edge_cells([(0, 1)], plant)[:7]
        forms = coordinate_forms(clauses)
        classes = [[i for i, (m, _) in enumerate(forms) if m == mask]
                   for mask in directions]
        distribution = Counter()
        for shape, multiplicity in shapes.items():
            for labels in product(*(classes[j] for j in shape)):
                old = old_from_information_set(forms, labels)
                assert loss(clauses, old) == (old != plant)
                distribution[old] += multiplicity
                count += 1
        denom = sum(distribution.values())
        for old in range(8):
            expected = Fraction(64, 343) if old == plant else Fraction(279, 2401)
            assert Fraction(distribution[old], denom) == expected
    return count


def protected_pairs(basis_masks, groups):
    chosen = []
    for j in range(groups):
        projections = {}
        for mask in sorted(basis_masks):
            projection = (mask >> (3*j+1)) & 3
            if projection:
                assert mask & ~(7 << (3*j)) == 0
                projections.setdefault(projection, mask)
        assert len(projections) >= 2
        chosen.append(tuple(projections[p] for p in sorted(projections)[:2]))
    return chosen


def marked_cells(old, plant, pairs):
    diff = old ^ plant
    return sum(1 << j for j, pair in enumerate(pairs)
               if any((diff & mask).bit_count() & 1 for mask in pair))


def conditional_atoms(rng):
    """Sum the actual old atoms at fixed unsigned directions on a three-cell ring."""
    g, n = 3, 12
    atoms = repairs = 0
    for case in range(12):
        plant = rng.getrandbits(n)
        clauses = edge_cells(cycle(g), plant)
        rng.shuffle(clauses)
        forms = coordinate_forms(clauses)
        classes = defaultdict(Counter)
        for mask, offset in forms:
            classes[mask][offset] += 1
        order = rng.sample(range(len(forms)), len(forms))
        free = greedy_indices([mask for mask, _ in forms], reversed(order))
        masks = [forms[i][0] for i in free]
        pairs = protected_pairs(masks, g)
        assert all(classes[m][(m & plant).bit_count() & 1] == 4 and
                   sum(classes[m].values()) == 7 for pair in pairs for m in pair)
        denom = prod(sum(classes[m].values()) for m in masks)
        marked_mass = Counter()
        bad_limit = sum(comb(g, j) * 33**j * 16**(g-j)
                        for j in range((g+1)//2))
        passing = 0
        losses = [loss(clauses, old) for old in range(1 << n)]
        for old, violated in enumerate(losses):
            weight = prod(classes[m][(m & old).bit_count() & 1] for m in masks)
            marked = marked_cells(old, plant, pairs)
            assert marked.bit_count() <= violated
            marked_mass[marked] += weight
            if 16*violated < len(clauses):
                passing += weight
            atoms += 1
        assert sum(marked_mass.values()) == denom
        assert passing * 49**g <= bad_limit * denom
        for pattern in range(1 << g):
            s = pattern.bit_count()
            assert marked_mass[pattern] * 49**g == denom * 33**s * 16**(g-s)
        if case < 2:
            initial = old_from_information_set(forms, free)
            marked = marked_cells(initial, plant, pairs).bit_count()
            for old in range(1 << n):
                altered = sum(((forms[i][0] & old).bit_count() & 1) ^ forms[i][1]
                              for i in free)
                for flip in [0] + [1 << j for j in range(n)]:
                    assert losses[old ^ flip] >= marked - altered - flip.bit_count()
                    repairs += 1
    return atoms, repairs


def connected_comparisons(rng):
    draws = expanded = 0
    for edges in [cycle(3), cycle(4), cycle(9), grid(3), grid(4)]:
        g = len(edges)
        n = 3*g + len({v for edge in edges for v in edge})
        for _ in range(3):
            plant = rng.getrandbits(n)
            clauses = edge_cells(edges, plant)
            clauses = [tuple(rng.sample(c, 3)) for c in clauses]
            rng.shuffle(clauses)
            degrees = Counter(abs(v) for c in clauses for v in c)
            assert len(clauses) == len(set(tuple(sorted(c)) for c in clauses)) == 8*g
            assert all(len({abs(v) for v in c}) == 3 for c in clauses)
            assert max(degrees.values()) == 8 and len(degrees) == n
            assert loss(clauses, plant) == loss(clauses, singleton_majority(clauses)) == 0
            rows, forms = evidence(clauses), coordinate_forms(clauses)
            cols = columns_of(rows, len(forms))
            assert column_degree_and_rank(rows, len(forms)) == len(rows) == 56*g-n
            for _ in range(4):
                order = rng.sample(range(len(forms)), len(forms))
                free, word = literal_comparison(clauses, rows, cols, forms, order)
                ones = sum(rng.getrandbits(1) << j for j in free)
                literal_comparison(clauses, rows, cols, forms, order, ones)
                draws += 2
                if g == 3:
                    _, raw_checks = expanded_checks(rows, len(forms))
                    raw = physical_extension(word, len(forms), rng)
                    assert all(((raw & mask).bit_count() & 1) == rhs
                               for mask, rhs in raw_checks)
                    expanded += len(raw_checks)
            old, violations, word = random_basis_draw(clauses, rng)
            assert violations == loss(clauses, old) and word == syndrome_word(clauses, old)
            draws += 1
    return draws, expanded


def signed_matchings(q, shifts, plant, rng):
    clauses = []
    for d in range(shifts):
        for i in range(q):
            sites = (i, q+(i+d) % q, 2*q+(i+2*d) % q)
            mismatch = rng.randrange(1, 8)
            corner = [((plant >> v) & 1) ^ ((mismatch >> j) & 1)
                      for j, v in enumerate(sites)]
            clauses.append(tuple(-(v+1) if bit else v+1 for v, bit in zip(sites, corner)))
    return clauses


def linear_source_checks(rng):
    counts = 0
    for r in (1, 2, 3):
        for masks in combinations(range(1, 8), r):
            if len(greedy_indices(masks, range(r))) < r:
                continue
            for plant in range(8):
                offsets = Counter(tuple(1 ^ ((m & corner).bit_count() & 1) for m in masks)
                                  for corner in range(8) if corner != plant)
                for bits in product((0, 1), repeat=r):
                    assert Fraction(offsets[bits], 7) <= Fraction(8, 7*2**r)
                    counts += 1
    q, shifts = 65, 64
    plant = rng.getrandbits(3*q)
    clauses = signed_matchings(q, shifts, plant, rng)
    pairs = [pair for c in clauses for pair in combinations(tuple(map(abs, c)), 2)]
    assert len(set(pairs)) == len(pairs) == 3*len(clauses)
    degrees = Counter(abs(v) for c in clauses for v in c)
    assert len(degrees) == 3*q and set(degrees.values()) == {shifts}
    assert loss(clauses, plant) == 0
    for j in range(shifts):
        assert len({abs(v) for c in clauses[j*q:(j+1)*q] for v in c}) == 3*q
    for small_q, small_d in ((3, 2), (5, 4)):
        small = signed_matchings(small_q, small_d, rng.getrandbits(3*small_q), rng)
        rows, forms = evidence(small), coordinate_forms(small)
        cols = columns_of(rows, len(forms))
        for _ in range(12):
            order = rng.sample(range(len(forms)), len(forms))
            literal_comparison(small, rows, cols, forms, order)
    assert (Fraction(8, 7)**3)**2 * Fraction(7, 16) == Fraction(16384, 16807) < 1
    assert Fraction(25, 24)**4 * Fraction(174, 175)**29 < Fraction(499, 500)
    forms = coordinate_forms(clauses)
    masks = [mask for mask, _ in forms]
    order = rng.sample(range(len(forms)), len(forms))
    free = greedy_indices(masks, order)
    assert len(free) == 3*q
    old = old_from_information_set(forms, free)
    cost = loss(clauses, old)
    word = syndrome_word(clauses, old)
    assert all(not (word >> i & 1) for i in free)
    assert word.bit_count() == 3*len(clauses) + 4*cost
    return counts, len(pairs), len(forms), cost


def main():
    rng = Random(610763)
    print("Single-clause column orders:", single_clause_orders())
    print("Weighted local label choices:", isolated_cell())
    print("Conditional old atoms and repair checks:", *conditional_atoms(rng))
    print("Connected draws and physical parity equations:", *connected_comparisons(rng))
    print("Old-word support ranks and realizing orders:", *support_checks(rng))
    print("Signed densities, distinct pairs, syndrome sites and native loss:",
          *linear_source_checks(rng))
    p = Fraction(33, 49)
    t = (1-p)/p
    assert (1-p+p*t)**2/t == Fraction(2112, 2401) < Fraction(47, 50)**2
    assert p-Fraction(1, 2) == Fraction(17, 98)
    for g in (16, 64, 256):
        upper = sum(comb(g,i)*p**i*(1-p)**(g-i) for i in range((g+1)//2))
        print(f"Cells {g}, exact binomial upper {float(upper):.9g}")


if __name__ == "__main__":
    main()
