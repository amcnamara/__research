"""Exact interpolation, steering and dual bounds for local clause purifications."""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations

from pure_clause_subspaces import E, ONE, ZERO, addvec, catalogue, dot, mul, scale


def character(mask, word):
    return (-1) ** ((mask & word).bit_count() % 2)


def pattern_on(scope, word):
    return sum(((word >> i) & 1) << j for j, i in enumerate(scope))


def embed_pattern(scope, pattern):
    return sum(((pattern >> j) & 1) << i for j, i in enumerate(scope))


def seed_design(scopes):
    masks = sorted({embed_pattern(scope, p) for scope in scopes for p in range(8)})
    variables = max(i for scope in scopes for i in scope) + 1
    differences = defaultdict(set)
    for first, second in combinations(masks, 2):
        diff = first ^ second
        differences[diff.bit_length() - 1].add(diff)
    seed_count = 1 << (len(masks) * (len(masks) - 1) // 2).bit_length()
    labels = []

    def mask_label(mask):
        value = 0
        for i, label in enumerate(labels):
            if (mask >> i) & 1:
                value ^= label
        return value

    for i in range(variables):
        avoid = {mask_label(diff) for diff in differences[i]}
        labels.append(next(v for v in range(seed_count) if v not in avoid))
    assert len({mask_label(mask) for mask in masks}) == len(masks)
    seeds = [sum(((sigma & label).bit_count() % 2) << i for i, label in enumerate(labels))
             for sigma in range(seed_count)]
    assert all(sum(character(a ^ b, seed) for seed in seeds) == 0
               for a, b in combinations(masks, 2))
    return masks, seeds, variables


def local_rows(pattern, forbidden, frame):
    rays, pairs, triads = frame
    rows = []
    zero = (ZERO, ZERO, ZERO)

    def gate(left, right):
        total = addvec(left, right)
        assert dot(left, right) == ZERO
        for event in left, right, total, zero:
            sign = addvec(E, tuple(scale(-2, value) for value in event))
            assert dot(sign, sign) == ONE
            rows.append(sign)
        return total

    def sum_chain(events):
        total = events[0]
        for event in events[1:]:
            total = gate(total, event)
        return total

    flags = [E if p == pattern else zero for p in range(8)]
    assert sum_chain(flags) == E
    for j in range(3):
        assert sum_chain([flag for p, flag in enumerate(flags) if (p >> j) & 1]) == (
            E if (pattern >> j) & 1 else zero)
    events = []
    for ray in rays:
        norm, irrational = dot(ray, ray)
        assert not irrational
        projection = tuple(scale(Fraction(1, norm), mul(x, ray[2])) for x in ray)
        events.append(projection if pattern == forbidden else zero)
    for i, j in pairs:
        gate(events[i], events[j])
    for i, j, k in triads:
        assert gate(gate(events[i], events[j]), events[k]) == flags[forbidden]
    assert len(rows) == 480
    assert all(row[2] in ((-1, 0), ONE) for row in rows) == (pattern != forbidden)
    return rows


def verify_interpolation(scopes):
    masks, seeds, variables = seed_design(scopes)
    dimension = len(masks)
    owner = defaultdict(list)
    for mask in masks[1:]:
        scope = next(s for s in scopes if embed_pattern(s, 7) & mask == mask)
        owner[scope].append(mask)
    for word in range(1 << variables):
        kernel = [sum(character(mask, word ^ seed) for mask in masks) for seed in seeds]
        assert sum(k * k for k in kernel) == len(seeds) * dimension
        dual = {}
        for scope, assigned in owner.items():
            bucket = [0] * 8
            for seed, k in zip(seeds, kernel):
                bucket[pattern_on(scope, seed)] += k
            target = pattern_on(scope, word)
            # Reproduction of these eight point masses implies reproduction of
            # every row function on the scope, including the guarded ray rows.
            assert bucket == [len(seeds) if p == target else 0 for p in range(8)]
            for p in range(8):
                dual[scope, p] = -sum(character(mask, word ^ embed_pattern(scope, p))
                                      for mask in assigned)  # twice the coefficient
        assert 4 + sum(v * v for v in dual.values()) == 4 * (2 * dimension - 1)
        for seed, k in zip(seeds, kernel):
            assert 2 + sum(value * (1 - 2 * (pattern_on(scope, seed) == p))
                           for (scope, p), value in dual.items()) == 2 * k
    return dimension, len(seeds)


def verify_unique_instance(rows):
    scopes = [(0, 1, 2), (3, 4, 5)]
    target = 5 | (3 << 3)
    clauses = [(scope, p) for scope in scopes for p in range(8)
               if p != pattern_on(scope, target)]
    masks, seeds, variables = seed_design(scopes)
    dimension = len(masks)
    kernel = [sum(character(mask, target ^ seed) for mask in masks) for seed in seeds]
    violations = [sum(pattern_on(scope, word) == p for scope, p in clauses)
                  for word in range(1 << variables)]
    assert [w for w, count in enumerate(violations) if not count] == [target]
    bad = target ^ ((1 << variables) - 1)
    zero_origin_weights = []
    perturbation = Fraction(1, 1000000)
    perturbed_weights = []
    for scope, forbidden in clauses:
        target_rows = rows[pattern_on(scope, target), forbidden]
        assert all(row[0] == row[1] == ZERO and row[2] in (ONE, (-1, 0))
                   for row in target_rows)
        buckets = [sum(k for k, seed in zip(kernel, seeds) if pattern_on(scope, seed) == p)
                   for p in range(8)]
        assert buckets[pattern_on(scope, target)] == len(seeds)
        assert sum(abs(weight) for weight in buckets) == len(seeds)
        bad_rows = rows[pattern_on(scope, bad), forbidden]
        for target_row, row in zip(target_rows, bad_rows):
            assert target_row[2][1] == row[2][1] == 0
            amplitude = target_row[2][0] + perturbation * row[2][0]
            perturbed_weights.append(amplitude ** 2)
            weight, irrational = dot(row[:2], row[:2])
            assert not irrational
            zero_origin_weights.append(weight)
    norm = sum(zero_origin_weights)
    ambient = len(zero_origin_weights)
    assert norm and min(zero_origin_weights) == 0
    tv = sum(abs(Fraction(w, norm) - Fraction(1, ambient)) for w in zero_origin_weights) / 2
    assert tv >= Fraction(violations[bad], 4800 * len(clauses))
    perturbed_norm = sum(perturbed_weights)
    perturbed_tv = sum(abs(w / perturbed_norm - Fraction(1, ambient))
                       for w in perturbed_weights) / 2
    assert 0 < perturbed_tv < Fraction(dimension, 294 * ambient)
    perturbed_dual = dimension + perturbation * sum(character(mask, target ^ bad) for mask in masks)
    assert ambient * perturbed_dual ** 2 >= perturbed_norm * (dimension - 147 * ambient * perturbed_tv) ** 2
    known = Fraction(1, dimension)
    blind = Fraction(violations.count(0), 1 << variables)
    dual_initial = Fraction(dimension, ambient)
    dual_target = Fraction(dimension ** 2, ambient)
    assert dual_initial / dual_target == known
    print(f'Unique block instance: N={ambient}, D={dimension}, known-w={known}, '
          f'blind={blind}, wrong-seed zero-origin TV={tv}')


if __name__ == '__main__':
    frame = catalogue()
    rows = {(pattern, forbidden): local_rows(pattern, forbidden, frame)
            for pattern in range(8) for forbidden in range(8)}
    for scopes in ([(0, 1, 2), (3, 4, 5)], [(0, 1, 2), (1, 2, 3), (0, 3, 4)]):
        dimension, seed_count = verify_interpolation(scopes)
        print(f'Scopes {scopes}: D={dimension}, L={seed_count}, all targets checked')
    verify_unique_instance(rows)
