"""Check typical-zero bounds, ternary path extinction, bounded occurrence, and noisy score correction."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from random import Random

from check_product_witness_field_queries import satisfying
from product_witness_field_queries import projective_point, witness_score
from typical_projective_scores_of_three_cnf import (bounded_occurrence_core, live_bound_polynomial,
    parity_from_ternary_scores, path_transfer, predecessor_bounds, score_with_error, span,
    ternary_padded_formula, ternary_padding_score)
from weak_literal_advice import Field


def all_normals():
    return {span(names) for k in range(5) for names in combinations(range(1, 16), k)}


def vector_constraints(v):
    evaluations = [0]
    for bit in v:
        evaluations.extend([x ^ bit for x in evaluations])
    return sum(1 << j for j, val in enumerate(evaluations) if not val)


def mask(space):
    return sum(1 << j for j in space)


def single_step_controls():
    spaces = all_normals()
    assert len(spaces) == 67
    comparisons = 0
    for modulus in (3, 7, 11):
        field = Field(modulus)
        k = field.q+1
        points = [projective_point(i, field) for i in range(k)]
        controls = [(mask(S), [(mask(prior), k if power == 0 else 1) for prior, power in predecessor_bounds(S)])
                    for S in spaces]
        for start in range(4):
            for rest in product(range(field.q), repeat=3-start):
                v = (0,)*start+(1,)+rest
                old = vector_constraints(v)
                images = [path_transfer(field, v, p) for p in points]
                live = [vector_constraints(im) for im in images if any(im)]
                for S, bounds in controls:
                    exact = sum(S & image == S for image in live)
                    upper = sum(price for prior, price in bounds if old & prior == prior)
                    assert exact <= upper
                    comparisons += 1
    expected = (0, 0, 27, 85, 76, 21)
    for s in (span((4, 10)), span((5, 2))):
        assert live_bound_polynomial(s, 5) == expected
    assert live_bound_polynomial(span((15,)), 2) == (0, 4, 6)
    assert sum(Fraction(c, 3**(i-2)) for i, c in enumerate(expected) if i >= 2) < 65
    return comparisons


def path_histories():
    counts = {}
    score_checks = 0
    for modulus, longest in ((3, 7), (7, 5), (11, 4), (19, 3)):
        field = Field(modulus)
        k = field.q+1
        points = [projective_point(i, field) for i in range(k)]
        for n in range(3, longest+1):
            triples = (7 << j for j in range(n-2))
            masks = tuple(triples)
            words = [x for x in range(1 << n) if all(x & m not in (0, m) for m in masks)]
            for w in product(points, repeat=n):
                assert ternary_padding_score(field, w+((1, 0),)*3) == witness_score(field, words, w)
                score_checks += 1
        inverse = [0]+[field.power(x, field.q-2) for x in range(1, field.q)]
        def normalize(v):
            first = next((x for x in v if x), 0)
            return tuple(field.table[inverse[first]][x] for x in v)
        # Two actual initial site activities give the four starting terminal weights.
        current = Counter(normalize(tuple(field.table[a][b] for a in left for b in right))
                          for left, right in product(points, repeat=2))
        cache = {}
        zero = (0,)*4
        for depth in range(3, 25):
            updated = Counter()
            for v, number in current.items():
                if v not in cache:
                    cache[v] = [normalize(path_transfer(field, v, p)) for p in points]
                for image in cache[v]:
                    updated[image] += number
            killed = updated[zero]-k*current[zero]
            assert killed >= 0
            if depth >= 8:
                assert Fraction(killed, k**depth) <= Fraction(130, k**3)
            old_live = k**(depth-1)-current[zero]
            counts[field.q] = (len(updated), float(Fraction(killed*k**2, old_live)))
            current = updated
    q = 1 << 22
    length = 128*q*q
    assert Fraction(16, q+1)+Fraction(130*length, (q+1)**3) < Fraction(1, 250)
    assert Fraction(length//2, (q+1)**2) > 63
    return score_checks, counts


def typical_scorer_checks():
    runs = 0
    for field, n in ((Field(3), 4), (Field(7), 3)):
        points = [projective_point(i, field) for i in range(field.q+1)]
        examples = [(), ((1,),), ((1,), (-1,)), ((-1, 2), (1, -2)),
                    ((1, -2, 3), (-1, 2, 3), (1, 2), (-3,))]
        for rows in examples:
            def satisfied(word):
                return all(any((word >> (abs(v)-1) & 1) == (v > 0) for v in row) for row in rows)
            words = [x for x in range(1 << n) if satisfied(x)]
            for w in product(points, repeat=n):
                assert score_with_error(field, rows, w, 2) == witness_score(field, words, w)
                runs += 1
    # Explicitly exercise a real one-sided error, with its complete probability mass.
    field = Field(3)
    points = [projective_point(i, field) for i in range(3)]
    clause_words = list(range(1, 8))
    single = Fraction(sum(witness_score(field, clause_words, w) != 0 for w in product(points, repeat=3)), 27)
    for bits in (1, 2, 3):
        size = 27*bits
        rows = [tuple(range(j+1, j+4)) for j in range(0, 3*size, 3)]
        assert score_with_error(field, rows, [(0, 1)]*(3*size), bits) == 0
        assert single**size <= Fraction(1, 2**bits)
    # For every nonempty truth table at width 3, and at width 2, check both branches of the proof.
    bound_checks = 0
    for n in (2, 3):
        for mask_bits in range(1, 1 << (1 << n)):
            words = [x for x in range(1 << n) if mask_bits >> x & 1]
            count = sum(witness_score(field, words, w) != 0 for w in product(points, repeat=n))
            if len(words) < 1 << n:
                assert count <= 3**n-1
            marginal = sum(sum(all(w[i][(x >> i) & 1] for i in range(n))
                               for w in product(points, repeat=n)) for x in words)
            assert count <= marginal
            bound_checks += 1
    return runs, bound_checks, single


def print_checks():
    rng = Random(719)
    examples = ((3, ((1, 2, 3),)), (3, ((1, 2, 3), (-1, -2, -3))),
                (4, ((1, -2, 3), (-2, -3, 4), (1, 3, -4))), (4, ()))
    comparisons = literal = 0
    for n, rows in examples:
        core, width, join = bounded_occurrence_core(rows, n)
        scopes = Counter(abs(v) for row in core for v in row)
        assert max(scopes.values(), default=0) <= 8
        # Read all seven fixed-zero clauses on each auxiliary triple directly.
        masks = {}
        for row in core:
            names = tuple(sorted(map(abs, row)))
            forbidden = sum(1 << i for i, v in enumerate(names) if -v in row)
            masks.setdefault(names, set()).add(forbidden)
        zeros = {v for names, signs in masks.items() if set(range(1, 8)) <= signs for v in names}
        other = [v for v in range(1, width+1) if v not in zeros]
        extensions = 0
        for x in range(1 << len(other)):
            word = sum(((x >> j) & 1) << (v-1) for j, v in enumerate(other))
            loss = sum(not any((word >> (abs(v)-1) & 1) == (v > 0) for v in row) for row in core)
            extensions += loss == 0
            literal += len(core)
        assert extensions == len(satisfying(rows, n))
        if width <= 10:
            assert len(satisfying(core, width)) == extensions
        total = width+11
        padded = ternary_padded_formula(core, width, total, join)
        degrees = Counter(abs(v) for row in padded for v in row)
        assert max(degrees.values()) <= 8 and len(degrees) == total
        reached = {1}
        for _ in range(total):
            for row in padded:
                names = set(map(abs, row))
                if reached & names:
                    reached |= names
        assert len(reached) == total
        comparisons += len(padded)
    # End-to-end recovery at the asserted curve size, with noise on one third of calls in expectation.
    field = Field(1033)
    count = 0
    for rows in (((1, 2, 3),), ((1, 2, 3), (-1, -2, -3))):
        printed = ternary_padded_formula(rows, 3, 12, 1)
        words = satisfying(printed, 12)
        def scorer(supplied, activities):
            nonlocal count
            assert supplied == printed
            count += 1
            return witness_score(field, words, activities) ^ int(rng.randrange(3) == 0)
        assert parity_from_ternary_scores(field, rows, 3, 12, 1, scorer, rng) == len(satisfying(rows, 3)) % 2
    return comparisons, literal, count


if __name__ == "__main__":
    print(f"{single_step_controls()} live subspace inequalities over three fields and all 67 binary spaces.")
    path, states = path_histories()
    print(f"{path} literal ternary path scores; (live or dead states, scaled terminal-step hazard): {states}.")
    runs, bounds, single = typical_scorer_checks()
    print(f"{runs} recursive scores; {bounds} truth sets; one binary-field ternary clause has support {single}.")
    rows, words, calls = print_checks()
    print(f"{rows} bounded-occurrence printable rows, {words} full core-row comparisons, {calls} noisy full scores.")
