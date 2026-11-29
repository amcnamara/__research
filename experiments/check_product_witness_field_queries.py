"""Finite minimax, literal witness, coherent-query, and random-score decoding controls."""

from fractions import Fraction
from itertools import combinations, product
from math import prod
from random import Random

from extending_product_amplitudes_on_signed_switches import perfect_matchings
from product_witness_field_queries import (decode_constant, matching_formula, matching_hit_probability,
    optimal_matching_hit, padded_formula, padding_score, parity_from_random_scores, projective_point,
    witness_score)
from weak_literal_advice import Field


def satisfying(rows, n):
    def true(row, x):
        return any((x >> (abs(v)-1) & 1) == (v > 0) for v in row)
    assert all(len(row) == len(set(map(abs, row))) == 3 for row in rows)
    return tuple(x for x in range(1 << n) if sum(not true(row, x) for row in rows) == 0)


def partitions(n, cap):
    if not n:
        yield ()
        return
    for size in range(1, min(n, cap)+1):
        for tail in partitions(n-size, size):
            yield (size,)+tail


def color_profiles():
    counts = cases = 0
    for n in range(2, 13, 2):
        matchings = tuple(perfect_matchings(range(n)))
        best = {}
        for counts_per_color in partitions(n, n):
            labels = [j for j, k in enumerate(counts_per_color) for _ in range(k)]
            hits = sum(all(labels[i] != labels[j] for i, j in m) for m in matchings)
            score = Fraction(hits, len(matchings))
            assert score == matching_hit_probability(counts_per_color)
            for q in (2, 4, 8, 16):
                if len(counts_per_color) <= q+1:
                    best[q] = max(best.get(q, 0), score)
            counts += len(matchings)
            cases += 1
        assert all(optimal_matching_hit(n, q) == p for q, p in best.items())
    assert optimal_matching_hit(6, 2) == Fraction(8, 15)
    assert optimal_matching_hit(8, 2) == Fraction(12, 35)
    assert optimal_matching_hit(8, 4) == Fraction(68, 105)
    for n in (32, 128, 256, 1024):
        for q in (2, 4, 8, 16, 32):
            colors = q+1
            base = Fraction(colors-1, colors)**(n//2)
            score = optimal_matching_hit(n, q)
            cap = prod((Fraction((colors-1)*r, colors*(r-1)) for r in range(n, colors, -2)), start=1)
            assert base <= score <= cap
    return cases, counts


def all_truth_tables():
    comparisons = 0
    for n, field in ((3, Field(3)), (3, Field(7)), (2, Field(11))):
        points = tuple(projective_point(i, field) for i in range(field.q+1))
        activities = list(product(points, repeat=n))
        support_min = len(activities)
        for mask in range(1, 1 << (1 << n)):
            words = [x for x in range(1 << n) if mask >> x & 1]
            support = sum(witness_score(field, words, w) != 0 for w in activities)
            support_min = min(support_min, support)
            comparisons += len(activities)
        assert support_min == field.q**n
    return comparisons


def literal_controls():
    rng = Random(71517)
    field = Field(19)
    comparisons = props = 0
    for n in (2, 4, 6):
        for m in perfect_matchings(range(n)):
            yes = matching_formula(m)
            no = matching_formula(m, reject=True)
            assert [tuple(map(abs, row)) for row in yes] == [tuple(map(abs, row)) for row in no]
            choices = satisfying(yes, n+3)
            assert len(choices) == 1 << (n//2) and not satisfying(no, n+3)
            for _ in range(14):
                w = [(rng.randrange(field.q), rng.randrange(field.q)) for _ in range(n+3)]
                value = 1
                for i, j in m:
                    left, right = w[i], w[j]
                    det = field.table[left[0]][right[1]] ^ field.table[left[1]][right[0]]
                    value = field.table[value][det]
                for a, _ in w[n:]:
                    value = field.table[value][a]
                assert value == witness_score(field, choices, w)
                comparisons += 1
            # Read the named pairs directly from the two clauses after the zero-pad rows.
            recovered = [tuple(lit-1 for lit in row[:2]) for row in yes[7:-1:2]]
            pts = [(1, 0) for _ in range(n+3)]
            for i, j in recovered:
                pts[j] = (0, 1)
            assert witness_score(field, choices, pts) == 1
            props += 2*len(yes)*(1 << (n+3))
    return comparisons, props


def coherent_controls():
    n, q = 8, 2
    vectors = [c for c in product(range(q+1), repeat=n) if [c.count(j) for j in range(q+1)] == [3, 3, 2]]
    p = optimal_matching_hit(n, q)
    total = 0
    for m in perfect_matchings(range(n)):
        good = [all(c[i] != c[j] for i, j in m) for c in vectors]
        assert Fraction(sum(good), len(vectors)) == p
        # Coefficients have a common denominator, with the uniform 1/sqrt(size) suppressed.
        amplitudes = [1]*len(vectors)
        denom = 1
        ratio, previous = Fraction(1), Fraction(-1)
        for _ in range(4):
            assert Fraction(sum(a*a for a, hit in zip(amplitudes, good) if hit),
                            len(vectors)*denom**2) == p*ratio**2
            signed = [-a if ok else a for a, ok in zip(amplitudes, good)]
            twice_sum = 2*sum(signed)
            amplitudes = [twice_sum-len(vectors)*a for a in signed]
            denom *= len(vectors)
            previous, ratio = ratio, 2*(1-2*p)*ratio-previous
            total += len(vectors)
    return total


def path_controls():
    comparisons = 0
    for modulus, max_sites in ((3, 6), (7, 5), (11, 4)):
        field = Field(modulus)
        points = [projective_point(i, field) for i in range(field.q+1)]
        k = len(points)
        good, equal, infinity, dead = 1, 0, 0, 0
        for n in range(max_sites+1):
            words = [w for w in range(1 << n) if not (w & (w << 1))]
            live = 0
            for w in product(points, repeat=n):
                score = padding_score(field, w+((1, 0),)*3)
                assert score == witness_score(field, words, w)
                live += score != 0
                comparisons += 1
            assert live == good+infinity
            assert k**n-live <= Fraction(3*n*k**n, k*k)+Fraction(k**n, k)
            good, equal, infinity, dead = ((k-2)*good+(k-1)*infinity, good,
                                          good+(k-1)*equal, k*dead+equal+infinity)
    big, q = 65536, 4096
    assert 1-Fraction(3*big, (q+1)**2)-Fraction(4, q+1) > Fraction(987, 1000)
    assert Fraction(q, q+1)**big < Fraction(1, 8_000_000)
    return comparisons


def decoding_controls():
    rng = Random(61416)
    cases = 0
    for modulus, degree in ((11, 2), (19, 6), (67, 14)):
        field = Field(modulus)
        nodes = list(range(1, field.q))
        radius = (len(nodes)-degree-1)//2
        for faults in (0, 1, radius):
            for _ in range(10):
                coefficients = [rng.randrange(field.q) for _ in range(degree+1)]
                values = [field.evaluate(coefficients, t) for t in nodes]
                for i in rng.sample(range(len(nodes)), faults):
                    values[i] ^= rng.randrange(1, field.q)
                assert decode_constant(field, list(zip(nodes, values)), degree) == coefficients[0]
                cases += 1
    # Pairwise independent quadratic-curve evaluations for distinct nonzero parameters.
    field = Field(11)
    pairs = 0
    for t, s in combinations(range(1, field.q), 2):
        def at(v, a, b):
            return 1 ^ field.table[a][v] ^ field.table[b][field.table[v][v]]
        outputs = {(at(t, a, b), at(s, a, b)) for a, b in product(range(field.q), repeat=2)}
        assert len(outputs) == field.q**2
        pairs += len(outputs)
    return cases, pairs


def complete_random_score_reduction():
    rng = Random(79143)
    field = Field(1033)
    n, total = 3, 10
    trials = queries = 0
    for rows in (((1, 2, 3),), ((1, 2, 3), (-1, -2, -3)),
                 tuple(tuple(-j if x >> (j-1) & 1 else j for j in (1, 2, 3)) for x in range(8))):
        printed = padded_formula(rows, n, total)
        actual = satisfying(printed, total)
        expected = len(satisfying(rows, n)) % 2
        def scorer(supplied, w):
            nonlocal queries
            assert supplied == printed
            queries += 1
            score = witness_score(field, actual, w)
            return score ^ (1 if rng.randrange(3) == 0 else 0)
        assert parity_from_random_scores(field, rows, n, total, scorer, rng) == expected
        trials += 1
    return trials, queries


if __name__ == "__main__":
    hist, matchings = color_profiles()
    print(f"{hist} color histograms, {matchings} explicit matching/histogram comparisons.")
    print(f"{all_truth_tables()} projective-product scores on all nonempty small witness sets.")
    scores, input_rows = literal_controls()
    print(f"{scores} literal full scores and {input_rows} named row/word entries in the matched prints.")
    print(f"{coherent_controls()} Grover amplitude entries over all 105 eight-site matchings.")
    print(f"{path_controls()} exact path scores; large padding stays nonzero with probability above .987.")
    decoders, pairs = decoding_controls()
    print(f"{decoders} error-correcting decodes and {pairs} paired curve evaluations.")
    trials, queries = complete_random_score_reduction()
    print(f"{trials} complete reductions at GF(1024) and {queries} noisy queries scored on the printed formulas.")
