"""Independent finite checks of nonlinear features, graph reductions and thermal affine tests."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import prod
from random import Random

from check_regular_cold_queries_and_long_plane_spin_pairs import span
from overlapping_matching_error_patches import dependencies, indices
from two_input_boolean_charts_on_retained_sat_rows import (
    directional_cost, graphic_reduction, linear_combination,
    polynomial_rows, surviving_monomials,
)


def evaluate(gates, word):
    out = 0
    for j, (a, b, table) in enumerate(gates):
        index = 2*(word >> a & 1) + (word >> b & 1)
        out |= (table >> index & 1) << j
    return out


def product_table(probabilities):
    return [prod(p if word >> j & 1 else 1-p for j, p in enumerate(probabilities))
            for word in range(1 << len(probabilities))]


def parity_word(rows, x):
    return sum(((r & x).bit_count() % 2) << j for j, r in enumerate(rows))


def gate_and_graph_tests(rng):
    maps = [(a,b,table) for a,b in product(range(5), repeat=2) for table in range(16)]
    gates = rng.sample(maps, len(maps))
    rows, offsets, sites, pairs = polynomial_rows(gates)
    truth = [evaluate(gates, x) for x in range(1 << sites)]
    for x, output in enumerate(truth):
        features = x | sum(((x >> a) & (x >> b) & 1) << (sites+j)
                           for j,(a,b) in enumerate(pairs))
        assert parity_word(rows, features) ^ offsets == output
    checked = tight_lifts = 0
    for _ in range(750):
        g = tuple(rng.choice(maps) for _ in range(rng.randrange(3, 13)))
        formal, _, sites, _ = polynomial_rows(g)
        graph, lifts = graphic_reduction(formal, sites)
        checks = set(span(dependencies(formal)))
        surviving = span(dependencies(graph))
        rebuilt = {linear_combination(lifts, word) for word in surviving}
        assert rebuilt == checks
        for word in surviving:
            original = linear_combination(lifts, word)
            assert original.bit_count() <= 2*word.bit_count()
            tight_lifts += bool(word) and original.bit_count() == 2*word.bit_count()
            checked += 1
    assert tight_lifts
    return len(maps)*len(truth), checked, tight_lifts


def puncturing_tests(rng):
    cases = spans_checked = 0
    for n in range(3, 9):
        for _ in range(60):
            rows = tuple(rng.randrange(1, 1<<n) for _ in range(n+4))
            gates = tuple((rng.randrange(n), rng.randrange(n), rng.randrange(16)) for _ in rows)
            formal, _, _, _ = polynomial_rows(gates)
            c = set(span(dependencies(rows)))
            d = set(span(dependencies(formal)))
            common = len(c & d)
            p,q,pivots,keep,edges,lifts = directional_cost(rows,gates)
            assert (1<<p)*common == len(d) and (1<<q)*common == len(c)
            assert pivots.bit_count() == p
            cap = max(sum(r >> i & 1 for r in rows) for i in range(n))
            for word in span(dependencies(edges)):
                lift = linear_combination(lifts, word)
                old = sum(1 << keep[i] for i in indices(lift))
                assert old in c and old in d and old.bit_count() <= 2*word.bit_count()
                spans_checked += 1
            assert ((cap-1)*p + q >= len(dependencies(rows))-len(dependencies(edges)))
            cases += 1
    return cases, spans_checked


def character_tests():
    n = 4
    all_pairs = tuple(combinations(range(n), 2))
    probabilities = [(F(1,4), F(2,3), F(1,3), F(3,4)), (F(1,2),)*n]
    cases = matched = 0
    for biases in probabilities:
        mass = product_table(biases)
        s = min(min(p,1-p) for p in biases)
        for linear in range(1<<n):
            for e in range(1<<len(all_pairs)):
                edges = [all_pairs[j] for j in indices(e)]
                singles, pairs = surviving_monomials(indices(linear),edges)
                sites = {v for ab in pairs for v in ab}
                assert len(sites) == 2*len(pairs)
                assert all(ab in pairs for ab in edges if set(ab) <= sites)
                delta = max(2, max((sum(v in edge for edge in edges) for v in range(n)), default=0))
                count = len(singles)+len(pairs)
                assert 6*delta*(delta+1)*count >= linear.bit_count()+len(edges)
                expectation = 0
                for x, weight in enumerate(mass):
                    power = (x & linear).bit_count() + sum((x >> a) & (x >> b) & 1 for a,b in edges)
                    expectation += (-1)**power * weight
                assert abs(expectation) <= (1-2*s**2)**count
                cases += 1
                matched += len(pairs)
    return cases, matched


def cross_support_probabilities(rng):
    records = subspaces = 0
    n = 5
    for _ in range(270):
        count = rng.randrange(5, 11)
        target_rows = tuple(rng.randrange(1,1<<n) for _ in range(count))
        h = rng.randrange(1<<count)
        gates = tuple((rng.randrange(n), rng.randrange(n), rng.randrange(16)) for _ in range(count))
        formal, offset, size, pairs = polynomial_rows(gates)
        target_image = [h ^ parity_word(target_rows, x) for x in range(1<<n)]
        c = dependencies(target_rows)
        d = dependencies(formal)
        u = lambda row: all(((row ^ offset) & word).bit_count()%2 == 0 for word in d)
        p, q, *_ = directional_cost(target_rows,gates)
        w = rng.choice((F(1), F(1,3), F(1,256)))
        occurrence = max(sum(r >> j & 1 for r in target_rows) for j in range(n))
        site_floor = w**occurrence/(1+w**occurrence)
        mass = [w**word.bit_count() for word in target_image]
        p_chart = sum(v for y,v in zip(target_image,mass) if u(y))/sum(mass)
        assert p_chart <= (1-site_floor)**p
        biases = [rng.choice((F(1,5), F(3,5), F(4,5))) for _ in range(n)]
        latent = product_table(biases)
        emitted = [evaluate(gates,x) for x in range(1<<n)]
        names = set(target_image)
        q_target = sum(v for y,v in zip(emitted,latent) if y in names)
        # Compute the signed-character projector in the actual bit law as a separate sum.
        signed = F(0)
        for check in span(c):
            signed += sum((-1)**((check & (h^y)).bit_count())*v for y,v in zip(emitted,latent))
        assert signed / (1<<len(c)) == q_target
        # Retain independent coefficient vectors from the true checks.
        masks = [linear_combination(formal, v) for v in c]
        dependent = {v.bit_length()-1 for v in dependencies(masks)}
        basis = [v for j,v in enumerate(masks) if j not in dependent]
        assert len(basis) == q
        s = min(min(t,1-t) for t in biases)
        upper = F(0)
        for form in span(basis):
            singles, matching = surviving_monomials(indices(form & ((1<<size)-1)),
                                                    [pairs[j] for j in indices(form >> size)])
            upper += (1-2*s**2)**(len(singles)+len(matching))
            subspaces += 1
        assert q_target <= upper/(1<<q)
        records += len(emitted)
    return records, subspaces


def scale_checks():
    # Store binary exponents, rather than constructing doubly exponential dyadics.
    u, v = 2, 1
    for _ in range(256):
        exponent = max(1033, 2*u+2*v+6)+6
        next_u, next_v = 2*(exponent+5), exponent+4
        assert 1-next_u//2 <= -exponent-3 and -next_v <= -exponent-3
        assert next_u > u and next_v > v
        u, v = next_u, next_v
    assert 1-F(25,26)/F('.9999')-F(1,128) > F(1,64)
    return 256, exponent.bit_length()


if __name__ == "__main__":
    rng = Random(291013)
    print("Truth table atoms, lifted cycles, tight two-row lifts", gate_and_graph_tests(rng), flush=True)
    print("Directional comparisons and surviving checks", puncturing_tests(rng), flush=True)
    print("Polynomial characters and induced matching terms", character_tests(), flush=True)
    print("Thermal cross-support atoms and character sums", cross_support_probabilities(rng), flush=True)
    print("Separated degree/bias scales and final exponent bit length", scale_checks())
