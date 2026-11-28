"""Literal pads, microscopic clause tables, conditional drift, and fair-start passage."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, log2, prod
from random import Random

from check_sat_loss_at_five_row_junctions import clause_weight
from heat_bath_at_biased_equality_junctions import (
    COLD, coefficients, expanded_source, first_source_pass, one_probabilities)


def source_profile(clauses, word):
    profile = [0]*4
    for clause in clauses:
        truths = sum(((word >> (abs(lit)-1)) & 1) ^ (lit < 0) for lit in clause)
        profile[truths] += 1
    return tuple(profile)


def loss_on_core(n, edges, units, word):
    cut = sum(((word >> (u-1)) ^ (word >> (v-1))) & 1 for u, v in edges)
    zeros = n - word.bit_count()
    return cut, cut + units*zeros


def literal_controls():
    rng = Random(20671)
    cases = [(3, tuple(combinations(range(1, 4), 2)), 1),
             (4, ((1, 2), (2, 3), (3, 4), (4, 1)), 2),
             (4, tuple(combinations(range(1, 5), 2)), 2)]
    words = ratios = pad_odds = 0
    for n, edges, c in cases:
        rows, last = expanded_source(n, edges, c)
        assert len(rows) == 4*(len(edges)+c*n)
        assert last == n+2*(len(edges)+c*n)
        assert all(len(set(map(abs, row))) == 3 for row in rows)
        for word in range(1 << n):
            cut, failed = loss_on_core(n, edges, c, word)
            zero_units = c*(n-word.bit_count())
            true_units = c*n-zero_units
            equal = len(edges)-cut
            expected = (failed, 2*equal+cut+2*zero_units+true_units,
                        2*equal+cut+zero_units+2*true_units, cut+true_units)
            pads = (range(1 << (last-n)) if n == 3 else
                    [rng.getrandbits(last-n) for _ in range(32)])
            for suffix in pads:
                assert source_profile(rows, word | suffix << n) == expected
                words += 1
            for t, decorated in product((F(1, 2), COLD), (False, True)):
                h = tuple(clause_weight((1,)*i+(0,)*(3-i), t, decorated)
                          for i in range(4))
                edge, unit = coefficients(t, decorated)
                reference = (h[1]*h[2])**(2*len(edges)) * (h[1]*h[2]**2*h[3])**(c*n)
                score = prod(value**count for value, count in zip(h, expected))
                assert score == reference * edge**cut * unit**zero_units
                d = 2*len(edges)//n
                probabilities = one_probabilities(d, c, edge, unit)
                for v in range(1, n+1):
                    adjacent = [b if a == v else a for a, b in edges if v in (a, b)]
                    neighbors = sum((word >> (u-1)) & 1 for u in adjacent)
                    zero = word & ~(1 << (v-1))
                    one = zero | (1 << (v-1))
                    profiles = [source_profile(rows, x) for x in (zero, one)]
                    change = [b-a for a, b in zip(*profiles)]
                    odds = prod(w**p for w, p in zip(h, change))
                    assert probabilities[neighbors] == odds/(1+odds)
                    ratios += 1
                for v in range(n, last):
                    assert source_profile(rows, word ^ (1 << v)) == expected
                    pad_odds += 1
    return words, ratios, pad_odds


def bipartite_rows(degree, units, t, decorated):
    d, c = degree, units
    weights = coefficients(t, decorated)
    p = one_probabilities(d, c, *weights)
    rows, passes = {}, set()
    source_size = 4*(d*d+2*d*c)
    for u, v in product(range(d+1), repeat=2):
        loc = (u, v)
        flips = {}
        for dest, sites, probability in (
                ((u+1, v), d-u, p[v]), ((u-1, v), u, 1-p[v]),
                ((u, v+1), d-v, p[u]), ((u, v-1), v, 1-p[u])):
            if sites:
                flips[dest] = F(sites, 2*d)*probability
        flips[loc] = 1-sum(flips.values())
        assert all(0 <= value <= 1 for value in flips.values())
        rows[loc] = flips
        loss = d*(u+v)-2*u*v+c*(2*d-u-v)
        if 32*loss < 3*source_size:
            passes.add(loc)
    return rows, passes


def dyadic_hit(rows, passes, steps, precision=96):
    """Lower probabilities with common absolute error (1+max row size)*steps/scale."""
    scale = 1 << precision
    rounded = {x: [(y, int(p*scale)) for y, p in row.items()]
               for x, row in rows.items()}
    current = {x: scale*int(x in passes) for x in rows}
    for _ in range(steps):
        current = {x: (scale if x in passes else
                       sum(weight*current[y] for y, weight in row)//scale)
                   for x, row in rounded.items()}
    error = F((1+max(map(len, rows.values())))*steps, scale)
    return {x: F(h, scale) for x, h in current.items()}, error


def full_word_check():
    d, c, t = 2, 1, F(1, 2)
    n = 2*d
    edges = tuple(product(range(1, d+1), range(d+1, n+1)))
    clauses, _ = expanded_source(n, edges, c)
    compared = 0
    for decorated in (False, True):
        h = tuple(clause_weight((1,)*k+(0,)*(3-k), t, decorated) for k in range(4))
        mass = {}
        for x in range(1 << n):
            mass[x] = prod(v**k for v, k in zip(h, source_profile(clauses, x)))
        passed = {x for x in mass if 32*source_profile(clauses, x)[0] < 3*len(clauses)}
        baseline = {x: F(x in passed) for x in mass}
        rows, shells = bipartite_rows(d, c, t, decorated)
        for step in range(7):
            lower, error = dyadic_hit(rows, shells, step)
            for x, actual in baseline.items():
                state = ((x & ((1 << d)-1)).bit_count(), (x >> d).bit_count())
                assert lower[state] <= actual <= lower[state]+error
                compared += 1
            future = {}
            for x in mass:
                probability = 0
                for v in range(n):
                    y = x ^ (1 << v)
                    probability += (mass[x]*baseline[x]+mass[y]*baseline[y])/(mass[x]+mass[y])
                future[x] = 1 if x in passed else probability/n
            baseline = future
    return compared


def expander_fixture():
    d, c, n = 32, 16, 64
    edges = tuple(product(range(1, d+1), range(d+1, n+1)))
    s = 4*(d*d+c*n)
    comparisons = Counter()
    for decorated in (False, True):
        edge, unit = coefficients(COLD, decorated)
        assert COLD < edge < 16*COLD and COLD/8 < unit < COLD
        assert edge > 32*unit
        j, h = -log2(edge), -log2(unit)
        q = one_probabilities(d, c, edge, unit)
        rows, passes = bipartite_rows(d, c, COLD, decorated)
        for u, v in rows:
            cut = d*(u+v)-2*u*v
            z = n-u-v
            loss = cut+c*z
            if u+v <= n//16:
                assert (u, v) not in passes
            if u+v == n//16:
                assert 4*cut >= 75*(u+v)
                assert 252*cut-259*c*(u+v) >= 581*(u+v)
                comparisons['shell'] += 1
            gain = [(j*(2*v-d)+h*c, u, q[v]), (j*(2*u-d)+h*c, v, q[u])]
            energy_drop = sum(g*((d-ones)*float(p)-ones*float(1-p))
                              for g, ones, p in gain)/n
            signed_zeros = sum(g*(d-ones) for g, ones, _ in gain)
            assert abs(signed_zeros-(2*j*loss-(j*d+(2*j-h)*c)*z)) < 1.e-6
            if (u, v) not in passes and 2048*z <= 1025*n:
                assert energy_drop > 3*(d+c)/8
                comparisons['drift'] += 1
        steps = 4*n
        lower, error = dyadic_hit(rows, passes, steps)
        fair = sum(comb(d,u)*comb(d,v)*p for (u,v), p in lower.items())/(1 << n)
        assert F(999, 1000) < fair <= fair+error < 1
        print("NAE", decorated, "fair pass by 256 core updates",
              f"{float(fair):.12f}", "interval width", float(error))
        for seed in range(8):
            elapsed, observed, word = first_source_pass(
                n, edges, c, Random(seed), steps, decorated)
            packed = sum(bit << i for i, bit in enumerate(word))
            assert observed == source_profile(expanded_source(n, edges, c)[0], packed)[0]
            assert elapsed is not None and 32*observed < 3*s
            comparisons['draws'] += 1
    return dict(comparisons)


if __name__ == "__main__":
    print("source words, literal core odds, fair pad odds", *literal_controls())
    print("word-by-word first-passage intervals", full_word_check())
    print("64-site expander controls", expander_fixture())
