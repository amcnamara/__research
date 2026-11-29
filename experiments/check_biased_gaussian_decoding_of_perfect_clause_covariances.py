"""Check the optimal biased triangle, sign-balanced decoder controls and actual ordinary words."""

from fractions import Fraction as F
from itertools import combinations, product
from math import acos, exp, pi, sqrt
from random import Random

from cubic_imbalance_extremal_sources import covariance_chain, perfect_block_words
from gaussian_decoding_of_perfect_clause_covariances import (
    NORMAL, correlated_cdf, critical_bias_interval, gaussian_source_word, integrate, mixed_interval,
    optimal_triangle_error, small_bias_interval,
)
from signed_population_classes_on_robust_row_inputs import loss


def optimality_controls():
    points = derivative = 0
    for bias in (0.01, 0.05, 0.125, 0.25, 0.5, 0.8, 0.95):
        t = NORMAL.inv_cdf((1+bias)/2)
        grid = tuple(t*j/5 for j in range(-5, 6))
        cdf = [NORMAL.cdf(x) for x in grid]
        pairs = {(i, j): correlated_cdf(grid[i], grid[j]) for i in range(11) for j in range(i, 11)}
        best = optimal_triangle_error(bias)
        minima = set()
        for indices in product(range(11), repeat=3):
            actual = 1-sum(cdf[i] for i in indices)+sum(pairs[tuple(sorted(p))] for p in combinations(indices, 2))
            assert actual >= best-1e-12
            if abs(actual-best) < 1e-12:
                minima.add(tuple(sorted(indices)))
            points += 1
        assert minima == {(0, 5, 10)}
        delta = 0.00001
        slope = (optimal_triangle_error(bias+delta)-optimal_triangle_error(bias-delta))/(2*delta)
        assert abs(slope-(NORMAL.cdf(t/sqrt(8))-NORMAL.cdf(t/sqrt(2)))) < 1e-7
        def integrand(x):
            return 2*exp(-x*x/2)/sqrt(2*pi)*(NORMAL.cdf(x/sqrt(2))-NORMAL.cdf(x/sqrt(8)))
        direct = 1-3*acos(-1/3)/(2*pi)-integrate(integrand, 0, t, 512)
        assert abs(direct-best) < 5e-10
        derivative += 1
    enclosures = 0
    for j in range(126):
        bias = F(j, 1000)
        lo, hi = small_bias_interval(bias)
        assert float(lo)-1e-11 <= optimal_triangle_error(float(bias)) <= float(hi)+1e-11
        enclosures += 1
    roots = []
    for d in (F(61, 100), F(5, 8), F(2, 3), F(3, 4), F(1)):
        lo, hi = critical_bias_interval(d)
        if lo:
            assert mixed_interval(d, lo)[0] >= F(3, 32)
        assert mixed_interval(d, hi)[1] < F(3, 32)
        roots.append((str(d), float(lo), float(hi)))
    return points, derivative, enclosures, roots


def switch_controls():
    words = scores = 0
    types = (3, 4)
    rows, groups, bridges = covariance_chain(types, 2)
    all_words = list(perfect_block_words(types, groups, bridges))
    for sign_bits in product((0, 1), repeat=6):
        mask = {v: bit for part, bit in zip(groups[0]+groups[1], sign_bits) for v in part}
        switched = [tuple(-lit if mask.get(abs(lit), 0) else lit for lit in row) for row in rows]
        for old in all_words:
            w = {v: x^mask.get(v, 0) for v, x in old.items()}
            assert loss(switched, w) == 0
            words += 1
        for prefix in (0, 1):
            base = ((1, 1, 1), (0, 1, 0))
            # Constant site responses ignore the projected Gram entirely.
            bits = [tuple(x^s for x, s in zip(b, signs)) for b, signs in zip(base, (sign_bits[:3], sign_bits[3:]))]
            val = int(len(set(bits[0])) == 1), int(all(x == prefix for x in bits[1]))
            scores += val[0]+val[1]
    assert scores == 2*64*(F(1, 4)+F(1, 8))
    return words, scores


def printed_controls():
    rng = Random(9308)
    types = [3, 4, 4, 4, 4]*12
    rows, groups, bridges = covariance_chain(types, 3)
    m = len(rows)
    records = []
    for b in (0, .025, .125):
        totals = []
        for i in range(300):
            w = gaussian_source_word(types, groups, bridges, b, rng)
            parts = [(w[p[0]], w[q[0]], w[r[0]]) for p, q, r in groups]
            internal = sum((len(set(x)) == 1 if k == 3 else x == (0, 0, 0)) for k, x in zip(types, parts))
            actual = internal*27+loss(bridges, w)
            if i % 20 == 0:
                assert loss(rows, w) == actual
            totals.append(actual)
        expectation = (12*optimal_triangle_error(b)+48*(1-b)**3/8)*27
        mean = sum(totals)/len(totals)
        # A finite Gaussian sampling diagnostic; the inequalities in the note are analytic.
        assert expectation-20 <= mean <= expectation+len(bridges)+20
        records.append((b, m, round(mean, 3), sum(32*v < 3*m for v in totals)))
    return records


if __name__ == "__main__":
    print("Threshold triples, derivatives, rigorous enclosures and critical biases", optimality_controls())
    print("Gauged perfect-word controls and averaged constant-response failures", switch_controls())
    print("Actual finite source words as (bias, old rows, mean loss, passes out of 300)", printed_controls())
