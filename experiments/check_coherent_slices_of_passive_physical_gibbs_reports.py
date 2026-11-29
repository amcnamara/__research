"""Compare actual numerical slice records, exact density matrices and receiver tradeoffs."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb
from random import Random

import coherent_slices_of_passive_physical_gibbs_reports as receiver
import passive_reports_of_noisy_physical_witness_parities as measured
from check_matching_energy_queries_on_sibling_restrictions import sat, satisfies
from check_passive_reports_of_noisy_physical_witness_parities import fixture
from check_three_gibbs_levels_on_adjacent_sat_restrictions import CORNERS
from equality_of_recoded_physical_measurement_replies import recoded_predicates


def dot(x, y):
    return (x & y).bit_count() % 2


def laws(size):
    p = F(1, 4)
    iid = tuple(comb(size, w) * p**w * (1-p)**(size-w) for w in range(size+1))
    fixed = tuple(F(w == size//4) for w in range(size+1))
    common = tuple(1-p if w == 0 else (p if w == size else F(0)) for w in range(size+1))
    mixed = tuple((q + 2*r)/3 for q, r in zip(iid, fixed))
    return iid, fixed, common, mixed


def literal_weight_matrices(size, slope, orientation):
    """Sum outer products before averaging, using direct Walsh sums of full graph states."""
    dim = size + 1
    buckets = [[[0]*dim for _ in range(dim)] for _ in range(size+1)]
    for mask in range(1 << size):
        bits = [orientation ^ dot(slope, z) ^ (mask >> z & 1) for z in range(size)]
        fourier = [sum((-1)**(label ^ dot(d, z)) for z, label in enumerate(bits))
                   for d in range(size)]
        assert receiver.hadamard_sums(bits) == fourier and sum(x*x for x in fourier) == size**2
        vector = [size, *fourier]
        bucket = buckets[mask.bit_count()]
        for j, x in enumerate(vector):
            for l, y in enumerate(vector):
                bucket[j][l] += x*y
    return buckets


def density_and_simulation():
    entries = full = determinants = 0
    for m in (1, 2, 4, 8):
        for slope, b in product(range(m), (0, 1)):
            buckets = literal_weight_matrices(m, slope, b)
            for weights in laws(m):
                c, a = receiver.slice_moments(weights)
                assert 0 < c <= 1 and c*c <= a <= 1
                shares = [weight / (2*m*m*comb(m, w)) for w, weight in enumerate(weights)]
                trace = 0
                for j, l in product(range(m+1), repeat=2):
                    actual = sum(buckets[w][j][l]*share for w, share in enumerate(shares))
                    if j == l:
                        if j == 0:
                            expected = F(1, 2)
                        elif j == slope+1:
                            expected = a/2
                        else:
                            expected = (1-a)/(2*(m-1))
                        trace += actual
                    elif {j, l} == {0, slope+1}:
                        # Sampling the BSC changes a pure off-diagonal sqrt(a)/2 by c/sqrt(a).
                        expected = (-1)**b * c/2
                        assert 4*actual*actual == a*(c*c/a)
                    else:
                        expected = 0
                    assert actual == expected
                    entries += 1
                assert trace == 1
                # Replacing the input BSC by a noisier one makes its inverse signal block indefinite.
                for factor in (F(15, 16), F(7, 8), F(1, 2)):
                    attempted_bias_sq = (c*c/a)*factor**2
                    assert a - c*c/attempted_bias_sq < 0
                    determinants += 1
                full += 1
    return full, entries, determinants


def tradeoff_and_density_filters():
    effects = attaining = literal = 0
    grid = [F(j, 8) for j in range(9)]
    for m in (1, 2, 4, 8):
        for weights in laws(m):
            c, a = receiver.slice_moments(weights)
            def bias_bound_squared(y):
                if y <= a:
                    return (c*y)**2/a
                if 2*y <= 1+a:
                    return c*c*(2*y-a)
                return c*c
            for x, z, residual in product(grid, grid, (F(0), F(1, 4), F(1))):
                y = (x+a*z+(1-a)*residual)/2
                assert c*c*x*z <= bias_bound_squared(y)
                effects += 1
            for t in grid:
                for x, z, residual in ((a*t, t, 0), (a+(1-a)*t, 1, 0), (1, 1, t)):
                    y = (x+a*z+(1-a)*residual)/2
                    assert c*c*x*z == bias_bound_squared(y)
                    attaining += 1
            for precision in (3, 7, 15, 31):
                f = receiver.dyadic_root(a, precision)
                assert f*f <= a < (f+F(1, 1 << precision))**2
                for b in (0, 1):
                    accepted = [F(0), F(0)]
                    for mask in range(1 << m):
                        w = mask.bit_count()
                        mass = weights[w]/comb(m, w)
                        bits = [b ^ dot(z, m-1) ^ (mask >> z & 1) for z in range(m)]
                        hits = receiver.orientation_masses(bits, m-1, f)
                        assert sum(hits) <= 1 and min(hits) >= 0
                        for i in (0, 1):
                            accepted[i] += mass*hits[i]
                        literal += 1
                    assert sum(accepted) == (f*f+a)/2 and accepted[b]-accepted[b ^ 1] == c*f
    return effects, attaining, literal


def physical_readout():
    hosts = [fixture(False), fixture(True)]
    numerical = profiles = verified = total_draws = 0
    for word in range(8):
        bits = tuple(word >> j & 1 for j in range(3))
        formula = tuple(clause for clause in CORNERS if satisfies((clause,), bits))
        assert [v for v in product((0, 1), repeat=3) if satisfies(formula, v)] == [bits]
        tables = [{}, {}]
        for row, r, b in product(range(16), (1, 2), range(3)):
            nested = recoded_predicates(formula, 3, (row,), (r,), b)
            choices = tuple(int(not sat(instance)) for instance in nested)
            for host, table in zip(hosts, tables):
                _, levels, lookup = host
                actual = levels[lookup[choices]]
                decoded = measured.observed_bit(levels, r, b, actual)
                assert decoded == dot(row, word | 8)
                table[row, r, b] = (actual, measured.numeral(levels, r, b, decoded ^ 1))
                for e, value in enumerate(table[row, r, b]):
                    assert measured.observed_bit(levels, r, b, value) == decoded ^ e
                    numerical += 1
        sat.cache_clear()
        for printer, (host, table) in enumerate(zip(hosts, tables)):
            _, levels, _ = host
            rng = Random(92317+word*23+printer)
            def table_bits(s, affine, r, b, bad):
                return [measured.observed_bit(levels, r, b, table[z | s << 2 | affine << 3, r, b][z == bad]) ^ affine
                        for z in range(4)]
            for s, affine, r, b, bad in product(range(2), range(2), (1, 2), range(3), range(4)):
                observed = table_bits(s, affine, r, b, bad)
                hits = receiver.orientation_masses(observed, word & 3, F(1, 2))
                expected = dot(s, word >> 2)
                assert hits[expected] == F(1, 4) and hits[expected ^ 1] == 0
                profiles += 1
            def record():
                nonlocal total_draws
                total_draws += 1
                s = rng.getrandbits(1)
                return s, table_bits(s, rng.getrandbits(1), 1+rng.randrange(2), rng.randrange(3), rng.randrange(4))
            def read_slope():
                return receiver.sample_slope_measurement(record()[1], rng)
            def read_equation(slope):
                s, labels = record()
                observed = receiver.sample_orientation_measurement(labels, slope, F(1, 2), rng)
                return None if observed is None else (s, observed)
            found = receiver.recover_word(3, 2, read_slope, read_equation,
                                          lambda x: satisfies(formula, tuple(x >> j & 1 for j in range(3))),
                                          rounds=256, draws_per_round=80)
            assert found == word
            verified += 1
    return [host[0] for host in hosts], numerical, profiles, verified, total_draws


def independent_large_control():
    n, k, trials = 25, 7, 8
    h, m = n-k, 1 << k
    c, a = receiver.slice_moments(laws(m)[0])
    f = receiver.dyadic_root(a, 14)
    clean_error = F(1, 2)-c*f/(f*f+a)
    assert (h+4)*clean_error < F(1, 7)
    used = Counter()
    for trial in range(trials):
        rng = Random(391013+trial)
        word = rng.getrandbits(n)
        verify_bits = tuple(word >> j & 1 for j in range(n))
        # Four proper ternary clauses enforce each literal with two cyclically distinct companions.
        clauses = tuple(((1 if verify_bits[j] else -1)*(j+1), s*(1+(j+1) % n), t*(1+(j+2) % n))
                        for j, s, t in product(range(n), (-1, 1), (-1, 1)))
        def record():
            s = rng.getrandbits(h)
            errors = rng.getrandbits(m) & rng.getrandbits(m)
            labels = [dot(s, word >> k) ^ dot(z, word & (m-1)) ^ (errors >> z & 1) for z in range(m)]
            return s, labels
        def read_slope():
            used['phase'] += 1
            return receiver.sample_slope_measurement(record()[1], rng)
        def read_equation(slope):
            used['equation'] += 1
            s, labels = record()
            y = receiver.sample_orientation_measurement(labels, slope, f, rng)
            return None if y is None else (s, y)
        def verify(x):
            return satisfies(clauses, tuple(x >> j & 1 for j in range(n)))
        assert receiver.recover_word(n, k, read_slope, read_equation, verify,
                                     rounds=256, draws_per_round=16*(h+4)) == word
    return trials, n, k, dict(used)


if __name__ == '__main__':
    print('Full density tables, exact matrix entries and inverse-noise determinant checks',
          density_and_simulation(), flush=True)
    print('Feasible measurement bounds, optimal effects and literal noisy filter cases',
          tradeoff_and_density_filters(), flush=True)
    print('Indexed native row counts, numerical labels, perfect filtered profiles, verified words and records',
          physical_readout(), flush=True)
    print('Independent-flip named witness trials, old bits, coherent mask bits and records',
          independent_large_control(), flush=True)

