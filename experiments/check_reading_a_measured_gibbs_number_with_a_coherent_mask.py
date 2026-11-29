"""Reconstruct traced-work densities from literal amplitudes and recover from classical numbers."""

from fractions import Fraction as F
from itertools import product
from math import comb
from random import Random

import coherent_slices_of_passive_physical_gibbs_reports as receiver
import passive_reports_of_noisy_physical_witness_parities as measured
from check_coherent_slices_of_passive_physical_gibbs_reports import dot, laws
from check_matching_energy_queries_on_sibling_restrictions import sat, satisfies
from check_passive_reports_of_noisy_physical_witness_parities import fixture
from check_three_gibbs_levels_on_adjacent_sat_restrictions import CORNERS
from equality_of_recoded_physical_measurement_replies import recoded_predicates


def gram_entries():
    entries = fibers = controls = 0
    for m in (2, 4, 8):
        for weights in laws(m):
            c, a = receiver.slice_moments(weights)
            gamma = (m*a-1)/(m-1)
            probs = [weights[e.bit_count()] / comb(m, e.bit_count()) for e in range(1 << m)]
            # Orthogonal fibers, coherent phases in each fiber and a convex mixture of work records.
            partitions = [
                [(F(1), tuple(0 for _ in range(m)), 0)],
                [(F(1), tuple(range(m)), 0)],
                [(F(1), tuple(z % 2 for z in range(m)), m-1)],
                [(F(1), tuple(int(z >= m-1) for z in range(m)), 1)],
                [(F(2, 3), tuple(z % 2 for z in range(m)), 0),
                 (F(1, 3), tuple(z % 3 for z in range(m)), m-1)],
            ]
            for environment in partitions:
                for x, y in product(range(m), repeat=2):
                    overlap = sum(prior*(colors[x] == colors[y])*(-1)**dot(x ^ y, phase)
                                  for prior, colors, phase in environment)
                    for b, left, right in product((0, 1), repeat=3):
                        value = sum(probability * (-1)**(left*(b ^ (e >> x & 1)) + right*(b ^ (e >> y & 1)))
                                    for e, probability in enumerate(probs))
                        actual = overlap*value / (2*m)
                        if left and right:
                            target = (gamma*overlap+(1-gamma)*(x == y))/(2*m)
                        elif left or right:
                            target = (-1)**b * c*overlap/(2*m)
                        else:
                            target = overlap/(2*m)
                        assert actual == target
                        entries += 1
                if len(environment) == 1:
                    colors = environment[0][1]
                    sizes = [colors.count(s) for s in set(colors)]
                    largest = max(sizes)
                    top = gamma+(1-gamma)/largest
                    assert c*c <= top <= 1
                    for size in sizes:
                        local = gamma+(1-gamma)/size
                        assert local >= top
                        assert c*c/top >= c*c/local
                        fibers += 1
        for strength in (F(0), F(1, 17), F(1, 2), F(1)):
            top = 1+strength*(m-1)
            c = F(1, 2)
            expected = c*c+(1-c*c)/top
            expected_uniform = (1+(m-1)*strength*c*c)/(1+(m-1)*strength)
            assert expected == expected_uniform
            controls += 1
    return entries, fibers, controls


def projected_blocks(m, v, b, weights):
    """Keep both orientations and sum their post-measurement unnormalized pure densities."""
    dim = 2*m
    buckets = [[[0]*dim for _ in range(dim)] for _ in range(m+1)]
    for mask in range(1 << m):
        values = [b ^ dot(z, v) ^ (mask >> z & 1) for z in range(m)]
        bucket = buckets[mask.bit_count()]
        for number in (0, 1):
            support = [z for z, bit in enumerate(values) if bit == number]
            vector = [sum((-1)**(dot(d, z) ^ (r*(number ^ dot(v, z)))) for z in support)
                      for d, r in product(range(m), (0, 1))]
            for j in range(dim):
                for l in range(dim):
                    bucket[j][l] += vector[j]*vector[l]
    shares = [w/(2*m*m*comb(m, j)) for j, w in enumerate(weights)]
    return [[sum(buckets[w][j][l]*shares[w] for w in range(m+1))
             for l in range(dim)] for j in range(dim)]


def classical_number_densities():
    entries = filters = 0
    for m in (2, 4, 8):
        slopes = tuple(range(m)) if m < 8 else (0, 3, 7)
        for weights in laws(m):
            c, a = receiver.slice_moments(weights)
            nu = (1-a)/(m-1)
            for v, b in product(slopes, (0, 1)):
                matrix = projected_blocks(m, v, b, weights)
                for j, l in product(range(2*m), repeat=2):
                    d, r = divmod(j, 2)
                    other, t = divmod(l, 2)
                    expected = F(0)
                    if d == other:
                        if v and d in (0, v):
                            if r == t:
                                expected = (a if r ^ (d == v) else 1+nu)/4
                            else:
                                expected = (-1)**b*c/4
                        elif not v and d == 0:
                            expected = (1+a)/4 if r == t else (-1)**b*c/2
                        elif r == t:
                            expected = nu/4
                    assert matrix[j][l] == expected
                    entries += 1
                assert sum(matrix[j][j] for j in range(2*m)) == 1
                f = receiver.dyadic_root(a/(1+nu), 11) if v else F(1)
                accepted = [F(0), F(0)]
                for mask in range(1 << m):
                    prior = weights[mask.bit_count()] / comb(m, mask.bit_count())
                    values = [b ^ dot(z, v) ^ (mask >> z & 1) for z in range(m)]
                    for number in (0, 1):
                        support = tuple(i for i, x in enumerate(values) if x == number)
                        if not support:
                            continue
                        hits = receiver.measured_orientation_masses(m, support, number, v, f)
                        assert min(hits) >= 0 and sum(hits) <= 1
                        for out in (0, 1):
                            accepted[out] += prior*F(len(support), m)*hits[out]
                        filters += 1
                conclusive = ((1+nu)*f*f+a)/2 if v else (1+a)/2
                assert sum(accepted) == conclusive
                assert accepted[b]-accepted[b ^ 1] == c*f
    return entries, filters


def complementary_measurement():
    atoms = 0
    for m in (1, 2, 4, 8):
        for table in range(1 << m):
            for number, z, j in product((0, 1), range(m), (0, 1)):
                selected = number == ((table >> z & 1) ^ j)
                restored_label = j ^ number
                assert selected == (restored_label == (table >> z & 1))
                atoms += 1
    return atoms


def physical_measured_words():
    hosts = [fixture(False), fixture(True)]
    splits = restored = verified = draws = 0
    for word in range(8):
        bits = tuple(word >> i & 1 for i in range(3))
        formula = tuple(clause for clause in CORNERS if satisfies((clause,), bits))
        truth = {}
        for mask, r, b in product(range(16), (1, 2), range(3)):
            pair = recoded_predicates(formula, 3, (mask,), (r,), b)
            truth[mask, r, b] = tuple(int(not sat(system)) for system in pair)
        sat.cache_clear()
        for ph, (_, levels, lookup) in enumerate(hosts):
            rng = Random(115171+ph+13*word)
            def numerical(mask, r, b, e):
                good = levels[lookup[truth[mask, r, b]]]
                raw = measured.observed_bit(levels, r, b, good)
                reported = measured.numeral(levels, r, b, raw ^ e)
                return measured.observed_bit(levels, r, b, reported)
            for s, r, b in product(range(4), (1, 2), range(3)):
                names = [truth[(s << 1) | (z & 1) | ((z >> 1) << 3), r, b] for z in range(4)]
                assert len(set(names)) == 2 and all(names.count(v) == 2 for v in set(names))
                for x, y in product(range(4), repeat=2):
                    assert (names[x] == names[y]) == (dot(x ^ y, 2 | (word & 1)) == 0)
                    splits += 1
            for s, bad, d, r, b in product(range(2), range(4), (0, 1), (1, 2), range(3)):
                for z in range(4):
                    selected = [j for j in (0, 1) if numerical((s << 2)|z|(j << 3), r, b, z == bad) == d]
                    base = numerical((s << 2)|z, r, b, z == bad)
                    assert selected == [base ^ d]
                    restored += 1
            # The consumer sees a sampled numeral and its conditional mask on one old and one affine coordinate.
            a = F(7, 16)
            f = receiver.dyadic_root(a/(1+(1-a)/3), 16)
            def record():
                nonlocal draws
                draws += 1
                s, r, b = rng.getrandbits(2), 1+rng.randrange(2), rng.randrange(3)
                table = [numerical((s << 1)|(z & 1)|((z >> 1) << 3), r, b,
                                   int(rng.getrandbits(2) == 0)) for z in range(4)]
                number, fiber = receiver.read_number(table, rng)
                return s, number, fiber
            def slope():
                _, _, fiber = record()
                candidate = receiver.sample_mask_slope(4, fiber, rng)
                return candidate if candidate & 2 else None
            def equation(candidate):
                s, number, fiber = record()
                p0, p1 = receiver.measured_orientation_masses(4, fiber, number, candidate, f)
                if not measured.coin(rng, p0+p1):
                    return None
                return s, measured.coin(rng, p1/(p0+p1))
            # The known affine digit occupies position one in the receiver's dual coordinates.
            def unpad(x):
                return (x & 1) | ((x >> 2) << 1)
            def verify(x):
                return bool(x & 2) and satisfies(formula, tuple(unpad(x) >> j & 1 for j in range(3)))
            found = receiver.recover_word(4, 2, slope, equation, verify, rounds=512, draws_per_round=96)
            assert found is not None and unpad(found) == word
            verified += 1
    return [host[0] for host in hosts], splits, restored, verified, draws


if __name__ == '__main__':
    print('Discarded-work density entries, eigenspace positivity and partial dephasing checks', gram_entries(),
          flush=True)
    print('Measured-number density entries and literal filtered measurements', classical_number_densities(),
          flush=True)
    print('Restored affine-mask amplitudes', complementary_measurement(), flush=True)
    print('Printed rows, predicate-copy overlaps, restored endpoints, verified words and measured records',
          physical_measured_words(), flush=True)

