"""All three-bit model sets, few-word soundness budgets, and passive decisions using literal endpoints."""

from fractions import Fraction as F
from collections import Counter
from itertools import product
from random import Random

from check_physical_gibbs_categories_in_the_endpoint_names import xor_options
from check_sound_difference_certificates_for_related_gibbs_queries import all_models, parity
from check_three_gibbs_levels_on_adjacent_sat_restrictions import CORNERS
from mask_only_estimates_for_sparse_physical_checks import digit_intervals
from passive_gibbs_comparisons_on_a_padded_sat_source import checksum, decide_sat, singleton_difference
from passive_reports_of_noisy_physical_witness_parities import coin
from physical_gibbs_categories_in_the_endpoint_names import (
    binary_endpoint_probes, freeze_signs, join_categories, read_endpoint_word,
)


def exact_statistics():
    tests = laws = collisions = 0
    rates = ((F(1, 10), F(7, 10)), (F(4, 5), F(1, 9)), (F(3, 8), F(3, 8)))
    for mask in range(1, 256):
        words = tuple(w for w in range(8) if mask >> w & 1)
        origin = words[0]
        span = {0}
        for w in words:
            span |= {x ^ w ^ origin for x in span}
        q = F(1, 2*len(span))
        for sign, b in product((1, 2), range(3)):
            target = [min(checksum((x,), w | 8, (sign,), b) for w in words) for x in range(16)]
            fallback = [checksum((x,), origin | 8, (sign,), b) for x in range(16)]
            high = max(b, (b+sign) % 3)
            assert F(target.count(high), 16) == q
            difference = response = baseline_error = 0
            for x, y in product(range(16), repeat=2):
                e, e0 = target[x] != target[y], fallback[x] != fallback[y]
                difference += e
                response += (2*e0-1)*e
                baseline_error += 1 if e0 else 2*e
            # Inactive shifts have zero error and zero signed statistic.
            assert F(difference, 512) == q*(1-q) and F(response, 512) == q*q
            assert 1-F(baseline_error, 1024) == F(7, 8)-q/2+q*q
            for s0, s1 in rates:
                avg = sum((2*(fallback[x] != fallback[y])-1)*(s1 if target[x] != target[y] else s0)
                          for x, y in product(range(16), repeat=2))/512
                assert avg == (s1-s0)*q*q
                laws += 1
            observed = Counter(zip(fallback, target))
            for low, upper in (((F(1), 0, 0), (0, F(1, 2), F(1, 2))),
                               ((F(1, 2), F(1, 3), F(1, 6)), (F(1, 7), F(2, 7), F(4, 7)))):
                total = F(0)
                for (a, x), count in observed.items():
                    for (c, y), other in observed.items():
                        px = upper if x == high else low
                        py = upper if y == high else low
                        mismatch = 1-sum(i*j for i, j in zip(px, py))
                        total += count*other*(2*(a != c)-1)*mismatch
                assert total/512 == q*q*sum((a-b)**2 for a, b in zip(low, upper))/2
                collisions += 1
            tests += 1
    return tests, laws, collisions


def small_cardinality():
    cases = 0
    for m in range(1, 7):
        # At an active shift the two pad restrictions and the two singleton labels are independent.
        bad_true = sum((not p or not q) and (x != y) for p, q in product(range(1 << m), repeat=2)
                       for x, y in product(range(2), repeat=2))
        frac = F(bad_true, 8*(1 << (2*m)))
        assert frac == (2*F(1, 1 << m)-F(1, 4**m))/4
        cases += 1
    return cases, (F(3, 16), F(7, 64))


def native_bank(decorated):
    opts = xor_options((1, 2, 3))
    body = freeze_signs(opts[0], (opts,), {1}, 2)
    family, _ = join_categories(body, body)
    cases = tuple(family.native(bits, decorated) for bits in ((0, 0), (0, 1), (1, 1)))
    probes = binary_endpoint_probes(family, decorated)
    native = cases[0]
    levels = tuple((a+b)/2 for a, b in digit_intervals(native.rows, len(native.invert), sum(native.invert)))
    return cases, probes, levels


def padded_words(clauses, variables, source):
    words = [source.fallback]
    first = source.free_sites[-1]+4
    for w in all_models(clauses, variables):
        def literal(v):
            return ((w >> (abs(v)-1)) & 1) == (v > 0)
        helpers = sum(int(literal(a) or literal(b)) << (first+j-1) for j, (a, b, _) in enumerate(clauses))
        active = w | (1 << variables) | helpers
        for pad in range(1 << len(source.free_sites)):
            word = active | (pad << (source.free_sites[0]-1))
            assert all(any(((word >> (abs(v)-1)) & 1) == (v > 0) for v in row) for row in source.clauses)
            words.append(word)
    return [w | (1 << source.variables) for w in words]


def actual_runs():
    yes = tuple(c for c in CORNERS if any((1 >> (abs(v)-1) & 1) == (v > 0) for v in c))
    yes += (yes[0],)
    runs = []
    for dec in (False, True):
        cases, probes, levels = native_bank(dec)
        for expected, original in ((False, CORNERS), (True, yes)):
            for mode in ('accuracy', 'bit', 'numbers'):
                stationary = mode != 'accuracy'
                rng = Random(3107+7*dec+3*expected+stationary)
                private = Random(5577+3*expected+dec)
                calls = 0
                def prepare(source):
                    words = padded_words(original, 3, source)
                    def read_pair(first, second, signs, b, a, t):
                        nonlocal calls
                        calls += 1
                        digits = []
                        for matrix in (first, second):
                            code = min(checksum(matrix, w, signs, b) for w in words)
                            word = read_endpoint_word(cases[code].row, probes)
                            digits.append(word.bit_count())
                        truth = digits[0] != digits[1]
                        if mode == 'numbers':
                            high = max(b, (b+signs[0]) % 3)
                            labels = [levels[private.choice((1, 2))] if digit == high else levels[0]
                                      for digit in digits]
                            return int(labels[0] != labels[1])
                        if stationary:
                            # Opposite orientation on the singleton, a constant-output law on the other source.
                            s0, s1 = (F(1, 4), F(1, 4)) if expected else (F(4, 5), F(1, 5))
                            return coin(private, s1 if truth else s0)
                        return int(truth) ^ coin(private, F(1, 32))
                    return read_pair
                width, margin = (1, F(1, 2)) if stationary else (2, F(1, 10))
                output = decide_sat(original, 3, width, prepare, margin, F(1, 5), rng, stationary=stationary)
                assert output == expected
                runs.append((dec, expected, mode, calls, output))
    return runs


if __name__ == '__main__':
    print('Model sets with signs/offset, exact nonsymmetric noisy laws', exact_statistics(), flush=True)
    print('Few-witness eligibility exhaustions and first exceptional masses', small_cardinality(), flush=True)
    print('Singleton difference densities', [singleton_difference(d) for d in (1, 2, 5)], flush=True)
    print('Passive decisions on both complete printers', actual_runs(), flush=True)
