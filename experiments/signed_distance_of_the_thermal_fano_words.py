"""Exact cutoff checks and outward thermal bounds for the stitched seven-bit source."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import permutations, product

from parity_scores_at_five_row_junctions import COLD, thermal_table
from perfect_fano_winding import integer_weights
from stitched_fano_source_transfer import Directed, fano_source
from two_literal_priorities_on_ordinary_covers import priority_pairs


WORDS = range(128)
REPETITIONS = 1024


def true_count(word, row):
    return sum(((word >> (abs(v)-1)) & 1) ^ (v < 0) for v in row)


def cutoff_sets(scopes):
    seen = set()
    cutoffs = []
    for order in permutations(range(1, 8)):
        pairs = tuple(sorted(sum(1 << (v-1) for v in pair)
                             for pair in priority_pairs(scopes, order)))
        if pairs in seen:
            continue
        seen.add(pairs)
        scores = [sum(x & pair != pair for pair in pairs) for x in WORDS]
        for level in sorted(set(scores)):
            mask = sum(1 << x for x in WORDS if scores[x] <= level)
            cutoffs.append((mask, mask.bit_count()))
    assert len(seen) == 357 and len(cutoffs) == 2835
    return cutoffs


def distances(target):
    return [min((x ^ y).bit_count() for y in target) for x in WORDS]


def least_mean(values, cutoffs):
    # A bitwise intersection counts the mass in each integer-valued upper level.
    origin = min(values)
    layers = [sum(1 << x for x in WORDS if values[x] >= level)
              for level in range(origin+1, max(values)+1)]
    best_sum, best_size = max(values), 1
    tight_sizes = Counter()
    for mask, size in cutoffs:
        total = origin*size + sum((mask & layer).bit_count() for layer in layers)
        if total*best_size < best_sum*size:
            best_sum, best_size = total, size
            tight_sizes.clear()
        if total*best_size == best_sum*size:
            tight_sizes[size] += 1
    return Fraction(best_sum, best_size), tight_sizes


def check_geometry(rows, cutoffs):
    losses = [sum(not true_count(x, row) for row in rows) for x in WORDS]
    assert Counter(losses) == {0: 8, 11: 21, 12: 7, 15: 35, 18: 28, 20: 21, 21: 1, 33: 7}
    exact_shells = [Fraction(s) for s in ('21/16', '15/32', '1/16', '1/16',
                                          '1/62', '1/62', '0', '0')]
    for level, expected in zip(sorted(set(losses)), exact_shells):
        accepted = [x for x in WORDS if losses[x] <= level]
        assert least_mean(distances(accepted), cutoffs)[0] == expected

    perfect = {x for x in WORDS if losses[x] == 0}
    nonzero = perfect - {0}
    # Every entry is (loss, Hamming weight): expected minimum after one addition.
    additions = {(11, 5): '1', (12, 6): '1/2', (15, 1): '21/16', (15, 3): '19/16',
                 (18, 4): '5/4', (20, 2): '21/16', (21, 7): '1/2', (33, 3): '5/4',
                 (0, 0): '21/16'}
    tests = 0
    for base in (perfect, nonzero):
        for x in set(WORDS) - base:
            expected = Fraction(additions[losses[x], x.bit_count()])
            assert least_mean(distances(base | {x}), cutoffs)[0] == expected
            tests += 1

    d = distances(nonzero)
    triples = [min(3*d[x], 3*x.bit_count()-2) for x in WORDS]
    assert {triples[x] for x in nonzero} == {0} and triples[0] == -2
    assert all(abs(triples[x] - triples[x ^ (1 << j)]) <= 3
               for x in WORDS for j in range(7))
    mean, tight = least_mean(triples, cutoffs)
    assert mean/3 == Fraction(21, 16) and tight == {32: 84, 128: 357}

    # Any 1-Lipschitz f vanishing on the seven words and f(0)=a satisfies
    # f(x) <= min(d(x), a+|x|). This ceiling's uniform sum on [-1,0] is
    # affine, since its two pieces could meet only at an integer a.
    assert sum(min(d[x], x.bit_count()-1) for x in WORDS) == 156
    assert sum(min(d[x], x.bit_count()) for x in WORDS) == 192
    assert Fraction(21, 16)*128 == 192 - Fraction(2, 3)*36
    assert sum(triples) == 504
    return triples, tests


def smaller(left, right):
    """Strict comparison of nonnegative integer-mantissa dyadics."""
    a, p = left
    b, q = right
    if a == 0 or b == 0:
        return a < b
    height = a.bit_length()+p - b.bit_length()-q
    if height:
        return height < 0
    shift = min(p, q)
    return a << (p-shift) < b << (q-shift)


def thermal_ranges(rows, triples, decorated):
    table = integer_weights(thermal_table(decorated, COLD))
    port = rows[-1][-1]
    assert len(rows) == 126 and port == -3
    # For m>=2 an incoming row depends only on its two other true-literal
    # count and x's local port. The outgoing row reads the next raw port.
    cases = list(product(range(3), range(2))) + [None]
    counts = [[true_count(x, row) for row in rows] for x in WORDS]

    def interval_side(ar, boundary):
        @cache
        def power(j, count):
            return ar.power(table[j], count)

        weights = []
        for x, local in enumerate(counts):
            histogram = [REPETITIONS * local.count(j) for j in range(4)]
            if boundary is not None:
                incoming, outgoing = boundary
                port_truth = true_count(x, (port,))
                histogram[local[-1]] -= 1
                histogram[local[-1]-port_truth + (outgoing ^ (port < 0))] += 1
                histogram[incoming + port_truth] += 1
            weight = (1, 0)
            for j, count in enumerate(histogram):
                weight = ar.times(weight, power(j, count))
            weights.append(weight)
        # Only zero has negative weight in three times the signed witness.
        negative = ar.times(weights[0], (2, 0))
        positive = ar.total(ar.times(value, (w, 0)) for value, w in zip(weights, triples) if w > 0)
        return negative, positive, ar.total(weights)

    dyadic_exponents = []
    for boundary in cases:
        low = Directed(80, False)
        high = Directed(80, True)
        n_lo, p_lo, z_lo = interval_side(low, boundary)
        n_hi, p_hi, z_hi = interval_side(high, boundary)
        assert smaller(p_hi, n_lo)
        # Certify 2^-s < -E[w] < 2^(1-s) without subtracting nearly equal bounds.
        approx = z_hi[0].bit_length()+z_hi[1] - n_lo[0].bit_length()-n_lo[1]
        for s in range(approx-2, approx+6):
            lower_test = high.total([p_hi, high.times((3, -s), z_hi)])
            upper_test = low.total([p_lo, low.times((3, 1-s), z_lo)])
            if smaller(lower_test, n_lo) and smaller(n_hi, upper_test):
                dyadic_exponents.append(s)
                break
        else:
            raise AssertionError("no strict dyadic interval found for the conditional mean")
    return dyadic_exponents


def main():
    scopes, rows = fano_source()
    cutoffs = cutoff_sets(scopes)
    triples, additions = check_geometry(rows, cutoffs)
    for decorated in (False, True):
        exponents = thermal_ranges(rows, triples, decorated)
        print("decorated" if decorated else "bare", "negative conditional mean exponents", exponents)
    print(len(cutoffs), "cutoffs, 8 cumulative loss shells,", additions,
          "single-word additions, 896 Lipschitz edges, 441 tight cutoff entries, 14 thermal intervals")


if __name__ == "__main__":
    main()
