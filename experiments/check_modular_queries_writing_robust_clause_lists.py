"""Exact resampling couplings, modular input codes, parity fibers and thermal output controls."""

from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import comb, lcm
from random import Random

from arithmetic_routing_and_numbered_native_rows import IndexedNativePrint
from check_coded_inputs_for_the_physical_gap import proper_loss, xor_packet
from coded_inputs_for_the_physical_gap import connected_header
from modular_queries_writing_robust_clause_lists import (
    centered_parity_polynomial, compact_modular_forms, evaluate_masked_parity, inner_functionals,
)


def zero_fiber_limit(p, rank):
    columns = list(product(range(p), repeat=rank))
    zero = (0,) * rank

    @lru_cache(None)
    def extend(start, states):
        support = set(states)
        best = 0
        for i in range(start, len(columns)):
            column = columns[i]
            image = support | {(tuple((a + b) % p for a, b in zip(value, column)), odd ^ 1)
                               for value, odd in support}
            if (zero, 1) not in image:
                # A nonzero odd-order column cannot preserve a safe state set.
                assert image != support
                best = max(best, 1 + extend(i, tuple(sorted(image))))
        return best

    maximum = extend(0, ((zero, 0),))
    assert maximum == 2 * (p - 1) * rank
    return maximum, extend.cache_info().currsize


def compact_codes():
    checks = []
    for p, n in product((2, 3, 5), (3, 5, 9)):
        forms = list(compact_modular_forms(p, n))
        words = []
        for bits in product((0, 1), repeat=n):
            symbols = [sum(a * b for a, b in zip(row, bits)) % p for row in forms]
            words.append(sum(1 << (p * i + s) for i, s in enumerate(symbols)))
        least = min((x ^ y).bit_count() for x, y in combinations(words, 2))
        assert 4 * least >= len(forms)  # Relative one-hot distance at least 1/(4p).
        checks.append((p, n, len(forms), least, comb(len(words), 2)))
    # Force the greedy branch separately; small symbols otherwise use all rows.
    elements = list(product(range(3), repeat=5))
    rows = inner_functionals(elements, 3)
    assert len(rows) == 192 < len(elements)
    zero_counts = [sum(sum(a * b for a, b in zip(v, r)) % 3 == 0 for r in rows)
                   for v in elements[1:]]
    assert 4 * max(zero_counts) <= 3 * len(rows)
    return checks, (len(rows), max(zero_counts))


def transcript(x, n, modulus, depth):
    bits = [(x >> i) & 1 for i in range(n)]
    replies = []
    for j in range(depth):
        phase = sum(replies) + j
        value = sum((i + 1 + phase) * v for i, v in enumerate(bits))
        value += sum((2 * i + phase + 1) * bits[i] * bits[(i + 1 + phase) % n]
                     for i in range(n))
        replies.append(value % modulus)
    return tuple(replies)


def raw_row(x, answers, row, n):
    first = (3 * row + sum(answers)) % n
    a = (x >> first) & 1
    second = (first + 1 + a) % n
    b = (x >> second) & 1
    return (answers, a, b), (1 << first) | (1 << second)


def pair_buckets(left, right, units_left, units_right):
    """Ship as much common mass as possible inside this one transcript bucket."""
    left, right = list(left), list(right)
    i = j = 0
    pairs = []
    while i < len(left) and j < len(right):
        x, y = left[i], right[j]
        mass = min(units_left[x], units_right[y])
        if mass:
            pairs.append((x, y, mass))
            units_left[x] -= mass
            units_right[y] -= mass
        if not units_left[x]:
            i += 1
        if not units_right[y]:
            j += 1
    return pairs


def coupling_test(n, modulus, target, size, depth):
    full = (1 << n) - 1
    sides = [[x for x in range(1 << n) if x.bit_count() % target == r] for r in (0, 1)]
    transcripts = {x: transcript(x, n, modulus, depth) for side in sides for x in side}
    rows = {x: [raw_row(x, t, i, n) for i in range(n)] for x, t in transcripts.items()}
    scale = lcm(*(len(side) for side in sides))
    tests = matches = unmatched = local_hits = different = 0
    for chosen in combinations(range(n), size):
        hidden = sum(1 << i for i in chosen)
        buckets = []
        for side in sides:
            current = defaultdict(list)
            for x in side:
                current[x & (full ^ hidden), transcripts[x]].append(x)
            buckets.append(current)
        units = [{x: scale // len(side) for x in side} for side in sides]
        inside = []
        for key in buckets[0].keys() & buckets[1].keys():
            inside.extend(pair_buckets(buckets[0][key], buckets[1][key], *units))
        common = sum(w for _, _, w in inside)
        expected = sum(min(len(group) * scale // len(sides[0]),
                           len(buckets[1].get(key, ())) * scale // len(sides[1]))
                       for key, group in buckets[0].items())
        assert common == expected
        outside = pair_buckets(*sides, *units)
        assert all(not any(v.values()) for v in units)
        assert sum(w for _, _, w in outside) + common == scale
        for same, pairs in ((True, inside), (False, outside)):
            for x, y, w in pairs:
                assert ((x & ~hidden, transcripts[x]) == (y & ~hidden, transcripts[y])) == same
                for (first, path), (other, _) in zip(rows[x], rows[y]):
                    if same and not hidden & path:
                        assert first == other
                    local_hits += w * bool(hidden & path)
                    different += w * (first != other)
                tests += 1
        matches += common
        unmatched += scale - common
    # Uniform hidden set with uniform first input has the exact two-read hit rate.
    total = (matches + unmatched) * n
    hit_probability = 1 - F(comb(n-2, size), comb(n, size))
    assert F(local_hits, total) == hit_probability <= F(2 * size, n)
    assert different <= local_hits + n * unmatched
    return tests, F(unmatched, unmatched + matches), F(different, total)


def window_tests():
    rng = Random(29115)
    results = []
    for p, n in ((3, 64), (3, 1600), (5, 1024), (7, 1024)):
        period, coefficients = centered_parity_polynomial(p, n)
        start = (n - period + 1) // 2
        bad = 0
        for weight in range(n + 1):
            residue = weight % period
            value = sum(c * comb(residue, i) for i, c in enumerate(coefficients)) % p
            assert value == (start + (weight - start) % period) % 2
            if weight % 2 != value:
                bad += comb(n, weight)
        assert 0 < 4 * bad < 1 << n
        for _ in range(12):
            word = [rng.getrandbits(1) for _ in range(n)]
            mask = [rng.getrandbits(1) for _ in range(n)]
            weight = sum(a ^ b for a, b in zip(word, mask))
            expected = (start + (weight - start) % period + sum(mask)) % 2
            assert evaluate_masked_parity(p, word, mask, coefficients) == expected
        results.append((p, n, period, len(coefficients)-1, float(F(bad, 1 << n))))
    return results


def degree_controls():
    words = 0
    for n in range(1, 11):
        left = (1 << (n // 2)) - 1
        for x in range(1 << n):
            difference = (-1) ** (x & left).bit_count() - (-1) ** (x & ~left).bit_count()
            for p in (3, 5, 7):
                assert (difference % p == 0) == (x.bit_count() % 2 == 0)
                words += 1

    n = 9
    transcripts = []
    for x in range(1 << n):
        v = [(x >> i) & 1 for i in range(n)]
        first = sum((i + 1) * b for i, b in enumerate(v)) % 3
        second = sum(v[i] * v[(i + first + 1) % n] for i in range(n)) % 3
        transcripts.append(3 * first + second)
    largest = 0
    for event in range(1 << 9):
        coefficients = [(event >> t) & 1 for t in transcripts]
        for i in range(n):
            for mask in range(1 << n):
                if mask & (1 << i):
                    coefficients[mask] = (coefficients[mask] - coefficients[mask ^ (1 << i)]) % 3
        degree = max((mask.bit_count() for mask, c in enumerate(coefficients) if c), default=0)
        assert degree <= (3 - 1) * (1 + 2)
        largest = max(largest, degree)
    assert largest == 6
    return words, 1 << 9, largest


def physical_pair():
    header = connected_header((1, 2, 3))
    body = xor_packet(64)
    out = []
    for flag in (False, True):
        tables = []
        for option in (0, 1):
            source = header + body[0] + body[option]
            loss = min(proper_loss(source, word) for word in range(32))
            assert loss == 64 * option
            table = IndexedNativePrint(source, flag)
            base = 4 * len(table.invert)
            threshold = (base + F(3 * len(source), 32)) / table.rows
            optimum = F(base + 2 * loss, table.rows)
            if option:
                assert optimum > threshold + F(1, 2**26)
            else:
                assert optimum + F(1, 2**27) < threshold - F(1, 2**26)
            tables.append(table)
        assert tables[0].rows == tables[1].rows and tables[0].removed == tables[1].removed
        # The first signed corner of crossing group 120 reads this gate's type.
        changed = 0
        for gate, flags in enumerate(zip(tables[0].invert, tables[1].invert, strict=True)):
            index = (124 * gate + 120) * 16 * table.block_size
            signs = tuple(candidate.row(index)[2] > 0 for candidate in tables)
            assert (signs[0] != signs[1]) == (flags[0] != flags[1])
            changed += signs[0] != signs[1]
        assert changed > 0
        out.append((table.rows, len(table.invert), changed))
    return out


if __name__ == "__main__":
    print("Sharp zero-fiber maxima and states:",
          [zero_fiber_limit(p, r) for p, r in ((3, 1), (5, 1), (3, 2), (7, 1))])
    print("Compact code controls and forced greedy inner zero count:", compact_codes())
    print("Positive transported pairs, unmatched and unequal-row fractions:",
          [coupling_test(8, m, q, h, t) for m, q in ((3, 2), (6, 5))
           for h, t in ((3, 0), (3, 1), (5, 1), (5, 2))])
    print("Primes, message lengths, periods, degree bounds and exact-law error rates:", window_tests())
    print("Exact half-parity reads, adaptive transcript events and greatest observed degree:",
          degree_controls())
    print("Microscopic row counts, gate reads and changed signs:", physical_pair())
