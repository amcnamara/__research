"""Challenge the measured-label implication on received, independently rescored SAT formulas."""

from collections import Counter
from fractions import Fraction
from itertools import product

from check_merged_phase_reports_on_signed_sat_formulas import MergedFile
from check_returned_two_phase_words_on_received_sat_formulas import permuted, raw_digest
from forward_primary_bits_under_coarsened_shift_measurements import (
    first_choice_margin, projected_numerators, recovered_second_primary, shifted_sat_primary,
)
from received_projected_sat_words_on_hidden_and_large_fibers import two_address_formula
from received_two_phase_sat_shift_formulas import paired_quadratic, permutation


def walsh(values):
    data = list(values)
    for wire in range((len(data) - 1).bit_length()):
        bit = 1 << wire
        for base in range(0, len(data), 2 * bit):
            lo, hi = data[base:base + bit], data[base + bit:base + 2 * bit]
            data[base:base + bit] = [x + y for x, y in zip(lo, hi, strict=True)]
            data[base + bit:base + 2 * bit] = [x - y for x, y in zip(lo, hi, strict=True)]
    return data


def read_back(clauses, word):
    assert len(word) == 1 + max(abs(lit) for clause in clauses for lit in clause)
    assert all(int(x) in (0, 1) and x == int(x) for x in word[1:])
    failures = sum(not any((lit > 0) == bool(word[abs(lit)]) for lit in clause) for clause in clauses)
    return failures


def complete_distribution(read):
    """All 2^(2m) amplitudes, obtained from the actual two signs without a support oracle."""
    size = 1 << read.width
    first = walsh(1 - 2 * read.first_bit(x, y) for x in range(size) for y in range(size))
    last = walsh(value * (1 - 2 * read.second_bit(*divmod(i, size))) for i, value in enumerate(first))
    law = [value * value for value in last]
    assert sum(law) == size ** 6
    return law


def trace_reports(read):
    """Evaluate the two Walsh layers on the separable incoming sign and trace the first register."""
    size = 1 << read.width
    origin = read.first_bit(0, 0)
    left = walsh(1 - 2 * read.first_bit(x, 0) for x in range(size))
    right = walsh(1 - 2 * (read.first_bit(0, y) ^ origin) for y in range(size))
    active = [u for u in range(size) if left[u]]
    assert len(active) == 4
    rows = {}
    for u in active:
        rows[u] = walsh(left[u] * a * (1 - 2 * read.second_bit(u, v)) for v, a in enumerate(right))
    fine = {}
    for b in range(size):
        squares = sum(rows[u][b] ** 2 for u in active)
        pairs = sum(rows[u][b] * rows[u ^ 3][b] for u in active)
        for z in (0, 1):
            fine[z, b] = Fraction(squares + (1 - 2 * z) * pairs, 2 * size ** 5)
    assert sum(fine.values()) == 1
    return fine


def inspect_case(width, first_primary, second_primary, seed, *, inconsistent=False, want_law=False):
    half, size = width // 2, 1 << width
    fiber, high = 1 << half, second_primary >> half
    target_z = (first_primary & 3).bit_count() % 2
    target = (target_z, high)
    clauses = permuted(two_address_formula(width, first_primary, second_primary, [(-1, 2)],
                                           corrupt=inconsistent), seed)
    digest = raw_digest(clauses)
    output, words = {}, 0
    for pattern in ('clean', 'clustered', 'dispersed'):
        read = MergedFile(clauses, pattern)
        queries = [[], []]

        def first(x, y):
            queries[0].append((x, y))
            return read.first_bit(x, y)

        def second(u, v):
            queries[1].append((u, v))
            return read.second_bit(u, v)

        z, recovered = shifted_sat_primary(width, first, second)
        assert (z, recovered) == (target_z, second_primary)
        assert len(set(queries[0])) == len(queries[0]) == width
        assert len(queries[1]) == 1
        direct_cost, direct = read.complete((z, recovered))
        assert direct_cost == read_back(clauses, direct) == int(inconsistent)
        words += 1

        fine = trace_reports(read)
        full = None
        if width == 8:
            full = complete_distribution(read)
            totals = Counter()
            for address, value in enumerate(full):
                a, b = divmod(address, size)
                totals[(a & 3).bit_count() % 2, b] += value
            assert all(Fraction(value, size ** 6) == fine[label] for label, value in totals.items())
        coarse = Counter()
        for (parity, b), mass in fine.items():
            coarse[parity, b >> half] += mass

        translation = permutation(recovered, width)
        changed = []
        for j in (0, 3, 6, 5):
            errors = []
            for h in range(fiber):
                v = h << half
                ideal = paired_quadratic(v, width) ^ (j == 5) ^ ((j & 1) * z)
                if read.second_bit(translation ^ j, v) != ideal:
                    errors.append(h)
            changed.append(errors)
        prediction = projected_numerators(half, changed)
        for (parity, b), mass in fine.items():
            numerical = Fraction(prediction[parity ^ z, (b >> half) ^ high], 8 * fiber ** 2)
            assert numerical == coarse[parity, b >> half] == fiber * mass
        expected = {'clean': Fraction(1), 'clustered': Fraction(0), 'dispersed': Fraction((fiber - 1) ** 2, fiber ** 2)}
        assert coarse[target] == expected[pattern]
        top = max(coarse, key=coarse.get)
        top_cost, top_word = read.complete_report(top)
        target_cost, target_word = read.complete_report(target)
        assert top_cost == read_back(clauses, top_word)
        assert target_cost == read_back(clauses, target_word)
        assert (target_cost == int(inconsistent)) == ((recovered & (fiber - 1)) == high)
        assert (top_cost == 0) == (top == target and target_cost == 0)
        words += 2
        first_only = recovered_second_primary(width, read.first_bit)
        costs = []
        for trial_parity in (0, 1):
            reported_cost, candidate = read.complete((trial_parity, first_only))
            costs.append(read_back(clauses, candidate))
            assert costs[-1] == reported_cost
        assert min(costs) == int(inconsistent) and costs[z] == min(costs)
        words += 2
        output[pattern] = (full if want_law else None, top, top_cost, target_cost)
        print(width, digest[:12], pattern, 'effective edits', sum(map(len, changed)),
              'target', coarse[target], 'point maximum', max(fine.values()),
              'duplicate-half costs (top,target)', (top_cost, target_cost), 'forward cost', direct_cost, flush=True)
    return output, words, len(clauses) * words


def independent_masks():
    half = 2
    size = 1 << half
    changes = [tuple(i for i in range(size) if mask & (1 << i)) for mask in range(1 << size)]
    norm = 8 * size ** 2
    exact_margins = {}
    total = 0
    for masks in product(changes, repeat=4):
        result = projected_numerators(half, masks)
        assert sum(result.values()) == norm
        used = sum(map(len, masks))
        correct = result.pop((0, 0))
        margin = Fraction(correct - max(result.values()), norm)
        assert margin >= first_choice_margin(half, used)
        exact_margins[used] = min(margin, exact_margins.get(used, margin))
        total += 1
    for used in range(2 * size + 1):
        assert exact_margins[used] == first_choice_margin(half, used)
    print('independent four-row damage supports', total, 'tie and first reversal',
          exact_margins[size], exact_margins[size + 1], flush=True)


def main():
    repeated, words, clauses = inspect_case(8, 158, 7 * 17, 521489, want_law=True)
    rival, more, rows = inspect_case(8, 158, (7 << 4) | 11, 521489, want_law=True)
    for pattern in repeated:
        assert repeated[pattern][:2] == rival[pattern][:2]
        assert repeated[pattern][3] == 0 < rival[pattern][3]
    words, clauses = words + more, clauses + rows
    for width, a, b, seed, inconsistent in ((12, 2935, 51 * 65, 649352, False),
                                            (8, 157, 12 * 17, 521918, True)):
        _, more, rows = inspect_case(width, a, b, seed, inconsistent=inconsistent)
        words, clauses = words + more, clauses + rows
    independent_masks()
    print('complete output probabilities compared across rival formulas', 3 * 256 ** 2,
          'complete words', words, 'original clauses evaluated', clauses, flush=True)


if __name__ == '__main__':
    main()
