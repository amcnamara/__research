"""Check the proper sibling switches, native replies, original witnesses and sharp noise."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, permutations, product
from random import Random

from check_three_gibbs_levels_on_adjacent_sat_restrictions import (
    CORNERS, PERFECT, check_literal_block, weighted_min,
)
from matching_energy_queries_on_sibling_restrictions import (
    KNOWN_MISSING, empirical_exclusion, extremal_code, four_prefix_switch, matched_relation,
    nearest, physical_query_for_excluded_pair, response_relation, witness_from_matching_tapes,
    witness_from_noisy_matches,
)
from three_gibbs_levels_on_adjacent_sat_restrictions import (
    ACCURACY, energy_interval, incident_edge, write_query,
)


@cache
def sat(rows):
    """Finite literal control, independent of the prefix and of the proposed missing corner."""
    if not rows:
        return True
    if any(not row for row in rows):
        return False
    shortest = min(rows, key=len)
    lit = shortest[0]
    for fixed in ((lit,) if len(shortest) == 1 else (lit, -lit)):
        residual = tuple(tuple(v for v in row if v != -fixed) for row in rows if fixed not in row)
        if sat(residual):
            return True
    return False


def answer(rows, side):
    return int(sat(rows + (((1 if side else -1),),)))


def gap_control(rows):
    return PERFECT if sat(rows) else CORNERS


def satisfies(rows, bits):
    return all(any(bits[abs(v) - 1] == (v > 0) for v in row) for row in rows)


def literal_switches():
    rng = Random(70519)
    checked = pairs = 0
    for mask in range(1, 256):
        base = tuple(row for j, row in enumerate(CORNERS) if mask >> j & 1)
        four = list(product((0, 1), repeat=2))
        rng.shuffle(four)
        rows, n = four_prefix_switch(base, 3, four)
        result = [False, False]
        for x, address, s, pad in product(product((0, 1), repeat=3), range(4), (0, 1), (0, 1)):
            hi, lo = divmod(address, 2)
            bits = (s, hi, lo, *x, pad)
            expected = satisfies(base, x) and x[:2] == four[address] and (hi, lo)[s]
            assert len(bits) == n and satisfies(rows, bits) == bool(expected)
            result[s] |= bool(expected)
            checked += 1
        assert result == [bool(answer(rows, s)) for s in (0, 1)]
        pairs += 1
    return checked, pairs


def native_and_pruning():
    rng = Random(88921)
    outputs = comparisons = words = row_entries = intervals = matched_tables = 0
    symbols = set()
    for mask in range(1, 256):
        base = tuple(row for j, row in enumerate(CORNERS) if mask >> j & 1)
        for _ in range(2):
            calls = 0
            def matches(rows, sites):
                nonlocal calls
                true = 2 * answer(rows, 0) + answer(rows, 1)
                excluded = rng.choice([a for a in range(4) if a != true])
                calls += 1
                return (excluded, excluded)
            def emit(rows, sites, side, tape):
                # This finite writer is honest on all four tapes. The all-input theorem
                # requires a uniform writer with its stated matching guarantee.
                truth = 2 * answer(rows, 0) + answer(rows, 1)
                safe = tape if tape != truth else (tape + 1) % 4
                return physical_query_for_excluded_pair(rows, sites, safe, side, gap_control)
            word = witness_from_matching_tapes(base, 3, matches, emit)
            assert calls == 4 and (word is not None) == sat(base)
            if word is not None:
                assert satisfies(base, word)
                words += 1
            comparisons += calls
            outputs += 1

    for truth in range(4):
        # Several original witnesses on each selected side; all four pairs occur.
        rows = tuple(row for row in CORNERS if not (truth & (2 if row[0] > 0 else 1))) or ((1, 2, 3),)
        assert 2 * answer(rows, 0) + answer(rows, 1) == truth
        for excluded in range(4):
            if truth == excluded:
                continue
            left, right = [physical_query_for_excluded_pair(rows, 3, excluded, s, gap_control)
                           for s in (0, 1)]
            lay, d = left
            assert lay == right[0]
            assert response_relation((d, right[1])) == set(range(4)) - {excluded}
            for decorated in (False, True):
                native = lay.printing(decorated)
                for block in (0, native.rows // native.block_size // 2, native.rows // native.block_size - 1):
                    row_entries += check_literal_block(native, block)
                low, high = energy_interval(lay, weighted_min(lay.weighted), decorated)
                for mean in (low - ACCURACY, high + ACCURACY):
                    symbol = lay.symbol(mean, decorated)
                    assert 2 * d[symbol] + right[1][symbol] == truth
                    assert KNOWN_MISSING[excluded][symbol] == truth
                    symbols.add((excluded, symbol))
                    intervals += 1
            matched_tables += 1
    assert len(symbols) == 12
    return outputs, comparisons, words, matched_tables, row_entries, intervals


def noisy_word_control():
    rng = Random(4348902)
    checked = records = 0
    public, _ = physical_query_for_excluded_pair(CORNERS, 3, 1, 0, gap_control)
    real_symbol = 2
    for decorated in (False, True):
        lo, hi = energy_interval(public, weighted_min(public.weighted), decorated)
        assert [public.symbol(e, decorated) for e in (lo - ACCURACY, hi + ACCURACY)] == [real_symbol] * 2
    def emit(rows, sites, role, tape):
        truth = 2 * answer(rows, 0) + answer(rows, 1)
        if tape < 2:
            missing, observed = truth, truth ^ (1 << tape)
        else:
            other = [a for a in range(4) if a != truth]
            missing, observed = other[(tape - 2) % 3], truth
        answers = [a for a in range(4) if a not in (missing, observed)] + [observed]
        return public, tuple((a >> (1 - role)) & 1 for a in answers)
    def matches(rows, sites):
        nonlocal records
        tape = rng.randrange(16)
        records += 1
        return tape, tape
    for mask in (1, 9, 33, 91, 127, 199, 254, 255):
        base = tuple(row for j, row in enumerate(CORNERS) if mask >> j & 1)
        true = 2 * answer(base, 0) + answer(base, 1)
        for s in (0, 1):
            erroneous = sum(emit(base, 3, s, tape)[1][real_symbol] != ((true >> (1 - s)) & 1)
                            for tape in range(16))
            assert erroneous == 1
        word = witness_from_noisy_matches(base, 3, matches, emit, 128)
        assert (word is not None) == sat(base)
        if word is not None:
            assert satisfies(base, word)
            checked += 1
    return records, checked


def limits_of_the_adjacent_writer():
    base = tuple((-1, u, v) for u in (-2, 2) for v in (-3, 3))
    supports = [set(), set()]
    seen = []
    for side, tape in product((0, 1), range(4)):
        l, _ = write_query(base, 3, (side,), tape, gap_control)
        p, c, _ = incident_edge((side,), 3, tape)
        supports[side].add(l)
        v = weighted_min(l.weighted)
        seen.append((side, tape, p, c, v))
        for decorated in (False, True):
            low, high = energy_interval(l, v, decorated)
            assert l.symbol(low - ACCURACY, decorated) == l.symbol(high + ACCURACY, decorated)
    assert supports[0].isdisjoint(supports[1])
    for decorated in (False, True):
        assert len({(l.row_count(decorated), l.thresholds(decorated))
                    for l in supports[0] | supports[1]}) == 1
    assert [{row[-1] for row in seen if row[0] == bit} for bit in (0, 1)] == [{0}, {97, 128}]
    # The old formula has one satisfying word, and our four-candidate switch admits both roles.
    target = (1, 1, 0)
    unique = tuple(row for row in CORNERS if satisfies((row,), target))
    assert [x for x in product((0, 1), repeat=3) if satisfies(unique, x)] == [target]
    four = tuple(product((0, 1), repeat=2))
    switched, _ = four_prefix_switch(unique, 3, four)
    assert answer(switched, 0) == answer(switched, 1) == 1
    assert all(x[:2] == four[3] for x in product((0, 1), repeat=3) if satisfies(unique, x))
    try:
        matched_relation(base, 3, (0, 0),
                         lambda h, n, s, tape: write_query(h, n, (s,), tape, gap_control))
    except ValueError as error:
        assert "differ" in str(error)
    else:
        raise AssertionError("mismatched physical tables accepted")
    return seen, target


def distance_controls():
    thresholds = {}
    fields = 0
    for width, replies in ((2, 1), (2, 2), (2, 3), (3, 2), (3, 3), (3, 4), (4, 3)):
        code, threshold = extremal_code(width, replies)
        size = 1 << width
        costs = [[0] * width for _ in range(size)]
        count = 0
        for shift, perm in product(range(size), permutations(range(width))):
            def transform(a):
                return sum((((a ^ shift) >> j) & 1) << i for i, j in enumerate(perm))
            for a in range(size):
                best = min(code, key=lambda z: (a ^ z).bit_count())
                truth, received = transform(a), transform(best)
                for i in range(width):
                    costs[truth][i] += (truth ^ received) >> i & 1
                    fields += 1
            count += 1
        assert all(Fraction(c, count) == threshold for row in costs for c in row)
        thresholds[width, replies] = threshold
    assert [thresholds[w, 3] for w in (2, 3, 4)] == [Fraction(1, 8), Fraction(5, 24), Fraction(1, 4)]

    # All multisets of 8 exact-three records. Every vector with mean distance below
    # 2/8 is protected when the empirical farthest vector is deleted.
    counts = []
    for marks in combinations(range(11), 3):
        boundaries = (-1,) + marks + (11,)
        counts.append(tuple(b - a - 1 for a, b in zip(boundaries, boundaries[1:])))
    relations = [frozenset(range(4)) - {a} for a in range(4)]
    protected = 0
    for mass in counts:
        seen = {code: m for code, m in zip(relations, mass) if m}
        deleted = empirical_exclusion(2, seen)
        for a in range(4):
            if sum(m * nearest(a, code) for code, m in seen.items()) < 2:
                assert a != deleted
                protected += 1
    assert len(counts) == 165
    # Explicit four-outcome obstruction at the equality threshold with deterministic
    # latent reply functions for each hypothetical truth, on the very same records.
    errors = []
    for truth in range(4):
        cost = Counter()
        for missing, copy in product(range(4), (0, 1)):
            decoders = sorted(set(range(4)) - {missing})
            value = truth if truth != missing else truth ^ (1 << copy)
            reply = decoders.index(value)
            for i in range(2):
                cost[i] += (decoders[reply] ^ truth) >> i & 1
        errors.append(tuple(Fraction(cost[i], 8) for i in range(2)))
    assert errors == [(Fraction(1, 8),) * 2] * 4
    return thresholds, fields, protected, errors


if __name__ == "__main__":
    print("Literal switch assignments and sibling pairs", literal_switches())
    print("Old decisions, matching comparisons, verified words, decoder pairs, native rows and endpoints",
          native_and_pruning())
    print("Sampled physical matches with per-role error 1/16 and checked old words", noisy_word_control())
    print("Adjacent supports and sole old word surviving at address 11", limits_of_the_adjacent_writer())
    print("Sharp mean errors, symmetrized bit comparisons and empirical exclusions", distance_controls())
