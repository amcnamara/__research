"""Check Boolean-gate matching counts, raw rank, site degrees and the public planted control."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from random import Random

from boolean_gates_in_four_lift_matchings import EVEN, MatchingCircuitLift, guarded_cnf
from check_matching_errors_in_four_lift_quartets import native_scores
from matching_errors_in_four_lift_quartets import ReceivedFourLift
from matching_offsets_on_four_lift_components import MatchingOffsets


def literal_system(rows):
    return [(sum(1 << (abs(v)-1) for v in row), 1 ^ (sum(v < 0 for v in row) & 1))
            for row in rows]


def corrected_rank(system, errors):
    """Independent direct elimination on both physical raw sites, without a quartet chart."""
    pivots = {}
    errors = set(errors)
    for i, (mask, b) in enumerate(system):
        b ^= i in errors
        while mask:
            j = mask.bit_length()-1
            if j not in pivots:
                pivots[j] = mask, b
                break
            a, c = pivots[j]
            mask, b = mask ^ a, b ^ c
        else:
            if b:
                return None
    return len(pivots)


def raw_score(rows, word):
    errors = []
    loss = 0
    for i, row in enumerate(rows):
        truth = sum(((word >> (abs(v)-1)) & 1) ^ (v < 0) for v in row)
        loss += truth == 0
        if truth % 2 == 0:
            errors.append(i)
    return loss, tuple(errors)


def gates_control():
    total = 0
    for r, x, y, z, invert in product(range(2), repeat=5):
        names = (r, x, r, y, z, z)
        highs = []
        for i, j in product(range(2), repeat=2):
            bits = (names[i], names[2+j], names[4+(i^j)])
            initial = 5 if i == j == 0 else 0
            table = [(t == initial) ^ (invert if i == j == 0 else 0)
                     ^ (sum(b * ((t >> a) & 1) for a, b in enumerate(bits)) % 2)
                     for t in EVEN]
            highs.append(sum(table) > 2)
        assert (sum(highs) % 2 == 0) == ((z ^ r) == (invert ^ ((x ^ r) & (y ^ r))))
        total += 1
    return total


def inventory(lift, rows):
    assert len(rows) == 496 * len(lift.gates)
    assert lift.fibers == 84 * len(lift.gates) + len(lift.occurrences)
    seen_pairs, degree = set(), Counter()
    for row in rows:
        sites = sorted(abs(v) for v in row)
        assert sites[0] < sites[1] < sites[2]
        for pair in combinations(sites, 2):
            assert pair not in seen_pairs
            seen_pairs.add(pair)
        degree.update(sites)
    assert len(degree) == 2*lift.fibers and max(degree.values()) <= 16


def finite_networks():
    fixtures = (
        ([(1, 2, 3, 0)], 4),
        ([(1, 2, 3, 1)], 4),
        ([(1, 2, 3, 0), (3, 3, 0, 1)], 1),
        ([(1, 1, 2, 1), (1, 2, 3, 0), (3, 3, 0, 1)], 0),
        ([(1, 2, 3, 1), (1, 3, 4, 1), (2, 3, 5, 1), (4, 5, 6, 1), (6, 6, 0, 1)], 2),
        ([(1, 2, 3, 0), (3, 3, 1, 1)], 1),
    )
    candidates = words = rows_tested = 0
    for gates, expected in fixtures:
        lift = MatchingCircuitLift(gates)
        rows = tuple(lift.signed_rows())
        inventory(lift, rows)
        rows_tested += len(rows)
        system = literal_system(rows)
        labels = sorted(set(lift.labels) - {0})
        received = ReceivedFourLift(rows)
        analyzer = MatchingOffsets(received)
        assert not analyzer.matching and len(analyzer.locations) == len(labels)
        found = set()
        for digits in product(range(2), repeat=len(labels)):
            values = {0: 0, **dict(zip(labels, digits))}
            errors = lift.matching(values)
            name_set = {abs(v) for i in errors for v in rows[i]}
            assert len(name_set) == 3 * len(errors)
            rank = corrected_rank(system, errors)
            ok = all(values[z] == (c ^ (values[x] & values[y])) for x, y, z, c in gates)
            assert ok == (rank is not None)
            candidates += 1
            if ok:
                assert 2*lift.fibers - rank == 3*len(gates) + len(lift.occurrences) + 1
                assert lift.extract(errors) == values
                for common in (0, 1):
                    word = lift.raw_witness(values, common)
                    assert raw_score(rows, word)[1] == errors
                    words += 1
                found.add(errors)
            else:
                try:
                    lift.extract(errors)
                except ValueError:
                    pass
                else:
                    raise AssertionError("a Boolean constraint failed on the raw equations")
        assert len(found) == expected
    return candidates, words, rows_tested


def known_matching_controls():
    results = []
    for clauses in (((1, 2),), ((1,), (-1,)), (), ((),)):
        n, h = 2, 1
        lift, sentinel, valuation = guarded_cnf(clauses, n, h)
        plant = lift.raw_witness(valuation(0))
        rows = tuple(lift.signed_rows(plant))
        inventory(lift, rows)
        zero_loss, _ = raw_score(rows, 0)
        plant_loss, baseline = raw_score(rows, plant)
        assert zero_loss == plant_loss == 0
        assert baseline == lift.matching(valuation(0)) and sentinel not in baseline
        system = literal_system(rows)
        sat = sum(all(any(((x >> (abs(v)-1)) & 1) ^ (v < 0) for v in clause)
                      for clause in clauses) for x in range(1 << n))
        support = set()
        for i in range(1 << (n+h+1)):
            values = valuation(i)
            errors = lift.matching(values)
            flag = (i >> (n+h)) & 1
            ground = (i == 0 or (flag and all(any(((i >> (abs(v)-1)) & 1) ^ (v < 0)
                                                  for v in clause) for clause in clauses)))
            assert (corrected_rank(system, errors) is not None) == bool(ground)
            assert (sentinel in errors) == bool(flag)
            if ground:
                assert lift.extract(errors) == values
                assert raw_score(rows, lift.raw_witness(values))[1] == errors
                support.add(errors)
        assert len(support) == 1 + (1 << h)*sat
        probability = Fraction(sum(sentinel in e for e in support), len(support))
        assert probability == Fraction((1 << h)*sat, 1 + (1 << h)*sat)
        received = ReceivedFourLift(rows)
        printed = 0
        for word in (0, plant):
            assignment = {v: (word >> (v-1)) & 1 for v in received.names}
            for decorated in (False, True):
                size, loss = native_scores(received, assignment, decorated)
                assert loss == 0
                printed += size
        # Intrinsic membership is unchanged by an independent permutation of all names,
        # literal sites, rows and a site switch. Read the raw equations again afterward.
        rng = Random(871997 + len(clauses))
        names = list(range(1, 2*lift.fibers+1))
        rng.shuffle(names)
        order = list(range(len(rows)))
        rng.shuffle(order)
        switch = rng.getrandbits(len(names))
        permuted = []
        old = set(baseline)
        for i in order:
            image = [names[abs(v)-1] * (-1 if ((v < 0) ^ ((switch >> (abs(v)-1)) & 1)) else 1)
                     for v in rows[i]]
            rng.shuffle(image)
            permuted.append(tuple(image))
        new_word = sum(int(bool((plant ^ switch) & (1 << j))) << (v-1)
                       for j, v in enumerate(names))
        assert raw_score(permuted, new_word) == (0, tuple(j for j, i in enumerate(order) if i in old))
        results.append((len(rows), len(support), str(probability), printed))
    return results


if __name__ == "__main__":
    print("Complete four-table Boolean truth checks:", gates_control(), flush=True)
    print("Local lists with direct raw solves, raw witnesses, original rows:",
          finite_networks(), flush=True)
    print("Public matching controls (rows, feasible lists, sentinel mass, printed):",
          known_matching_controls(), flush=True)
