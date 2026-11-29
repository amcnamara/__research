"""Literal-row, raw-kernel and microscopic checks for the flat matching compiler."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product

from affine_product_side_search import solve_rows
from boolean_gates_in_four_lift_matchings import EVEN
from check_boolean_gates_in_four_lift_matchings import literal_system
from check_matching_errors_in_four_lift_quartets import native_scores
from check_sat_loss_at_five_row_junctions import clause_weight, literal_masks, loss, print_native
from flat_literal_corners_on_matching_gates import FlatMatchingCircuitLift, flat_guarded_cnf
from matching_errors_in_four_lift_quartets import ReceivedFourLift


def histogram_and_errors(masks, word):
    hist = [0]*4
    errors = []
    for i, (positive, negative) in enumerate(masks):
        count = ((word & (positive | negative)) ^ negative).bit_count()
        hist[count] += 1
        if count % 2 == 0:
            errors.append(i)
    return tuple(hist), tuple(errors)


def structure(lift, rows):
    gates = len(lift.gates)
    assert len(rows) == 1792*gates == 4*len(lift.base)
    assert lift.fibers == 156*gates + len(lift.occurrences)
    pairs, degree, crossing = set(), Counter(), set()
    for idx, row in enumerate(rows):
        key, rhs = lift.base[idx//4]
        t = EVEN[idx % 4]
        assert tuple(abs(v) for v in row) == tuple(2*f+1+(t >> j & 1) for j, f in enumerate(key))
        assert (1 ^ (sum(v < 0 for v in row) % 2)) == (rhs >> t & 1)
        sites = tuple(sorted(map(abs, row)))
        assert len(set(sites)) == 3
        for pair in combinations(sites, 2):
            assert pair not in pairs
            pairs.add(pair)
        degree.update(sites)
        if idx//4 in lift.crossings and idx % 4 == 0:
            assert crossing.isdisjoint(key)
            crossing.update(key)
    assert len(crossing) == 48*gates and max(degree.values()) <= 32
    assert len(degree) == 2*lift.fibers


def subspace_words(solution):
    first, basis = solution
    words = [first]
    for delta in filter(None, basis):
        words.extend([word ^ delta for word in words])
    return words


def polarity_geometry():
    left = FlatMatchingCircuitLift([(1, 2, 3, 0), (1, 3, 4, 1)])
    right = FlatMatchingCircuitLift([(1, 2, 3, 1), (1, 3, 4, 1)])
    assert left.modules == right.modules and left.public_word == right.public_word
    changed = set()
    for i, (a, b) in enumerate(zip(left.signed_rows(), right.signed_rows(), strict=True)):
        assert tuple(map(abs, a)) == tuple(map(abs, b))
        if a != b:
            changed.add(i)
    first = left.first_group[0]
    assert changed == {4*(first + 4*clone) + j for clone in range(4) for j in range(4)}
    return len(changed)


def one_gate(invert):
    lift = FlatMatchingCircuitLift([(1, 2, 3, invert)])
    rows = tuple(lift.signed_rows())
    structure(lift, rows)
    masks = literal_masks(rows)
    system = literal_system(rows)
    assert histogram_and_errors(masks, lift.public_word)[0][0] == 0
    # The first nine-coordinate module has exactly three free directions.
    clean_vars = sorted({abs(site) for row in rows[:288] for site in row})
    index = {v: j for j, v in enumerate(clean_vars)}
    clean = [(sum(1 << index[abs(site)] for site in row), 0) for row in rows[:288]]
    assert len(clean_vars) == 54 and sum(bool(v) for v in solve_rows(clean, 54)[1]) == 3
    checked = feasible = 0
    for x, y, z in product(range(2), repeat=3):
        val = {0: 0, 1: x, 2: y, 3: z}
        errors = lift.matching(val)
        selected = {abs(site) for j in errors for site in rows[j]}
        assert len(errors) == 16 and len(selected) == 48
        selected_rows = set(errors)
        corrected = [(mask, rhs ^ (j in selected_rows)) for j, (mask, rhs) in enumerate(system)]
        solution = solve_rows(corrected, 2*lift.fibers)
        assert (solution is not None) == (z == (invert ^ (x & y)))
        if solution is None:
            continue
        feasible += 1
        assert lift.extract(errors) == val
        assert sum(bool(v) for v in solution[1]) == 3 + len(lift.occurrences) + 1
        for word in subspace_words(solution):
            hist, found = histogram_and_errors(masks, word)
            assert found == errors and hist == (4, 1332, 12, 444)
            checked += 1
    return feasible, checked


def guards():
    counts = []
    literal_prints = 0
    for clauses in (((1, 2),), ((1,), (-1,))):
        lift, sentinel, valuation = flat_guarded_cnf(clauses, 2, 1)
        rows = tuple(lift.signed_rows())
        structure(lift, rows)
        masks, system = literal_masks(rows), literal_system(rows)
        lists = set()
        for raw in range(16):
            val = valuation(raw)
            errors = lift.matching(val)
            error_set = set(errors)
            corrected = ((mask, rhs ^ (i in error_set)) for i, (mask, rhs) in enumerate(system))
            solution = solve_rows(corrected, 2*lift.fibers)
            flag = raw >> 3
            sat = all(any((raw >> (abs(lit)-1) & 1) ^ (lit < 0) for lit in row)
                      for row in clauses)
            assert (solution is not None) == (raw == 0 or bool(flag and sat))
            if solution is not None:
                assert sum(bool(v) for v in solution[1]) == 3*len(lift.gates) + len(lift.occurrences) + 1
                assert (sentinel in errors) == bool(flag) and lift.extract(errors) == val
                hist, found = histogram_and_errors(masks, solution[0])
                assert found == errors
                assert hist == tuple(len(lift.gates)*c for c in (4, 1332, 12, 444))
                lists.add(errors)
        counts.append((len(rows), len(lists), sum(sentinel in e for e in lists)))
        receiver = ReceivedFourLift(rows)
        planted = lift.raw_witness(valuation(0))
        for word, expected in ((planted, 4*len(lift.gates)), (lift.public_word, 0)):
            assignment = {v: word >> (v-1) & 1 for v in receiver.names}
            for decorated in (False, True):
                size, literal_loss = native_scores(receiver, assignment, decorated)
                assert literal_loss == expected
                literal_prints += size
    assert counts == [(17920, 7, 6), (17920, 1, 0)]
    return counts, literal_prints


def private_normalization():
    inspected = 0
    for decorated in (False, True):
        anchor, last, blocks = print_native([(1, 2, 3)], decorated)
        masks = literal_masks(blocks[0])
        for triples in range(8):
            truth = tuple(triples >> j & 1 for j in range(3))
            for anchor_bit in range(2):
                fixed = triples | (anchor_bit << (anchor-1))
                hist = Counter(loss(masks, fixed | (filling << anchor))
                               for filling in range(1 << (last-anchor)))
                inspected += sum(hist.values())
                for t in (Fraction(1, 2), Fraction(1, 1 << 256)):
                    assert sum(count*t**d for d, count in hist.items()) == 2*clause_weight(truth, t, decorated)
    return inspected


if __name__ == "__main__":
    print("Physical rows changed by one gate-polarity switch:", polarity_geometry(), flush=True)
    print("One-gate feasible lists and all their raw words, AND and NAND:",
          one_gate(0), one_gate(1), flush=True)
    print("Guarded signed rows, lists, positive tags, and scored printed rows:", guards(), flush=True)
    print("Enumerated fixed-corner private fillings across both anchor values:", private_normalization())
