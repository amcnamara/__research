"""Independently check joint numerical error patterns, finite field decoding and both named writers."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb
from random import Random

from check_matching_energy_queries_on_sibling_restrictions import gap_control, satisfies
from check_three_gibbs_levels_on_adjacent_sat_restrictions import CORNERS, check_literal_block
from check_weak_numerical_lists_for_isolated_sat_measurements import NativeBank
from decoding_one_correlated_batch_of_native_gibbs_means import (
    AffineBatch, MeasurementCode, expand_ternary, iid_list_round, interpolate, isolated_native_attempt,
    ternary_field,
)
from full_support_on_regular_column_directions import echelon
from weak_literal_advice import polynomial_roots
from weak_numerical_lists_for_isolated_sat_measurements import dot


def vanishes(poly, coeffs, field):
    # Independent exact composition, including polynomials above the field size.
    acc = {}
    power = [1]
    high = max(b for _, b in poly)
    for j in range(high+1):
        for (a, b), v in poly.items():
            if b == j:
                for i, f in enumerate(power):
                    acc[a+i] = field.add(acc.get(a+i, 0), field.mul(v, f))
        following = [0]*(len(power)+len(coeffs)-1)
        for i, u in enumerate(power):
            for k, v in enumerate(coeffs):
                following[i+k] = field.add(following[i+k], field.mul(u, v))
        power = following
    return not any(acc.values())


def soft_checks():
    field = ternary_field(2)
    rng = Random(1845)
    algebra = atoms = roots_tested = 0
    for _ in range(40):
        poly = {(i, j): rng.randrange(1, 9) for i in range(3) for j in range(6) if rng.randrange(3) == 0}
        poly[0, 1] = 1
        # Half of the inputs deliberately have a planted polynomial root.
        if rng.randrange(2):
            a, b = rng.randrange(9), rng.randrange(9)
            with_root = {}
            for (i, j), v in poly.items():
                for key, factor in (((i, j+1), 1), ((i, j), field.neg(a)), ((i+1, j), field.neg(b))):
                    with_root[key] = field.add(with_root.get(key, 0), field.mul(v, factor))
            poly = {key: v for key, v in with_root.items() if v}
        actual = polynomial_roots(poly, 2, field, expand_ternary)
        direct = {p for p in product(range(9), repeat=2) if vanishes(poly, p, field)}
        assert actual == direct
        algebra += 81
    code = MeasurementCode(4, field)
    for _ in range(12):
        reply = [rng.randrange(3) for _ in range(81)]
        rows = code.multiplicities(reply)
        for x, row in enumerate(rows):
            assert sum(r*r for r in row.values()) <= 4*81
            for a in range(9):
                matches = [sum(reply[9*x+c] == (code.characters[a][c]+b) % 3
                               for c in range(9)) for b in range(3)]
                assert row.get(a, 0) == 3*max(matches)-9
                atoms += 1
        # Test arbitrary sparse multiplicities independently of the soft weights.
        sparse = [{rng.randrange(9): rng.randrange(1, 3)} for x in range(9)]
        bound, poly = interpolate(sparse, 2, field)
        for coeffs in product(range(9), repeat=2):
            demand = sum(sparse[x].get(field.evaluate(coeffs, x), 0) for x in range(9))
            if demand > bound:
                assert vanishes(poly, coeffs, field)
            roots_tested += 1
        for x, row in enumerate(sparse):
            for y, r in row.items():
                for u in range(r):
                    for v in range(r-u):
                        total = 0
                        for (i, j), coefficient in poly.items():
                            if i >= u and j >= v:
                                value = (comb(i, u)*comb(j, v)) % 3
                                term = field.mul(field.powers_of(x, i-u+1)[-1],
                                                 field.powers_of(y, j-v+1)[-1])
                                total = field.add(total, field.mul(coefficient, field.mul(value, term)))
                        assert total == 0
    return algebra, atoms, roots_tested


def padding_checks():
    field = ternary_field(4)
    checked = transcripts = 0
    for order in (1, 2, 3, 4):
        rows = []
        for z in range(81):
            powers = field.powers_of(z, order)
            rows.append([1]+[field.mul(e, a) % 3 for e in powers[1:] for a in field.powers])
        for s in range(1, order+1):
            for subset in combinations((0, 1, 2, 3, 4, 8, 9, 27, 80), s):
                assert len(echelon([rows[i] for i in subset], len(rows[0]), 3)[1]) == s
                checked += 1
    # At locality two the actual projected seeds agree with iid on every
    # transcript of this adaptive second query, including the returned bit.
    for start in (0, 7, 15, 62):
        seen = Counter()
        for constant, slope in product(range(3), range(81)):
            a = (constant+field.mul(slope, start)) % 3
            next_addr = (start+1+2*a) % 81
            b = (constant+field.mul(slope, next_addr)) % 3
            seen[a, next_addr, b] += 1
        assert len(seen) == 9 and set(seen.values()) == {27}
        transcripts += seen.total()
    # In full numeric records the affine offsets use the same degree bound.
    # Every true digit vector therefore lies in the known small linear span.
    code = MeasurementCode(3, ternary_field(2))
    degree_rows = [[1]+[field.mul(z, a) % 3 for a in field.powers] for z in range(81)]
    aug = [list(t)+u for t, u in zip(code.masks, degree_rows)]
    _, columns = echelon(aug, len(aug[0]), 3)
    for seed in range(20):
        b = AffineBatch(code, 2, Random(seed))
        for w in product((0, 1), repeat=3):
            trits = [(dot(w, t)+off) % 3 for t, off in zip(b.masks, b.offsets)]
            _, pivots = echelon([r+[z] for r, z in zip(aug, trits)], len(aug[0])+1, 3)
            assert pivots == columns
    return checked, transcripts, len(columns), 160


def correlated_words():
    code = MeasurementCode(3, ternary_field(2))
    w, decoy = (1, 0, 1), (0, 1, 1)
    tests = 0
    agreements = set()
    for a, b in combinations(range(9), 2):
        batch = AffineBatch(code, 1, Random(105+a+9*b))
        for shift in (0, 1, 2):
            response = tuple((dot(row, decoy if i//9 in (a, b) else w)+off+shift) % 3
                             for i, (row, off) in enumerate(zip(batch.masks, batch.offsets)))
            # The three enumerated translations model arbitrary common trit calibration.
            assert batch.decode(response, F(1, 3), lambda word: word == w) == w
            agreements.add(sum((z-shift-off) % 3 == dot(row, w)
                               for z, row, off in zip(response, batch.masks, batch.offsets)))
            tests += 1
    for locality in (1, 2):
        batch = AffineBatch(code, locality, Random(28))
        response = [(dot(row, w)+off+i//9) % 3
                    for i, (row, off) in enumerate(zip(batch.masks, batch.offsets))]
        assert batch.decode(response, F(2, 3), lambda c: c == w) == w
    # A persistent phase gives the wrong independent-product expectation.
    # One call has expected phase 1/4, and two calls with the same phase cancel.
    weights = (F(1, 2), F(1, 4), F(1, 4))
    independent = sum(p*q*(1 if i==j else -F(1, 2))
                      for i, p in enumerate(weights) for j, q in enumerate(weights))
    assert independent == F(1, 16) and sum(weights) == 1
    return tests, sorted(agreements), independent


def persistent_event():
    # Each coordinate is correct on average 5/9. The agreement threshold
    # is 4/9. Reusing the same branch leaves all decodable events identical.
    good = F(5, 23)
    assert good + (1-good)*F(35, 81) == F(5, 9)
    assert good >= F(1, 5)
    assert good < 1-(1-good)**12
    return good


def distinguish_iid(bank, code, batch, actual_records, witness):
    pad = ternary_field(4)
    rows = [list(t)+[1]+[pad.mul(i, basis) % 3 for basis in pad.powers]
            for i, t in enumerate(code.masks)]
    width = len(rows[0])
    _, fixed = echelon(rows, width, 3)

    def in_span(trits):
        _, augmented = echelon([r+[d] for r, d in zip(rows, trits)], width+1, 3)
        return fixed == augmented

    def accuracy(records):
        trits = bank.actual(records)
        answers = tuple(F(-1) for _ in trits) if in_span(trits) else tuple(bank.values[d] for d in trits)
        return sum(abs(v-bank.values[d]) < F(1, 1 << 26) for v, d in zip(answers, trits))

    assert bank.actual(actual_records) == tuple((dot(witness, r)+o) % 3
                                                 for r, o in zip(batch.masks, batch.offsets))
    assert accuracy(actual_records) == 0
    rng = Random(83321)
    total = 0
    for _ in range(16):
        # These are the actual uniform-record marginals on this isolated fixture.
        records = tuple(bank.records[bank.layouts[rng.randrange(3)]] for _ in range(81))
        total += accuracy(records)
    assert total == 16*81 and len(fixed) == 6
    return len(fixed), total


def physical_batches():
    w = (1, 0, 1)
    clauses = tuple(r for r in CORNERS if satisfies((r,), w))
    assert [u for u in product((0, 1), repeat=3) if satisfies(clauses, u)] == [w]
    code = MeasurementCode(3, ternary_field(2))
    scored = handles = literal = 0
    numbers, distinctions = [], []
    for decorated in (False, True):
        bank = NativeBank(decorated)
        for layout in bank.layouts:
            printer = layout.printing(decorated)
            for address in bank.addresses:
                literal += check_literal_block(printer, address//printer.block_size)
        for locality in (1, 2):
            batch = AffineBatch(code, locality, Random(452+locality))
            count = 0
            def reports(records):
                nonlocal count
                count += 1
                truth = bank.actual(records)
                assert truth == tuple((dot(row, w)+off) % 3 for row, off in zip(batch.masks, batch.offsets))
                if locality == 2:
                    distinctions.append(distinguish_iid(bank, code, batch, records, w))
                # Replace two complete evaluation blocks by a constant slope.
                wrong = [((dot(batch.masks[i], (0, 1, 1))+batch.offsets[i]) % 3
                          if i//9 in (1, 4) else v) for i, v in enumerate(truth)]
                return tuple(bank.values[v] for v in wrong)
            answer = batch.native(clauses, gap_control, reports, decorated, lambda u: satisfies(clauses, u),
                                  F(1, 3), bank.record)
            assert count == 1 and answer == w
            scored += count
            handles += 81
        # Seed chosen by the actual first binary hash, before issuing the single physical batch.
        seed = next(seed for seed in range(1000) if retains(w, seed))
        def exact(records):
            return tuple(bank.values[v] for v in bank.actual(records))
        assert isolated_native_attempt(clauses, 3, F(2, 3), 1, gap_control, exact, decorated,
                                       Random(seed), code=code, record=bank.record) == w
        numbers.append(tuple(layout.row_count(decorated) for layout in bank.layouts))
        handles += 81
    return scored, handles, literal, numbers, distinctions


def retains(w, seed):
    rng = Random(seed)
    count = rng.randrange(1, len(w)+2)
    masks = [rng.getrandbits(len(w)) for _ in range(count)]
    values = [rng.randrange(2) for _ in masks]
    packed = sum(b << j for j, b in enumerate(w))
    return all((m&packed).bit_count() % 2 == v for m, v in zip(masks, values))


def iid_placements():
    code = MeasurementCode(3, ternary_field(2))
    field = ternary_field(4)
    ranks, groups_checked, affine_seeds, projections = [], 0, 0, 0
    for order in (1, 2, 3, 4):
        batch = AffineBatch(code, order, Random(124))
        rows = [[1]+[field.mul(a, basis) % 3 for a in field.powers_of(z, order)[1:]
                     for basis in field.powers] for z in range(81)]
        ranks.append(len(echelon(rows, len(rows[0]), 3)[1]))
        for capacity in (1, 3, 6, 12):
            slots = batch.iid_groups(capacity)
            assert sorted(z for group in slots for z in group) == list(range(81))
            allowance = min(ranks[-1], capacity)
            assert len(slots) == (81+allowance-1)//allowance
            for group in slots:
                assert len(group) <= capacity
                assert len(echelon([rows[z] for z in group], len(rows[0]), 3)[1]) == len(group)
                groups_checked += 1
                if order == 2 and capacity == 6:
                    counts = Counter(tuple((b+field.mul(a, z)) % 3 for z in group)
                                     for b, a in product(range(3), range(81)))
                    assert len(counts) == 3**len(group) and len(set(counts.values())) == 1
                    affine_seeds += counts.total()
    assert ranks == [1, 5, 9, 9]
    for width in range(1, 5):
        nonzero = list(product(range(3), repeat=width))[1:]
        for error in nonzero:
            assert sum(dot(a, error) == 0 for a in nonzero) == 3**(width-1)-1
            projections += len(nonzero)
    return ranks, groups_checked, affine_seeds, projections


def iid_native_lists():
    w = (1, 0, 1)
    clauses = tuple(row for row in CORNERS if satisfies((row,), w))
    code = MeasurementCode(3, ternary_field(2))
    runs = []
    for decorated in (False, True):
        batch = AffineBatch(code, 2, Random(859))
        bank = NativeBank(decorated)
        calls = good = prepared = 0
        def make_record(layout, option):
            nonlocal prepared
            assert calls == 0
            prepared += 1
            return bank.record(layout, option)
        def joint(records):
            nonlocal calls, good
            assert prepared == 204
            assert len(records) == 6 and all(len(group) == 2 for group in records)
            actual = [bank.actual(group) for group in records]
            # A single error location depends on the actual records from the entire invocation.
            wrong = sum(sum(digits) for digits in actual) % len(records)
            calls += 1
            menus = []
            for j, (x, y) in enumerate(actual):
                first = ((x+1) % 3, y) if j == wrong else (x, y)
                second = (x, (y+1) % 3)
                menus.append(tuple(tuple(bank.values[d] for d in point) for point in (first, second)))
                good += j != wrong
            return tuple(menus)
        word = iid_list_round(batch, clauses, gap_control, joint, decorated, lambda v: satisfies(clauses, v),
                              F(11, 18), Random(501), group_size=6, vector_width=2, list_limit=2,
                              record=make_record)
        assert word == w and calls == 17 and good == 85
        runs.append((calls, good, calls*6*2, word))
    return runs


if __name__ == "__main__":
    print("Exact field-root comparisons, inner weights and interpolation scores", soft_checks())
    print("Independent restrictions, adaptive transcripts, digit rank and structured words", padding_checks())
    print("Correlated error patterns, agreement counts and independent prefix factor", correlated_words())
    print("Shared-seed probability of any decodable block across twelve trials", persistent_event())
    print("Joint corrupted batches, complete indexed records, literal cells and row counts", physical_batches())
    print("Padding ranks, independent groups, exact affine seeds and nonzero projections", iid_placements())
    print("Entire iid invocations, correct lists, indexed records and verified words", iid_native_lists())
