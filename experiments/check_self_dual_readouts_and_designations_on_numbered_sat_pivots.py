"""Physical truth-table prices and independent finite tests of the designation argument."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
from math import comb
from random import Random
from struct import pack

from check_a_pivot_switch_for_three_genuine_sat_evaluations import supported_packet
from check_optimized_pivots_after_three_nearest_sat_repairs import recovered_repairs
from check_matched_last_words_on_two_scope_socket_prints import (
    BASE, clauses_on_cover, inverse_old_words, matched_native_packet,
)
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score
from css_regular_recognition import linear_solve
from numbering_and_sibling_pairs_on_both_native_sat_printers import record_from_native
from self_dual_readouts_of_three_numbered_sat_evaluations import (
    complete_readouts, numbered_slot_readouts, table_value,
)
from three_nearest_evaluations_on_numbered_sat_banks import numbered_slot_words


BASE_COSTS = (0, 960, 0, 960, 0, 960, 0, 960, 960, 0, 960, 0, 960, 0, 960, 0)
PIVOTAL_COSTS = (576, 320, 320, 576, 320, 576, 0, 0, 0, 0, 576, 320, 576, 320, 320, 576)
OTHER_COSTS = (640, 320, 320, 640, 320, 640, 0, 960, 960, 0, 640, 320, 640, 320, 320, 640)
FOUR_FRAME_COSTS = (448, 320, 320, 448, 320, 448, 448, 0, 0, 448, 448, 320, 448, 320, 320, 448)


def numbered_checks():
    rules = clauses_on_cover(BASE)
    inverse = inverse_old_words(rules)
    packet = matched_native_packet(rules, inverse)
    slot_rows = supported_packet(pivotal=True)[0]
    other_rows = supported_packet(pivotal=False)[0]
    assert slot_rows == other_rows
    printed_tests = []
    for label, rows in (("base", packet.rows), ("slot", slot_rows)):
        for decorated in (False, True):
            printed = [tuple(reversed(c)) for block in print_native(rows, decorated)[2] for c in block]
            Random(82311).shuffle(printed)
            # The single-argument reader runs before supplying any evaluation words.
            length, readouts = numbered_slot_readouts(printed)
            assert length == 2 and readouts.scores == PIVOTAL_COSTS
            assert readouts.best_table() == 6
            assert all(literal_score(printed, word) == cost == 0 for word, cost in readouts.pair(6))
            printed_tests.append((label, printed, decorated))

    repairs, multiplicities = recovered_repairs(rules, inverse)
    assert multiplicities == {1: 121, 2: 23}
    base_singles = [packet.read(rep) for rep in repairs]
    histories = [(supported_packet(pivotal=b)[1][:3], costs) for b, costs in
                 ((True, PIVOTAL_COSTS), (False, OTHER_COSTS))]
    native_words = printed_rows = 0
    for label, printed, decorated in printed_tests:
        source, mode = record_from_native(printed)
        assert decorated == mode and len(source.stars) == 128
        assert len(printed) == (96_000 if decorated else 72_960)
        for singles, expected in ([(base_singles, BASE_COSTS)] if label == "base" else histories):
            all_words = complete_readouts(printed, source, mode, singles)
            assert all_words.scores == expected
            # Scalar evaluation of each individual complete named word, independent of bit slicing.
            for table in range(16):
                assert literal_score(printed, all_words.word(table)) == expected[table]
                assert expected[table] == expected[15 ^ table]
                native_words += 1
                printed_rows += len(printed)
    return native_words, printed_rows


def four_frame_checks():
    rows = supported_packet(pivotal=True, include_second_frame=True)[0]
    reports = []
    for decorated, digest in ((False, "364c2b0e0d741705"), (True, "84d8af31199d2fdc")):
        printed = [tuple(reversed(c)) for block in print_native(rows, decorated)[2] for c in block]
        Random(82311).shuffle(printed)
        assert sha256(b"".join(pack("<iii", *c) for c in printed)).hexdigest().startswith(digest)
        public = numbered_slot_words(printed)
        record, mode = record_from_native(printed)
        assert mode == decorated and public.tested_lengths == (2,)
        first = [pair[0][0] for pair in public.readouts[:3]]
        candidates = complete_readouts(printed, record, mode, first)
        assert candidates.scores == FOUR_FRAME_COSTS
        for i in range(16):
            assert literal_score(printed, candidates.word(i)) == candidates.scores[i]
        exterior = {abs(v) for row in record.rows for v in row[1:]}
        for flip, (full, cost) in enumerate(candidates.pair(6)):
            a, b, c = [pair[flip][0] for pair in public.readouts[:3]]
            assert all(full[v] == (a[v] ^ b[v] ^ c[v]) for v in exterior)
            assert literal_score(printed, full) == cost == 448
        assert all(literal_score(printed, full) == price == 0 for full, price in public.readouts[3])
        reports.append((len(printed), digest, candidates.best_table(), candidates.scores))

    worst = tuple(map(max, zip(BASE_COSTS, PIVOTAL_COSTS, OTHER_COSTS, FOUR_FRAME_COSTS, strict=True)))
    assert min(worst) == 320
    assert [i for i, c in enumerate(worst) if c < 360] == [2, 4, 11, 13]
    return reports


def spectral_options(labels, table):
    """Squared Walsh law after identifying actual equal input points."""
    distinct = sorted(set(labels))
    indices = tuple(distinct.index(y) for y in labels)
    size = 1 << len(distinct)
    signs = [1 - 2*table_value(table, sum(((x >> i) & 1) << j for j, i in enumerate(indices)))
             for x in range(size)]
    options = []
    for mask in range(size):
        coefficient = sum(value*(-1)**((x & mask).bit_count()) for x, value in enumerate(signs))
        if coefficient:
            selected = tuple(v for i, v in enumerate(distinct) if mask >> i & 1)
            assert len(selected) % 2 == 1
            options.append((selected, F(coefficient*coefficient, size*size)))
    assert sum(w for _, w in options) == 1
    return options


def right_query_tests():
    """Let both the function and its ordered evaluations depend on the full signed question."""
    rules = clauses_on_cover(BASE)
    center = inverse_old_words(rules)[2]
    names = 1 + max(v for scope, _ in rules for v in scope)
    occurrences = [(scope, hole) for scope, holes in rules for hole in holes]
    assert len(occurrences) == 30
    nearest = {}
    for pos in range(2):
        for scope, holes in rules:
            corner = sum(center[names*pos+v] << k for k, v in enumerate(scope))
            nearest[pos, scope] = [z for z in range(8) if z not in holes
                                   and (z ^ corner).bit_count() == (corner in holes)]
            assert len(nearest[pos, scope]) == (2 if corner in holes else 1)
    draws = defaultdict(Counter)
    contextual = defaultdict(set)
    used_tables = set()
    repeated_inputs = collapsed_projections = surviving_triples = 0
    for a, (first, h) in enumerate(occurrences):
        for b, (second, h2) in enumerate(occurrences):
            points = list(product(nearest[0, first], nearest[1, second]))
            # Rotate the supports and change the truth table even between signed copies of a scope.
            roll = (a + 5*b + h + 7*h2) % len(points)
            labels = tuple(points[(roll+i) % len(points)] for i in range(3))
            table = (3*a + 5*b + h + 7*h2) % 16
            if len(points) == 4:
                table = (6, 8)[(h + h2 + b) % 2]
            used_tables.add(table)
            repeated_inputs += len(set(labels)) != 3
            for selected, weight in spectral_options(labels, table):
                x = y = 0
                for s, t in selected:
                    x ^= s
                    y ^= t
                assert (x, y) in points
                for i, j in product(range(3), repeat=2):
                    def project(point):
                        return ((point[0] >> i) & 1) + 2*((point[1] >> j) & 1)

                    mask = 0
                    for z in selected:
                        mask ^= 1 << project(z)
                    assert mask.bit_count() % 2 == 1
                    collapsed_projections += mask.bit_count() < len(selected)
                    surviving_triples += mask.bit_count() == 3
                    u = (first[i], second[j])
                    draws[u][mask] += weight/25
                    target = center[u[0]] + 2*center[names+u[1]]
                    # A right answer informed of U can choose a common nearest dictator.
                    compatible = next(z for z in points if project(z) == target)
                    contextual[u].add(1 << project(compatible))
    assert len(used_tables) == 16 and repeated_inputs and collapsed_projections and surviving_triples
    assert len(draws) == names**2 and all(len(s) == 1 for s in contextual.values())
    collision = F(0)
    for hist in draws.values():
        assert sum(hist.values()) == 1
        price = sum(x*x for x in hist.values())
        # The fixed entry of a folded left table leaves these odd support characters orthogonal.
        for fs in (range(8), range(16)):
            square = sum(sum(w*(-1)**((f & d).bit_count()) for d, w in hist.items())**2 for f in fs)/len(fs)
            assert square == price
        collision += price/len(draws)
    assert collision < F(74, 75)**2
    return len(draws), repeated_inputs, collapsed_projections, surviving_triples, collision


def menu_collision_bound(m, bits):
    """Expected no detection at m informative sites, bounding every menu of the given size."""
    a = F(2, 5)
    ball = 0
    value = a**m
    for j in range(m):
        ball += comb(m, j)
        value += (1-a)*a**j*min(1, F((1 << bits)*ball, 1 << m))
    return value


def menu_checks():
    cases = 0
    for m in range(4):
        cube = range(1 << m)
        for mask in range(1, 1 << len(cube)):
            menu = [j for j in cube if mask >> j & 1]
            bits = (len(menu)-1).bit_length()
            exact = sum(F(2, 5)**min((word ^ x).bit_count() for word in menu) for x in cube)/len(cube)
            assert exact <= menu_collision_bound(m, bits)
            cases += 1
    for u in range(1, 20):
        p = F(2, 45)
        assert sum(comb(u, m)*p**m*(1-p)**(u-m)*menu_collision_bound(m, 0)
                   for m in range(u+1)) == F(74, 75)**u
    # Enumerate random linear menus on the informed columns and every desired projection.
    codes = 0
    for m, b in product(range(1, 5), range(4)):
        mean = F(0)
        for rows in product(range(1 << m), repeat=b):
            span = {0}
            for r in rows:
                span |= {x ^ r for x in span}
            mean += 1-F(len(span), 1 << m)
            codes += 1
        fail = mean / (1 << (m*b))
        assert fail <= min(1, F((1 << m)-1, 1 << b))
    return cases, codes


def communication_prices():
    u = 2000
    denominator = 45**u
    allowed = 103
    mass = 43**u
    remaining = denominator
    collision = F(0)
    successes = 0
    for m in range(181):
        remaining -= mass
        collision += mass * menu_collision_bound(m, 21)
        if m <= allowed:
            successes += mass*((1 << allowed) - (1 << m) + 1)
        mass = mass * 2*(u-m) // (43*(m+1))
    collision = (collision + remaining)/denominator
    assert collision < F(552, 1_000_000)**2
    tails = [sum(comb(15, j)*3**(15-j) for j in range(i, 16)) for i in range(1, 16)]
    mu = F(sum(x*x for x in tails), 4**30)
    eps = F(1, 2**40)
    h = 3*eps + 5*eps/(1-eps)
    lower = (1-eps)*(mu - F(15, 2)*(F(552, 1_000_000) + F(6, 2**25)) - 915*h)
    assert lower > F(28129, 10000)
    failed = 1 - F(successes, denominator*(1 << allowed))
    assert 30*failed < F(2705, 1000)

    rules = clauses_on_cover(BASE)
    center = inverse_old_words(rules)[2]
    examples = [(scope, bad) for scope, bad in rules for _ in bad]
    rng = Random(170339)
    columns = [rng.getrandbits(allowed) for _ in range(u)]
    solved = compared = 0
    for _ in range(128):
        equations = []
        options = []
        for col in columns:
            scope, bad = rng.choice(examples)
            i = rng.randrange(3)
            original = sum(center[v] << j for j, v in enumerate(scope))
            if original in bad:
                pair = [original ^ (1 << j) for j in range(3) if original ^ (1 << j) not in bad]
                assert len(pair) == 2
            else:
                pair = [original, original]
            good = [j for j in range(2) if ((pair[j] ^ original) >> i & 1) == 0]
            assert good
            if len(good) == 1:
                equations.append((col, good[0]))
            options.append((col, pair, original, i, bad))
        message = linear_solve(equations)
        if message is None:
            continue
        solved += 1
        for col, pair, original, i, bad in options:
            answer = pair[(col & message).bit_count() % 2]
            assert answer not in bad and ((answer ^ original) >> i & 1) == 0
            compared += 1
    assert solved > 110 and compared == solved*u
    return float(collision), float(lower), float(30*failed), solved, compared


if __name__ == "__main__":
    print("Semantic complete words and literal clause evaluations", numbered_checks())
    print("Four-frame raw hashes and all scores after named exterior XOR", four_frame_checks())
    print("Right questions, coincident inputs, cancelled and surviving triples, collision", right_query_tests())
    print("Finite menus and linear codes", menu_checks())
    print("2000-coordinate rational bounds and solved designated comparisons", communication_prices())
