"""Check sparse restrictions, sharp printed radii, target acquisition, and native mean categories."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from random import Random

from alternating_cycle_distance_for_dense_gibbs_checks import (
    acquire_cycle_witnesses, all_matching_cycles, alternating_cycles, attained_on_cycles, complete_matching,
    disagreement_groups, disjoint_packet_reprint, matching_for_word, radius_bound, sharp_cycle_source, sparse_word)
from check_certified_dual_distance_on_a_signed_matching_source import extend_xors, literal_score
from check_physical_gibbs_comparisons_on_signed_matching_sources import (
    marked_family, matchings, signed_formula, words)
from equality_of_recoded_physical_measurement_replies import recoded_predicates
from matching_alias_rank_for_dense_gibbs_measurements import SplitContacts, component_options
from physical_gibbs_categories_in_the_endpoint_names import binary_endpoint_probes, fixed_category_cuts, read_endpoint_word
from physical_gibbs_comparisons_on_signed_matching_sources import (
    MatchingGraph, checksum, digit_intervals, guarded_three_contact_source, read_source)
from three_gibbs_levels_on_adjacent_sat_restrictions import ACCURACY


def sparse_controls():
    tested = assignments = 0
    for k in range(4):
        for coeffs in product(range(3), repeat=1 << k):
            terms = {i: a for i, a in enumerate(coeffs) if a}
            found = sparse_word(k, terms)
            support = {w for w in range(1 << k) if sum(a*(-1)**((w & i).bit_count())
                                                       for i, a in terms.items()) % 3}
            assert (found is None) == (not support)
            if support:
                assert found in support and 1 << found.bit_count() <= len(terms)
            tested += 1
            assignments += 1 << k
    return tested, assignments


def submasks(cycles):
    choices = [0]
    for cycle in cycles:
        choices.extend(v ^ cycle for v in choices.copy())
    return choices


def graph_controls():
    rng = Random(410348)
    masks = normal_forms = 0
    for n in (2, 4, 6, 8):
        for _ in range(35):
            edges = [(v, v+1) for v in range(0, n, 2)]
            edges.extend(e for e in combinations(range(n), 2) if rng.randrange(5) == 0)
            inc = tuple(sum(1 << j for j, e in enumerate(edges) if v in e) for v in range(n))
            graph = MatchingGraph(tuple(edges), inc, 0, tuple(1 << j for j in range(len(edges))))
            exact = set(matchings(graph))
            allow = 0
            for m in exact:
                allow |= m
            for _ in range(10):
                include, exclude = rng.getrandbits(len(edges)), rng.getrandbits(len(edges))
                completions = {m for m in exact if m & include == include and not m & exclude}
                chosen = complete_matching(graph, include, exclude)
                assert (chosen is None) == (not completions)
                assert chosen is None or chosen in completions
                masks += 1
            for ref in exact:
                spans = all_matching_cycles(graph, ref)
                assert (spans is not None) == all((row & allow).bit_count() <= 2 for row in inc)
                if spans is not None:
                    assert {ref ^ v for v in submasks(spans)} == exact
                for target in exact:
                    cycles = alternating_cycles(graph, ref, target)
                    assert (ref ^ target) in submasks(cycles)
                    assert all(ref ^ delta in exact for delta in submasks(cycles))
                    normal_forms += 1
    return masks, normal_forms


def sharp_controls():
    cases = checked = 0
    extensive = []
    for half, aliases in [*product(range(1, 5), (0, 1, 3)), (1, 96), (4, 25), (5, 17)]:
        source, rows, signs, off = sharp_cycle_source(half, aliases)
        split = SplitContacts.from_source(source)
        graph, _ = split.prepare({})
        ref = matching_for_word(graph, 0)
        cube = all_matching_cycles(graph, ref)
        assert len(cube) == aliases+2*half and len(split.masters) == aliases
        assert min((r % (1 << source.variables)).bit_count() for r in rows) * 7 >= source.variables
        mode, found = acquire_cycle_witnesses(source, rows, signs, off, Random(5642), split_reference=0)
        assert mode == "all matchings" and set(found) == {0, 1, 2}
        zero = found[0]
        assert zero.alias_rank == aliases and zero.characters == 1 << (2*half)
        assert len(zero.flipped) == radius_bound(len(rows), aliases) == aliases+2*half
        assert not literal_score(source.clauses, zero.word, source.variables)
        if len(cube) <= 11:
            scores = Counter()
            for delta in submasks(cube):
                selected = ref ^ delta
                w = graph.old_word(selected)
                assert not literal_score(split.source.clauses, w, split.source.variables)
                if not split.defects(w):
                    old = w % (1 << source.variables)
                    z = checksum(old, source.variables, rows, signs, off)
                    scores[z, sum(bool(delta & c) for c in cube)] += 1
                    assert not literal_score(source.clauses, old, source.variables)
                checked += 1
            assert sum(scores.values()) == 1 << (2*half)
            assert {weight: num for (z, weight), num in scores.items() if not z} == {len(cube): 1}
        if aliases >= 17:
            extensive.append((half, aliases, len(rows), source.variables, len(source.clauses), len(zero.flipped)))
        cases += 1
    return cases, checked, extensive


def nonlinear_controls():
    rng = Random(671204)
    counts = Counter()
    cases = 0
    for j in range(35):
        sites = list(combinations(range(1, 7), 3))
        rng.shuffle(sites)
        sites = sites[:3+j % 3]
        source = read_source(signed_formula(sites, [rng.randrange(8) for _ in sites], rng), 6)
        split = SplitContacts.from_source(source)
        matrix = tuple(rng.getrandbits(7) for _ in range(4))
        signs, off = (1, 2, 1, 1), rng.randrange(3)
        for pins in ({}, {j % 6: j % 2}):
            legal = {w for w in words(source.clauses, 6) if all((w >> i) & 1 == b for i, b in pins.items())}
            mode, found = acquire_cycle_witnesses(source, matrix, signs, off, rng, pins=pins, rounds=4)
            counts[mode] += 1
            assert set(found) == {checksum(w, 6, matrix, signs, off) for w in legal}
            for z, witness in found.items():
                assert witness.word in legal and checksum(witness.word, 6, matrix, signs, off) == z
                assert len(witness.flipped) <= radius_bound(len(matrix), witness.alias_rank)
            prepared = split.prepare(pins)
            if prepared is None:
                continue
            graph, _ = prepared
            full = matchings(graph)
            if not full:
                continue
            for _ in range(3):
                ref, target = rng.choice(full), rng.choice(full)
                cube = alternating_cycles(graph, ref, target)
                retained = attained_on_cycles(split, graph, ref, cube, matrix, signs, off)
                actual = set()
                for delta in submasks(cube):
                    w = graph.old_word(ref ^ delta)
                    if not split.defects(w):
                        actual.add(checksum(w % 64, 6, matrix, signs, off))
                assert actual == set(retained)
                cases += 1
    return counts, cases


def expected_guarded_distance(rows, variables, x, picks):
    occurrences = sum((x >> (abs(v)-1)) & 1 for row in rows for v in row)
    early = sum(j < 2 for j in picks)
    negative = sum(row[j] < 0 for row, j in zip(rows, picks, strict=True))
    return 3*variables + 7*len(rows) + 2*x.bit_count() + 3*occurrences + 5*early + negative


def disagreement_controls():
    rng = Random(417894)
    pair_tests = 0
    sizes = set()
    collections = (((1, 2, 3), (3, 4, 5)), ((1, 2, 3), (3, 4, 5), (5, 6, 1)),
                   ((1, 2, 3), (4, 5, 6), (7, 8, 9)))
    for scopes in collections:
        n = max(v for p in scopes for v in p)
        for trial in range(3):
            original = read_source(signed_formula(scopes, [rng.randrange(8) if trial else 0 for _ in scopes], rng), n)
            legal = sorted(words(original.clauses, n))
            reprint = disjoint_packet_reprint(original)
            split = SplitContacts.from_source(reprint.source)
            graph, _ = split.prepare({})
            lifts = {w: matching_for_word(graph, split.equal_extension(reprint.lift(w))) for w in legal}
            for left, right in product(legal, repeat=2):
                groups = disagreement_groups(original, left, right)
                sizes.add(len(groups))
                expected = {w for w in legal if not (w ^ left) & ~(left ^ right)}
                assert {left ^ d for d in submasks(groups)} == expected
                cube = alternating_cycles(graph, lifts[left], lifts[right])
                found = attained_on_cycles(split, graph, lifts[left], cube, (1,), (1,), 0)
                assert all(w.alias_rank == len(cube)-len(groups) for w in found.values())
                pair_tests += 1
    assert {0, 1, 2, 3} <= sizes
    return pair_tests, sorted(sizes)


def guarded_controls():
    corners = tuple(tuple(-v if x >> (v-1) & 1 else v for v in (1, 2, 3)) for x in range(8))
    records = []
    rows_checked = 0
    for old_rows, n in [((corners[0],), 3), (corners[:-1]+corners[:1], 3), (corners, 3),
                        (((-1, -2, -3), (-2, -3, -4)), 4)]:
        parent = guarded_three_contact_source(old_rows, n)
        old = read_source(parent.clauses, parent.width)
        reprint = disjoint_packet_reprint(old)
        split = SplitContacts.from_source(reprint.source)
        graph, _ = split.prepare({})
        initial = reprint.lift(parent.lift())
        ref = matching_for_word(graph, split.equal_extension(initial))
        components = component_options(graph, ref, 6)
        moves = []
        for edges, options in components:
            local = ref & edges
            assert (edges.bit_count(), len(options)) in ((6, 3), (4, 2), (6, 2))
            for option in options:
                if option != local:
                    delta = option ^ local
                    assert alternating_cycles(graph, ref, ref ^ delta) == (delta,)
                    moves.append(delta)
        assert len(moves) == 2*len(old.packets)+len(old.shared)
        queries = tuple((reprint.translate(m[0]),) for m in parent.queries())
        assert min((m[0] % (1 << reprint.source.variables)).bit_count() for m in queries) * 4 >= reprint.source.variables
        hist = Counter()
        for x in words(old_rows, n):
            true_literals = [tuple(j for j, v in enumerate(row) if (x >> (abs(v)-1)) & 1 == (v > 0))
                             for row in old_rows]
            for picks in product(*true_literals):
                raw = parent.lift(x, selections=picks)
                w = reprint.lift(raw)
                assert reprint.decode(w) == raw and parent.decode(raw) == x
                assert not literal_score(old_rows, x, n) and not literal_score(reprint.source.clauses, w, reprint.source.variables)
                rows_checked += len(old_rows) + len(reprint.source.clauses)
                target = matching_for_word(graph, split.equal_extension(w))
                cube = alternating_cycles(graph, ref, target)
                assert disagreement_groups(old, parent.lift(), raw) == (parent.lift() ^ raw,)
                assert len(cube) == expected_guarded_distance(old_rows, n, x, picks)
                assert len(cube) >= 3*n + 8*len(old_rows) and set(cube) <= set(moves)
                found = attained_on_cycles(split, graph, ref, cube, queries[1], (1,), 0)
                assert set(found) == {0, 1} and found[0].alias_rank == len(cube)-1
                assert found[0].matching == target and found[1].matching == ref
                hist[len(cube)] += 1
        if old_rows[0] == (-1, -2, -3):
            assert min(hist) == 3*n+8*len(old_rows)
        records.append((len(old_rows), len(reprint.source.clauses), Counter(c.bit_count() for c in moves), sorted(hist.items())))
    assert records[1][3] == [(158, 2), (163, 12), (168, 26), (173, 24), (178, 8)] and not records[2][3]
    return records, rows_checked


def native_controls():
    source, matrix, signs, off = sharp_cycle_source(1, 1)
    split = SplitContacts.from_source(source)
    graph, _ = split.prepare({})
    ref = matching_for_word(graph, 0)
    cube = all_matching_cycles(graph, ref)
    legal = []
    for delta in submasks(cube):
        w = graph.old_word(ref ^ delta)
        if not split.defects(w):
            legal.append(w % (1 << source.variables))
    assert len(legal) == 4
    # Recover the common even parity from the two dense rows and their distinct old selectors.
    common = matrix[0] ^ 1
    measurements = (matrix, (common, matrix[1]), (common, common))
    n = source.variables
    field = n+1
    family, body = marked_family(2*field)
    checks, records = 0, []
    for digit, query in enumerate(measurements):
        nested = recoded_predicates(source.clauses, n, query, signs, off)
        assert min(checksum(w, n, query, signs, off) for w in legal) == digit
        for w in legal:
            bits = w
            masks, values = [], []
            for j, row in enumerate(query):
                bit = ((w | (1 << n)) & row).bit_count() % 2
                bits |= bit << (n+j)
                masks.append((row % (1 << n)) | (1 << (n+j)))
                values.append(bit)
            width, bits = extend_xors(n+len(query), bits, masks)
            current = off
            bits |= 1 << (width+3+current)
            for j, (value, sign) in enumerate(zip(values, signs, strict=True), 1):
                current = (current + value*sign) % 3
                bits |= 1 << (width+3+3*j+current)
            assert [not literal_score(rows, bits, width+3+3*(len(query)+1)) for rows in nested] == [
                current < 2, current == 0]
            checks += sum(map(len, nested))
        data = query[0] | (query[1] << field)
        choices = tuple((data >> j) & 1 for j in range(2*field)) + (int(digit == 2), int(digit > 0))
        for decorated in (False, True):
            native = family.native(choices, decorated)
            probes = binary_endpoint_probes(family, decorated)[:2*field]
            received = read_endpoint_word(native.row, probes)
            measured = (received % (1 << field), received >> field)
            mode, found = acquire_cycle_witnesses(source, measured, signs, off, Random(42), split_reference=0)
            assert mode == "all matchings" and min(found) == digit and found[digit].word in legal
            length = len(family.source(choices))
            bounds = digit_intervals(native.rows, len(native.invert), sum(native.invert))
            estimate = sum(bounds[min(found)]) / 2
            assert sum(estimate >= cut for cut in fixed_category_cuts(native, length, body)) == digit
            opt = Fraction(body * (0, 97, 128)[digit], 128*8)
            edit = native.rows >> 32
            lo = (4*len(native.invert) + 2*opt - edit) / native.rows
            hi = (4*len(native.invert) + 2*opt + 7*edit + 2*(length+4*opt/3)/369
                  + Fraction(length, 1 << 65)) / native.rows
            assert max(abs(estimate-v) for v in (lo, hi)) <= ACCURACY
            records.append((native.rows, digit, len(found[digit].flipped)))
    return 2*field, checks, records


if __name__ == "__main__":
    print("ternary sparse restrictions", sparse_controls(), flush=True)
    print("labeled allowed edges and difference cubes", graph_controls(), flush=True)
    print("sharp connected cycle radii", sharp_controls(), flush=True)
    print("input acquisition and prescribed nonlinear cubes", nonlinear_controls(), flush=True)
    print("old disagreement components and exact cube ranks", disagreement_controls(), flush=True)
    print("guarded SAT moves, first possible distances and endpoint ranks", guarded_controls(), flush=True)
    print("physical matrix bits, nested literal scores and complete records", native_controls(), flush=True)
