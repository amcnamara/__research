"""Exercise actual defect witnesses, exact and randomized sieves, and the literal Gibbs printers."""

from fractions import Fraction
from itertools import combinations, count, product
from random import Random

from check_certified_dual_distance_on_a_signed_matching_source import literal_score
from check_matching_energy_queries_on_sibling_restrictions import sat
from check_physical_gibbs_comparisons_on_signed_matching_sources import (
    marked_family, matchings, signed_formula, words)
from equality_of_recoded_physical_measurement_replies import recoded_predicates
from hidden_coordinate_faces_of_planar_matching_sources import zero_port
from matching_alias_rank_for_dense_gibbs_measurements import (
    SplitContacts, attained_by_alias_rank, attained_on_matching_components, learn_hull,
    matching_reference, odd_alternating_cycle, report_from_alias_endpoints)
from omitted_parity_matching import independent_indices
from physical_gibbs_categories_in_the_endpoint_names import binary_endpoint_probes, fixed_category_cuts
from physical_gibbs_comparisons_on_signed_matching_sources import (
    MatchingGraph, RecordFrame, checksum, exact_one_rows, guarded_three_contact_source, read_source)
from three_gibbs_levels_on_adjacent_sat_restrictions import ACCURACY


def printed(scopes, width):
    return read_source(tuple(c for scope in scopes for c in exact_one_rows(scope)), width)


def span(origin, directions):
    values = {origin}
    for row in directions:
        values.update(v ^ row for v in tuple(values))
    return values


def cycle_fixture(t, reverse, rich):
    scopes = []
    fresh = count(2*t+1)
    observed = []
    for i in range(t):
        z = t+i+1
        scopes.append((i+1, -((i+1) % t+1), z))
        scopes.extend(zero_port(z, *(next(fresh) for _ in range(4))))
    for i in range(t):
        site = -1 if reverse and i == 0 else i+1
        if not rich:
            scopes.extend(zero_port(site, *(next(fresh) for _ in range(4))))
            continue
        # Subdivide one edge of K3,3 and attach the signed boundary at its midpoint.
        a, b = next(fresh), next(fresh)
        edges = {(p, q): next(fresh) for p, q in product(range(3), repeat=2) if p or q}
        scopes.append((-site, a, b))
        scopes += [tuple(edges.get((p, q), a) for q in range(3)) for p in range(3)]
        scopes += [tuple(edges.get((p, q), b) for p in range(3)) for q in range(3)]
        observed.append(edges[0, 1]-1)
    return printed(scopes, next(fresh)-1), tuple(observed)


def cycles():
    rng = Random(786349)
    enumerated = dense = literal_rows = 0
    extensive = []
    for rich, sizes in ((False, (3, 5, 12, 64)), (True, (3, 8, 37, 96))):
        for t, reverse in product(sizes, (False, True)):
            source, observed = cycle_fixture(t, reverse, rich)
            split = SplitContacts.from_source(source)
            assert source.shared == split.masters == tuple(range(t))
            n = source.variables
            graph, upper = split.prepare({})
            hull = learn_hull(split, graph, upper, rng, 3)
            expected = {int(reverse), ((1 << t)-1) ^ int(reverse)}
            assert hull.certified and hull.directions == ((1 << t)-1,)
            assert {split.defects(w) for w in hull.words} == expected
            assert hull.contains_zero() != reverse
            for word in hull.words:
                assert not literal_score(split.source.clauses, word, split.source.variables)
                literal_rows += len(split.source.clauses)
            # The extra parity vanishes on every glued word, so both observables are dense.
            # All interior edge bits at each lobe have odd total on its four legal matchings.
            common = (1 << t)-1
            if rich:
                for cap in range(t):
                    start = 2*t+4*t+10*cap
                    common ^= ((1 << 8)-1) << (start+2)
                if t % 2:
                    common ^= 1 << n
                matrix = tuple(common ^ (1 << j) for j in observed[:2])
            else:
                matrix = (common, common ^ (1 << n))
            queries = (matrix, (matrix[0] ^ (1 << n), matrix[1]))
            exact_hull, answers = attained_on_matching_components(source, queries, (1, 1), 0)
            assert exact_hull.directions == hull.directions and exact_hull.contains_zero() != reverse
            expected_answers = (set(), set()) if reverse else (
                ({0, 1, 2}, {0, 1, 2}) if rich else ({1}, {2}))
            assert tuple(map(set, answers)) == expected_answers
            for query, answer in zip(queries, answers, strict=True):
                for r, old in answer.items():
                    assert not literal_score(source.clauses, old, n) and checksum(old, n, query, (1, 1), 0) == r
                    literal_rows += len(source.clauses)
                    dense += 1
            if t == 3:
                # Check the independently obtained multiplicity, including nonlinear interiors.
                feasible = [graph.old_word(m) for m in matchings(graph)]
                assert len(set(feasible)) == 2 * (4**t if rich else 1)
                assert sum(not split.defects(w) for w in set(feasible)) == (
                    0 if reverse else 4**t if rich else 1)
                enumerated += len(feasible)
                if not rich:
                    _, randomized = attained_by_alias_rank(source, queries, (1, 1), 0, rng, rank_budget=1)
                    assert tuple(map(set, randomized)) == expected_answers
            if t == 96:
                extensive.append((n, len(source.clauses), t, len(hull.pivots), tuple(map(len, answers))))
    return enumerated, literal_rows, dense, extensive


def phantom():
    scopes = []
    masters = (25, 26, 27)
    fresh = count(1)
    for site in masters:
        for _ in range(2):
            scopes.extend(zero_port(-site, *(next(fresh) for _ in range(4))))
    source = printed([*scopes, masters], 27)
    split = SplitContacts.from_source(source)
    assert split.masters == (24, 25, 26)
    graph, upper = split.prepare({})
    selected = [graph.old_word(m) for m in matchings(graph)]
    assert {split.defects(w) for w in selected} == {3, 5, 6}
    assert all(not literal_score(split.source.clauses, w, split.source.variables) for w in selected)
    rng = Random(709110)
    queries = ((3, 5, 9), (11, 16, 32))
    for pins in ({}, {24: 0}, {24: 1}):
        hull, found = attained_by_alias_rank(source, queries, (1, 2, 1), 1, rng, pins=pins)
        other, explicit = attained_on_matching_components(source, queries, (1, 2, 1), 1, pins=pins)
        assert found == explicit == ({}, {})
        if not pins:
            assert hull.certified and hull.contains_zero() and len(hull.directions) == 2
            assert other.contains_zero() and len(other.directions) == 2
            assert span(hull.origin, hull.directions) == {0, 3, 5, 6}
    return len(selected), len(upper)


def hall_cycle(t, reverse=False):
    """Two possible departures from the left shore, with neither available to the right."""
    fresh = count(2*t+1)
    scopes = []
    for i in range(t):
        z = t+i+1
        scopes.append((i+1, -((i+1) % t+1), z))
        scopes.extend(zero_port(z, *(next(fresh) for _ in range(4))))
    mask, observed = (1 << t)-1, []
    for i in range(t):
        edges = {(a, b): next(fresh) for a, b in product(range(3), repeat=2)
                 if (a, b) not in ((0, 0), (1, 1))}
        exterior = (-1 if i == 0 and reverse else i+1, next(fresh))
        zeros = (next(fresh), next(fresh))
        for a in range(3):
            scopes.append(tuple(exterior[a] if a == b < 2 else edges[a, b] for b in range(3)))
        for b in range(3):
            scopes.append(tuple(zeros[b] if a == b < 2 else edges[a, b] for a in range(3)))
        for v in zeros:
            scopes.extend(zero_port(v, *(next(fresh) for _ in range(4))))
        mask |= sum(1 << (v-1) for v in edges.values())
        observed.append(edges[0, 1]-1)
    n = next(fresh)-1
    if t % 2:
        mask |= 1 << n
    return printed(scopes, n), tuple(mask ^ (1 << j) for j in observed[:2])


def hall_controls():
    rng = Random(2708543)
    records = []
    for t, reverse in product((3, 16, 96), (False, True)):
        source, matrix = hall_cycle(t, reverse)
        split = SplitContacts.from_source(source)
        graph, upper = split.prepare({})
        assert split.masters == tuple(range(t)) and len(tuple(independent_indices(upper))) == t
        hull, (found,) = attained_on_matching_components(source, (matrix,), (1, 1), 0)
        assert hull.certified and len(hull.directions) == 1 and hull.contains_zero() != reverse
        assert {split.defects(w) for w in hull.words} == {int(reverse), ((1 << t)-1) ^ int(reverse)}
        assert set(found) == (set() if reverse else {0, 1, 2})
        assert all(not literal_score(source.clauses, w, source.variables) and
                   checksum(w, source.variables, matrix, (1, 1), 0) == r for r, w in found.items())
        if t == 3:
            all_split = {graph.old_word(m) for m in matchings(graph)}
            assert len(all_split) == 2 * 3**t and sum(not split.defects(w) for w in all_split) == (
                0 if reverse else 3**t)
            probed, (sieved,) = attained_by_alias_rank(source, (matrix,), (1, 1), 0, rng,
                                                      rounds=3, rank_budget=1)
            assert probed.directions == hull.directions and set(sieved) == set(found)
        records.append((t, len(source.clauses), len(hull.pivots), len(found)))
    return records


def parity_searches():
    rng = Random(857123)
    checks = 0
    for m in range(1, 5):
        for _ in range(10):
            edges = [(i, m+i) for i in range(m)]
            edges += [(i, m+j) for i, j in product(range(m), repeat=2) if rng.randrange(3)]
            inc = tuple(sum(1 << e for e, pair in enumerate(edges) if v in pair) for v in range(2*m))
            graph = MatchingGraph(tuple(edges), inc, 0, tuple(1 << e for e in range(len(edges))))
            feasible = set(matchings(graph))
            reference, arcs = matching_reference(graph)
            assert reference in feasible and arcs is not None
            for red in [0, *(rng.getrandbits(len(edges)) for _ in range(80))]:
                difference = {choice for choice in feasible if ((choice ^ reference) & red).bit_count() % 2}
                change = odd_alternating_cycle(arcs, red)
                assert (change is None) == (not difference)
                if change is not None:
                    assert reference ^ change in difference
                checks += 1
    return checks


def literal_small():
    rng = Random(418795)
    ranks, residues, pin_count = [], 0, 0
    seen = set()
    for case in range(38):
        n = 4 + case % 4
        scopes = list(combinations(range(1, n+1), 3))
        rng.shuffle(scopes)
        scopes = scopes[:2 + case % min(6, len(scopes)-1)]
        rows = signed_formula(scopes, [rng.randrange(8) for _ in scopes], rng)
        source = read_source(rows, n)
        split = SplitContacts.from_source(source)
        actual = words(rows, n)
        queries = tuple(tuple(rng.getrandbits(n+1) for _ in range(3)) for _ in range(2))
        signs, offset = (1, 2, 2), rng.randrange(3)
        for pins in ({}, {rng.randrange(n): rng.randrange(2)}):
            pin_count += 1
            use = {x for x in actual if all((x >> i) & 1 == b for i, b in pins.items())}
            prepared = split.prepare(pins)
            eligible = set()
            if prepared is not None:
                graph, upper = prepared
                # Enumerate split Boolean words independently of the matching representation.
                raw = words(split.source.clauses, split.source.variables)
                for w in raw:
                    if all((w >> j) & 1 == pins[i] for j, i in enumerate((*range(n), *split.masters))
                           if i in pins):
                        eligible.add(split.defects(w))
            hull, found = attained_by_alias_rank(source, queries, signs, offset, rng, pins=pins, rounds=4)
            assert (hull is None) == (not eligible)
            if hull is not None:
                assert len(tuple(independent_indices(hull.directions))) == len(hull.directions)
                assert all(not literal_score(split.source.clauses, w, split.source.variables) for w in hull.words)
                assert span(hull.origin, hull.directions) == span(hull.origin, [v ^ hull.origin for v in eligible])
                assert all(((v ^ hull.origin) == 0) == all(
                    not ((v ^ hull.origin) >> j) & 1 for j in hull.pivots) for v in eligible)
                ranks.append((len(split.masters), len(hull.directions), len(tuple(independent_indices(upper)))))
                seen.add(hull.certified)
            for matrix, answer in zip(queries, found, strict=True):
                assert set(answer) == {checksum(w, n, matrix, signs, offset) for w in use}
                assert all(x in use and checksum(x, n, matrix, signs, offset) == r for r, x in answer.items())
                residues += len(answer)
    return pin_count, residues, sorted(set(ranks)), seen


def guarded_controls():
    rng = Random(800321)
    corners = tuple(tuple(-(j+1) if a >> j & 1 else j+1 for j in range(3)) for a in range(8))
    outcomes, checks = [], 0
    for rows in ((corners[0],), corners[:-1]+corners[:1], corners):
        model = guarded_three_contact_source(rows, 3)
        source = read_source(model.clauses, model.width)
        split = SplitContacts.from_source(source)
        inactive = split.equal_extension(model.lift())
        assert len(split.masters) == 12*len(rows)+6 and not split.defects(inactive)
        pos, toggles = 0, []
        for group in model.copies:
            if len(group) < 2:
                continue
            closing = model.helpers[pos + len(group)-1]-1
            pos += len(group)
            j = split.masters.index(group[0]-1)
            alias = source.variables+j
            assert [(alias, 1), (group[-1]-1, 0), (closing, 0)] in (
                sorted(p, key=lambda entry: (entry[0] != alias, entry[0] != group[-1]-1))
                for p in split.source.packets)
            assert not ((inactive >> alias) & 1 or (inactive >> closing) & 1)
            toggles.append((j, (1 << alias) | (1 << closing)))
        assert len(toggles) == 4+4*len(rows) and pos == len(model.helpers)
        size = len(toggles)
        choices = list(range(1 << size)) if size <= 8 else [
            0, (1 << size)-1, *(1 << j for j in range(size)), *(rng.getrandbits(size) for _ in range(32))]
        for pattern in choices:
            w, syndrome = inactive, 0
            for i, (j, flip) in enumerate(toggles):
                if pattern >> i & 1:
                    w ^= flip
                    syndrome ^= 1 << j
            assert split.defects(w) == syndrome and not literal_score(split.source.clauses, w, split.source.variables)
            checks += len(split.source.clauses)
        available = {model.lift()}
        for w in words(rows, 3):
            options = [tuple(j for j, lit in enumerate(row) if ((w >> (abs(lit)-1)) & 1) == (lit > 0))
                       for row in rows]
            available.update(model.lift(w, selections=sel) for sel in product(*options))
        assert all(not literal_score(source.clauses, w, model.width) for w in available)
        pair = tuple(min(checksum(w, model.width, q, (1,), 0) for w in available) for q in model.queries())
        outcomes.append((len(rows), len(split.masters), size, len(available), pair))
    assert outcomes[-2:] == [(8, 102, 36, 73, (1, 0)), (8, 102, 36, 1, (1, 1))]
    return checks, outcomes


def guarded_ports(model, source):
    helpers = {h-1 for h in model.helpers}
    ports = {i: {} for i in source.shared}
    for p, packet in enumerate(source.packets):
        helper = next((i for i, _ in packet if i in helpers), None)
        for slot, (i, flip) in enumerate(packet):
            if i in ports:
                role = "logical" if helper is None else "incoming" if flip else "outgoing"
                assert role not in ports[i]
                ports[i][role] = (len(ports[i]), p, slot, helper)
    assert all(set(by_role) == {"logical", "incoming", "outgoing"} for by_role in ports.values())
    start = 2*model.variables+2
    groups = [tuple(i-1 for g in model.copies[base:base+4] for i in g)
              for base in range(start, start+7*len(model.original), 7)]
    assert all(len(group) == 8 for group in groups)
    return ports, groups


def arbitrary_pairing_controls():
    rng = Random(289671)
    corners = tuple(tuple(-(j+1) if bits >> j & 1 else j+1 for j in range(3)) for bits in range(8))
    cases = rows_checked = axes = 0
    for clauses in ((corners[0],), corners, corners[:-1]+corners[:1]):
        model = guarded_three_contact_source(clauses, 3)
        source = read_source(model.clauses, model.width)
        ports, groups = guarded_ports(model, source)
        if len(clauses) == 1:
            # Every possible choice on the eight clause-private triple contacts.
            policies = (dict(zip(groups[0], roles, strict=True))
                        for roles in product(("logical", "incoming", "outgoing"), repeat=8))
        else:
            policies = [{i: role for i in ports} for role in ("logical", "incoming", "outgoing")]
            policies += [{i: rng.choice(("logical", "incoming", "outgoing")) for i in ports} for _ in range(25)]
        for policy in policies:
            singleton = {site: ports[site][role][0] for site, role in policy.items()}
            split = SplitContacts.from_source(source, singletons=singleton)
            inactive = split.equal_extension(model.lift())
            toggles = []
            for group in groups:
                incoming = next((i for i in group if policy[i] == "incoming"), None)
                flips = [(incoming, "incoming")] if incoming is not None else [
                    (group[0], "logical"), (group[6], "logical")]
                raw_delta = defect = 0
                for site, role in flips:
                    _, p, s, _ = ports[site][role]
                    raw_delta |= 1 << split.source.packets[p][s][0]
                    defect |= 1 << split.masters.index(site)
                    if role == "incoming" or policy[site] == "outgoing":
                        _, _, _, helper = ports[site]["incoming"]
                        raw_delta |= 1 << helper
                toggles.append((raw_delta, defect))
            assert len(tuple(independent_indices([d for _, d in toggles]))) == len(clauses)
            selections = [1] if len(clauses) == 1 else [
                (1 << len(clauses))-1, *(1 << j for j in range(len(clauses))), rng.getrandbits(len(clauses))]
            for bits in selections:
                w, expected = inactive, 0
                for j, (delta, defect) in enumerate(toggles):
                    if bits >> j & 1:
                        w ^= delta
                        expected ^= defect
                assert split.defects(w) == expected and not literal_score(split.source.clauses, w, split.source.variables)
                rows_checked += len(split.source.clauses)
            axes += len(toggles)
            cases += 1
    return cases, axes, rows_checked


def physical_controls():
    rng = Random(912530)
    n = 5
    scopes = ((1, 2, 3), (1, 2, 4), (1, 3, 4))
    centers = (1, 2, 1)
    source = read_source(signed_formula(scopes, centers, rng), n)
    assert source.shared == (0,)
    legal = words(source.clauses, n)
    assert legal
    frame = RecordFrame(n, 3, 3)
    family, body = marked_family(frame.bits)
    split = SplitContacts.from_source(source)
    split_old = {w % (1 << n) for w in words(split.source.clauses, split.source.variables)}
    samples, nested_checks = [], 0
    for decorated in (False, True):
        probes = binary_endpoint_probes(family, decorated)[:frame.bits]
        for digit, (matrix, shift) in enumerate((((28, 46, 13), 1), ((21, 63, 22), 2), ((45, 57, 63), 1))):
            signs = (1, 2, 1)
            expect = {checksum(w, n, matrix, signs, shift) for w in legal}
            assert min(expect) == digit and min(checksum(w, n, matrix, signs, shift) for w in split_old) == 0
            assert all((row % (1 << n)).bit_count() >= 3 for row in matrix)
            nested = recoded_predicates(source.clauses, n, matrix, signs, shift)
            for w in range(1 << n):
                pins = tuple(((j+1 if w >> j & 1 else -j-1),) for j in range(n))
                answers = [bool(sat(pins + clauses)) for clauses in nested]
                sat.cache_clear()
                r = checksum(w, n, matrix, signs, shift)
                assert answers == [w in legal and r < 2, w in legal and r == 0]
                nested_checks += len(nested)
            data = frame.encode(source, matrix, signs, shift)
            choices = tuple((data >> j) & 1 for j in range(frame.bits)) + (int(digit == 2), int(digit > 0))
            native = family.native(choices, decorated)
            estimate, hull, found = report_from_alias_endpoints(native.rows, native.row, probes, frame, rng)
            assert hull is not None and set(found) == expect and set(found.values()) <= legal
            old_count = len(family.source(choices))
            assert sum(estimate >= c for c in fixed_category_cuts(native, old_count, body)) == digit
            opt = Fraction(body * (0, 97, 128)[digit], 128*8)
            edit = native.rows >> 32
            lo = (4*len(native.invert) + 2*opt - edit) / native.rows
            hi = (4*len(native.invert) + 2*opt + 7*edit + 2*(old_count+4*opt/3)/369
                  + Fraction(old_count, 1 << 65)) / native.rows
            assert max(abs(estimate-v) for v in (lo, hi)) <= ACCURACY
            samples.append((native.rows, digit))
    return samples, nested_checks


if __name__ == "__main__":
    print("parity searches", parity_searches(), flush=True)
    print("rank-one signed cycles", cycles(), flush=True)
    print("unattained zero in the exact hull", phantom(), flush=True)
    print("extensive Gaussian rank on the Hall cycles", hall_controls(), flush=True)
    print("literal pins and attained checksums", literal_small(), flush=True)
    print("guarded independent defects", guarded_controls(), flush=True)
    print("arbitrary triple-contact pairing", arbitrary_pairing_controls(), flush=True)
    print("complete physical records", physical_controls(), flush=True)
