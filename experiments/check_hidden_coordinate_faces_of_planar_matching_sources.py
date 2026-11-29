"""Check the single-face reduction on actual ternary clauses and ordinary full-width records."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from random import Random

from affine_physical_xor_path import AffineSystem
from check_certified_dual_distance_on_a_signed_matching_source import extend_xors, literal_score
from check_physical_gibbs_comparisons_on_signed_matching_sources import marked_family
from constructing_consistent_matchings import gf2_rank
from equality_of_recoded_physical_measurement_replies import recoded_predicates
from hidden_coordinate_faces_of_planar_matching_sources import (
    HiddenMatchingFace, mask, ordinary_parity_query, read_isolated_path, zero_port)
from mask_only_estimates_for_sparse_physical_checks import digit_intervals
from physical_gibbs_categories_in_the_endpoint_names import binary_endpoint_probes, fixed_category_cuts, read_endpoint_word
from physical_gibbs_comparisons_on_signed_matching_sources import checksum, exact_one_rows, matching_graph, read_source
from three_gibbs_levels_on_adjacent_sat_restrictions import ACCURACY


def pad_control():
    printed = tuple(row for scope in zero_port(1, 2, 3, 4, 5) for row in exact_one_rows(scope))
    assert [w for w in range(32) if not literal_score(printed, w, 5)] == [0]
    return 32 * len(printed)


def graph_words(source):
    """Read the formula, recognize uniquely filled paddings, then enumerate its actual perfect matchings."""
    parsed = read_source(tuple(source.clauses()), source.width)
    assert not parsed.shared
    contacts = Counter(i for packet in parsed.packets for i, _ in packet)
    assert len(contacts) == source.width and set(contacts.values()) == {2}
    centers = {}
    for packet in parsed.packets:
        negative = [site for site, flip in packet if flip]
        if len(negative) == 1:
            centers[negative[0]] = tuple(i for i, flip in packet if not flip)
    zeros = {}
    for z, (x, y) in centers.items():
        if x in centers and y in centers and centers[x] == centers[y]:
            zeros.update(dict.fromkeys((z, x, y, *centers[x]), 0))
    assert zeros
    graph = matching_graph(parsed, zeros)
    assert graph is not None
    full = (1 << len(graph.edges)) - 1
    words = set()

    def descend(remaining, covered, selected):
        candidates = [inc & remaining for j, inc in enumerate(graph.incident) if not (covered >> j & 1)]
        if not candidates:
            word = graph.old_word(selected)
            assert word not in words
            words.add(word)
            return
        choices = min(candidates, key=int.bit_count)
        while choices:
            bit = choices & -choices
            choices ^= bit
            a, b = graph.edges[bit.bit_length() - 1]
            descend(remaining & ~(graph.incident[a] | graph.incident[b]),
                    covered | (1 << a) | (1 << b), selected | bit)

    descend(full, 0, 0)
    return words


def cycle_length(source, first, second):
    changed = first ^ second
    ends = defaultdict(list)
    for i, scope in enumerate(source.scopes):
        for v in scope:
            if changed >> (abs(v) - 1) & 1:
                ends[abs(v)].append(i)
    neighbors = defaultdict(list)
    for a, b in ends.values():
        neighbors[a].append(b)
        neighbors[b].append(a)
    assert set(map(len, neighbors.values())) == {2}
    stack, seen = [next(iter(neighbors))], set()
    while stack:
        v = stack.pop()
        if v not in seen:
            seen.add(v)
            stack.extend(neighbors[v])
    assert len(seen) == len(neighbors) == changed.bit_count()
    return len(seen)


def matching_controls():
    rng = Random(247933)
    observations = []
    pin_counts = draws = words_checked = 0
    for pads, repeats, target in ((0, 1, 7), (0, 3, 7), (0, 3, 0), (3, 1, 5)):
        source = HiddenMatchingFace(((1, 2, 3),), 3, pads=pads, repeats=repeats,
                                    hash_rows=tuple((1 << j, target >> j & 1) for j in range(3)))
        actual = graph_words(source)
        chosen = [range(len(g)) for g in source.deltas]
        assert {source.fallback} | {source.path_word(p) for p in product(*chosen)} == actual
        assert len(actual) == source.base_count == 1 + 56 * 2**pads
        rows = tuple(source.clauses())
        assert all(not literal_score(rows, w, source.width) for w in actual)
        words_checked += len(actual) * len(rows)
        accepted = {w for w in actual if not any((w & r).bit_count() % 2 for r in source.observations)}
        assert len(accepted) == 1 + (2**pads if target else 0)
        pins, bits = source.face_pins(target if target else None)
        assert {w for w in actual if w & pins == bits} == accepted
        face = source.pinned_routes(pins, bits)
        assert face.count() == len(accepted)
        for _ in range(32):
            assert face.draw(source, rng) in accepted
            draws += 1
        for _ in range(16):
            test = mask(rng.sample(range(1, source.width + 1), 9))
            values = rng.choice(sorted(actual)) & test if rng.randrange(2) else rng.getrandbits(source.width) & test
            count = sum(w & test == values for w in actual)
            restrictions = source.pinned_routes(test, values)
            assert restrictions.count() == count
            if count:
                assert restrictions.draw(source, rng) & test == values
            pin_counts += 1
        aff = gf2_rank([w ^ source.fallback for w in accepted])
        assert aff == (pads + 1 if target else 0)
        system = AffineSystem(source.width, [(r, 0) for r in source.observations], {})
        distance = min(map(len, source.observed))
        assert len(source.observations) == system.rank and system.distance_from_bases(source.bases()) == distance
        assert distance == min(sum(r for i, r in enumerate(source.observations) if u >> i & 1).bit_count()
                               for u in range(1, 1 << system.rank))
        cycle = cycle_length(source, source.fallback, source.lift(target)) if target else 0
        observations.append((source.width, len(rows), len(actual), len(accepted), aff, distance, cycle))
    return observations, words_checked, pin_counts, draws


def general_formula():
    """Inputs with repeated literals across signed clauses and rectangular, possibly singular hashes."""
    rng = Random(192830)
    accepted = isolated = checked = 0
    for _ in range(45):
        n = rng.randrange(3, 7)
        clauses = tuple(tuple(v * rng.choice((-1, 1)) for v in rng.sample(range(1, n + 1), 3))
                        for _ in range(rng.randrange(1, 8)))
        hashes = tuple((rng.getrandbits(n), rng.randrange(2)) for _ in range(rng.randrange(n + 2)))
        source = HiddenMatchingFace(clauses, n, hash_rows=hashes, repeats=rng.choice((1, 3)))
        old = [w for w in range(1 << n) if not literal_score(clauses, w, n) and
               all((w & r).bit_count() % 2 == b for r, b in hashes)]
        assert [w for w in range(1 << n) if source.verify(w)] == old
        checked += 1 << n
        accepted += len(old)
        if len(old) <= 1:
            isolated += 1
            pins = source.face_pins(old[0] if old else None)
            assert source.pinned_routes(*pins).count() == 1 + len(old)
    large = HiddenMatchingFace(tuple((j + 1, j + 2, j + 3) for j in range(0, 12, 3)), 12,
                               hash_rows=tuple((1 << i, 1) for i in range(4)), repeats=21)
    system = AffineSystem(large.width, [(r, 0) for r in large.observations], {})
    distance = system.distance_from_bases(large.bases())
    assert distance == min(map(len, large.observed)) == 42
    assert F((1 << system.rank) - 1, 1 << distance) < F(1, 1 << 24)
    assert large.verify((1 << 12) - 1)
    return checked, accepted, isolated, (system.rank, distance, large.width)


def exact_queries():
    comparisons = singles = 0
    n, w0 = 3, 5
    for difference in range(1, 1 << n):
        w1 = w0 ^ difference
        for sign, offset in product((1, 2), range(3)):
            def high(row, word):
                return int(checksum(word, n, (row,), (sign,), offset) == max(offset, (offset + sign) % 3))
            losses = single_losses = useful = 0
            hist = Counter()
            for r, delta, shift in product(range(1 << (n + 1)), range(1 << (n + 1)), range(2)):
                s = r ^ (delta if shift else 0)
                left, right = high(r, w0), high(s, w0)
                a, b = left * high(r, w1), right * high(s, w1)
                effective = ((r if left else 0) ^ (s if right else 0)) & ((1 << n) - 1)
                error = left ^ right ^ a ^ b
                assert error == ((effective & difference).bit_count() % 2)
                assert left ^ a == (((r if left else 0) & difference).bit_count() % 2)
                losses += error
                single_losses += left ^ a
                if shift and (left or right):
                    hist[effective] += 1
                    useful += 1
                comparisons += 1
                singles += 1
            total = 2 * 4**(n + 1)
            assert F(losses, total) == F(3, 16) and F(single_losses, total) == F(1, 4)
            assert F(useful, total) == F(3, 8) and set(hist.values()) == {useful >> n}
    return singles, comparisons


def complete_predicates(source, raw, row, sign, offset, observed, nested):
    width, with_observations = extend_xors(source.width, raw, source.observations)
    assert not literal_score(observed, with_observations, width)
    digit = checksum(raw, source.width, (row,), (sign,), offset)
    binary = ((raw | (1 << source.width)) & row).bit_count() % 2
    site = width + 1
    only = (row % (1 << source.width)) | (1 << (site - 1))
    last, bits = extend_xors(site, with_observations | (binary << (site - 1)), [only])
    bits |= (1 << (last + 3 + offset)) | (1 << (last + 6 + digit))
    assert [not literal_score(clauses, bits, last + 9) for clauses in nested] == [digit < 2, digit == 0]
    return sum(map(len, nested))


def physical_records():
    rng = Random(871249)
    family, body = marked_family(2)
    rows_checked = 0
    readings = []
    for target in (7, 0):
        source = HiddenMatchingFace(((1, 2, 3),), 3,
                                    hash_rows=tuple((1 << j, target >> j & 1) for j in range(3)), repeats=3)
        observed = source.observed_formula()
        solutions = [source.fallback] + ([source.lift(target)] if target else [])
        fixed, changed = source.dense_pair()
        assert min(checksum(w, source.width, (fixed,), (1,), 0) for w in solutions) == 1
        assert min(checksum(w, source.width, (changed,), (1,), 0) for w in solutions) == int(not target)
        queries = [(fixed, 1, 0), (changed, 1, 0)]
        for _ in range(6):
            queries.append((rng.getrandbits(source.width + 1), rng.choice((1, 2)), rng.randrange(3)))
        for j, (row, sign, offset) in enumerate(queries):
            nested = recoded_predicates(observed, source.width, (row,), (sign,), offset)
            for w in solutions:
                rows_checked += complete_predicates(source, w, row, sign, offset, observed, nested)
            trit = min(checksum(w, source.width, (row,), (sign,), offset) for w in solutions)
            tag = j % 4
            for decorated in (False, True):
                native = family.native((tag & 1, tag >> 1, int(trit == 2), int(trit > 0)), decorated)
                probes = binary_endpoint_probes(family, decorated)
                assert read_endpoint_word(native.row, probes[:2]) == tag
                assert read_endpoint_word(native.row, probes[2:]).bit_count() == trit
                midpoint = sum(digit_intervals(native.rows, len(native.invert), sum(native.invert))[trit], F(0)) / 2
                assert sum(midpoint >= cut for cut in fixed_category_cuts(native, body + 1, body)) == trit
                opt = F(body * (0, 97, 128)[trit], 128 * 8)
                low = (4 * len(native.invert) + 2 * opt) / native.rows
                high = low + (2 * (body + 1 + 4 * opt / 3) / 369 + F(body + 1, 1 << 65)) / native.rows
                assert max(abs(low - midpoint), abs(high - midpoint)) <= ACCURACY
                readings.append((native.rows, trit))
    return rows_checked, len(readings), sorted(set(readings))


def noisy_readout():
    source = HiddenMatchingFace(((1, 2, 3),), 3, hash_rows=((1, 1), (2, 0), (4, 1)), repeats=1)
    first, second = source.fallback, source.lift(5)
    counts = []
    for pair in (False, True):
        rng = Random(95281 + pair)
        calls = 0

        def report(records, sign, offset):
            nonlocal calls
            calls += 1
            categories = [min(checksum(w, source.width, (r,), (sign,), offset) for w in (first, second))
                          for r in records]
            corrupt = rng.randrange(16) == 0
            if pair:
                return (categories[0] != categories[1]) ^ corrupt
            return ((offset + (offset + sign) % 3) - categories[0]) if corrupt else categories[0]

        for _ in range(32):
            d = rng.getrandbits(source.width)
            records, sign, offset, baseline = ordinary_parity_query(source.width, first, d, pair, rng)
            labels = [min(checksum(w, source.width, (r,), (sign,), offset) for w in (first, second))
                      for r in records]
            bit = (labels[0] != labels[1]) if pair else (labels[0] == max(offset, (offset + sign) % 3))
            assert bit ^ baseline == ((d & (first ^ second)).bit_count() % 2)
        assert read_isolated_path(source, report, rng, F(7, 8), pair=pair) == (1, 0, 1)
        counts.append(calls)
    return counts


if __name__ == "__main__":
    print("uniquely forced zero padding, literal checks", pad_control())
    print("planar matchings, hidden face sizes, path cycles, original rows, pins and draws", matching_controls())
    print("old words, verified paths, isolated controls and large pivot packing", general_formula())
    print("literal ordinary single categories and pair comparisons", exact_queries())
    print("nested signed rows, complete calibrated Gibbs records and observed categories", physical_records())
    print("noisy single and pair numerical calls to recover verified 101", noisy_readout())
