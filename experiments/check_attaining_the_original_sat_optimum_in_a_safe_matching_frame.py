"""Test word-to-frame transport against unrestricted old optima and the original native printers."""

from collections import Counter
from itertools import combinations, product
from random import Random

import networkx as nx

from binary_fork_projection_on_numbered_sat import projected_service_word
from binary_low_services_on_numbered_sat import BinaryLowSource, service_table
from check_articulation_service_words_on_binary_low_sat import fork_holes, scope_rules
from check_binary_fork_projection_on_numbered_sat import two_link_rows
from check_binary_low_services_on_signed_sat_covers import literal_loss, make_rows
from check_odd_right_labels_on_the_zero_noise_folded_sat_test import contradictory_source
from check_ring_reprints_with_only_binary_low_scopes import scope_check
from check_sat_loss_at_five_row_junctions import print_native
from reframing_safe_matching_on_two_signed_sat_regions import signed_rows
from replaying_cut_orientations_on_the_numbered_folded_quotient import lift_literal_word
from transporting_old_sat_words_to_safe_matching_frames import FrameTransport
from variable_rings_with_only_binary_low_scopes import binary_ring_reprint


def local_slots():
    profiles = {}
    repairs = 0
    for excluded in combinations(range(8), 3):
        for bad in excluded:
            assert any(bad ^ (1 << j) not in excluded for j in range(3))
            repairs += 1
        for active, wanted in product(range(8), repeat=2):
            table = service_table(excluded, active, wanted)
            key = (table.slots, table.fork, tuple(sorted(table.witnesses)))
            covers = profiles.setdefault(key, set())
            covers.update(active & ~(corner ^ wanted) for corner in range(8) if corner not in excluded)
    safe = direct = 0
    for (slots, fork, valid), covers in profiles.items():
        placements = []
        for placed in product((0, 1, 2, 4), repeat=len(slots)):
            used = [port for port in placed if port]
            if len(set(used)) != len(used) or any(p & ~s for p, s in zip(placed, slots)):
                continue
            placements.append((placed, sum(used)))
        representable = {mask for _, mask in placements}
        assert representable <= set(valid)
        if not fork:
            assert covers <= representable
        for placed, held in placements:
            for i, port in product(range(len(slots)), (1, 2, 4)):
                if placed[i] or not slots[i] & port:
                    continue
                assert held | port in valid
                safe += 1
            if 0 not in placed:
                continue
            for served in covers:
                if held & ~served:
                    continue
                for port in (1, 2, 4):
                    if served & port and not held & port:
                        assert held | port in representable
                        assert not fork or held == 0
                        direct += 1
    return len(profiles), repairs, safe, direct


def checked(rows, system, seed):
    result = system.from_word(seed)
    renamed = BinaryLowSource(signed_rows(Counter(rows), result.names))
    raw = renamed.match({})
    actual = renamed.fit().word
    assert set(map(abs, result.names.values())) == set(range(1, len(seed)+1))
    assert {v: raw[abs(k)] ^ (k < 0) for v, k in result.names.items()} == result.initial_word
    assert {v: actual[abs(k)] ^ (k < 0) for v, k in result.names.items()} == result.default_word
    prices = [literal_loss(rows, w) for w in (seed, result.legalized, result.initial_word, result.default_word)]
    assert all(a >= b for a, b in zip(prices, prices[1:]))
    assert system.passing_lows(result.legalized) <= system.passing_lows(result.initial_word)
    return result, prices


def finite_models():
    rng = Random(159871)
    holes = list(combinations(range(8), 3))
    tested = Counter()
    for _ in range(16):
        rules = []
        for i in range(3):
            corner, spare = rng.randrange(8), rng.randrange(3)
            rules.append((tuple(range(3*i+1, 3*i+4)), (corner, corner ^ (1 << spare))))
        for i in range(3):
            rules.append((tuple(range(i+1, 10, 3)), rng.choice(holes)))
        rows = make_rows(rules)
        system = FrameTransport(Counter(rows))
        raw_opt = framed_opt = len(rows)
        for bits in product((0, 1), repeat=9):
            seed = dict(enumerate(bits, 1))
            result, prices = checked(rows, system, seed)
            raw_opt = min(raw_opt, prices[0])
            framed_opt = min(framed_opt, prices[-1])
            tested["seeds"] += 1
            tested["repaired highs"] += result.repairs
            tested["retuned highs"] += result.high_changes
            tested["strict improvements"] += prices[-1] < prices[0]
        assert raw_opt == framed_opt
    bad = [((1, 2, 3), (0, 4)), ((4, 5, 6), (0, 4)), ((7, 8, 9), (0, 4)),
           ((1, 2, 4), (1, 2, 7)), ((3, 7, 8), (1, 2, 7)), ((5, 6, 9), (1, 2, 7))]
    try:
        FrameTransport(Counter(make_rows(bad)))
    except ValueError as error:
        assert "simple cubic" in str(error)
    else:
        raise AssertionError("a repeated low-high neighbor must be rejected")
    return tested


def prescribed_word():
    edges = list(combinations(range(4), 2))
    holes = {h: fork_holes(0) if h < 3 else (0, 1, 7) for h in range(4)}
    rules = scope_rules(edges, holes)
    rows = make_rows(rules)
    system = FrameTransport(Counter(rows))
    active = rules[len(edges):len(edges)+4]
    legal = [sorted(set(range(8))-set(excluded)) for _, excluded in active]
    ranks = Counter()
    for corners in product(*legal):
        word = dict.fromkeys(system.sites, 0)
        for (scope, _), c in zip(active, corners):
            word.update((v, c >> j & 1) for j, v in enumerate(scope))
        if literal_loss(rows, word):
            continue
        result, prices = checked(rows, system, word)
        assert result.maximum_size == 5 and prices == [0, 0, 0, 0]
        ranks[result.compatible_size] += 1
        if corners == (6, 1, 6, 2):
            assert result.compatible_size == 4 and result.initial_word != word and result.high_changes
    assert ranks == {4: 1, 5: 5}
    return ranks


def long_transfers():
    """Arbitrary seeds on signed cubic active graphs exercise long paths and private augmentations."""
    rng = Random(62259)
    totals = Counter()
    for half in (3, 4, 7, 11):
        edges = [(j, (j+1) % (2*half)) for j in range(2*half)] + [(j, j+half) for j in range(half)]
        for run in range(24):
            holes = {h: (0, 1, 7) if rng.randrange(3) == 0 else fork_holes(rng.randrange(3))
                     for h in range(2*half)}
            rows = make_rows(scope_rules(edges, holes), seed=run+409)
            system = FrameTransport(Counter(rows))
            for _ in range(8):
                seed = {v: rng.randrange(2) for v in sorted(system.sites)}
                result, _ = checked(rows, system, seed)
                totals["seeds"] += 1
                totals["private augmentations"] += result.private_augmentations
                totals["ownership transfers"] += result.ownership_transfers
                totals["retuned highs"] += result.high_changes
                totals["largest rank gain"] = max(totals["largest rank gain"],
                                                   result.maximum_size-result.compatible_size)
    assert totals["private augmentations"] and totals["largest rank gain"] >= 3
    return totals


def ring_controls():
    no = tuple(contradictory_source())
    yes = tuple((1, 2, 3) if row == (-1, -2, -3) else row for row in no)
    reports = []
    rng = Random(271573)
    for original, expected in ((no, 1), (yes, 0)):
        enc = binary_ring_reprint(original)
        names = scope_check(enc)
        system = FrameTransport(Counter(enc.rows))
        opt = min((literal_loss(original, dict(zip(sorted(enc.rings), bits))), bits)
                  for bits in product((0, 1), repeat=len(enc.rings)))
        assert opt[0] == expected
        full = enc.extend(dict(zip(sorted(enc.rings), opt[1])))
        result, prices = checked(enc.rows, system, full)
        assert prices[-1] == expected
        # The old NO is unsatisfiable and the ring decoder sends every zero word to an old zero word.
        assert literal_loss(original, enc.decode(result.initial_word)) <= 2*prices[-2]
        controls = []
        for _ in range(24):
            random_seed = {v: rng.randrange(2) for v in sorted(names)}
            _, new = checked(enc.rows, system, random_seed)
            assert new[-1] >= expected
        for decorated in (False, True):
            _, _, blocks = print_native(enc.rows, decorated)
            printed = [tuple(reversed(row)) for block in blocks for row in block]
            rng.shuffle(printed)
            ids = {abs(v): abs(v) for row in printed for v in row}
            for raw in (result.initial_word, result.default_word):
                word, price = lift_literal_word(printed, enc.rows, decorated, ids, raw, expected)
                assert word.keys() == ids.keys() and price == literal_loss(printed, word) == expected
            controls.append((len(printed), expected))
        reports.append((len(enc.rows), result.compatible_size, result.maximum_size, controls))
    return reports


def projected_seeds():
    answers = []
    for exact_one in (False, True):
        rows = two_link_rows(nx.cubical_graph(), exact_one=exact_one)
        seed = projected_service_word(rows)
        system = FrameTransport(Counter(rows))
        result, prices = checked(rows, system, seed)
        assert system.source.fit().failed == 4 and result.initial_word == seed
        assert result.compatible_size == result.maximum_size == 44 and prices == [0, 0, 0, 0]
        answers.append((len(rows), result.compatible_size, result.high_changes, prices[-1]))
    return answers


if __name__ == "__main__":
    print("Distinct local slot profiles, one-bit repairs, protected slot additions and private rematches",
          local_slots(), flush=True)
    print("Every nine-site input word and unrestricted optima", finite_models(), flush=True)
    print("Compatible ranks of all six perfect K4 words", prescribed_word(), flush=True)
    print("Growing unsigned-path transfers and competing private repairs", long_transfers(), flush=True)
    print("Published same-scope ring pair, unsigned ranks and literal native optima", ring_controls(), flush=True)
    print("Two supplied projected seeds on the joined cubic double-link sources", projected_seeds(), flush=True)
