"""Count the passing named preimages of a fixed pin frame on the two-vertex print."""

from collections import Counter
from fractions import Fraction
from itertools import product
from random import Random

import networkx as nx
import numpy as np

from check_amplified_named_sat_words_from_reversible_preparations import literal_loss
from check_few_field_draws_from_original_numbered_sat_stars import physical_pins
from few_field_draws_from_numbered_ornamented_sat_stars import NumberedFewFieldSAT
from planar_independent_sets_in_named_buffered_sat_reference_words import independent_set_print
from pricing_observed_planar_sat_frames_at_the_native_verifier import ObservedFramePrices


def lane_tables(reader, frame):
    _, (left, right), ends, _ = next(t for t in reader.tables if t[0] == 0)
    lanes = [{site: j for j, (site, _) in enumerate(end)} for end in ends]
    predicates = [None]*3
    repeats = [0]*3
    for kind, groups, ends, weight in reader.tables:
        if kind == 2:
            continue
        bank = []
        table = [None]*30
        which = 0 if groups[0] == left else 1
        target = 0 if kind == 0 else 1+which
        for j, ((i, a), (k, b)) in enumerate(zip(*ends, strict=True)):
            lane = lanes[which][i]
            if kind == 0:
                assert groups == (left, right) and lanes[1][k] == lane
            bank.append((j // 15) ^ (lane // 15))
            values = []
            for x, y in product(range(2), repeat=2):
                u, v = ((x, y) if kind == 0 else ((x, y)[which], (frame >> k) & 1))
                values.append((u ^ a) & (v ^ b))
            table[lane] = tuple(values)
        assert len(set(bank)) == 1 and None not in table
        if predicates[target] is None:
            predicates[target] = table
        assert predicates[target] == table
        repeats[target] += weight
    return [reader.bundles[i] for i in (left, right)], list(zip(*predicates, strict=True)), repeats


def half_counts(lanes):
    states = Counter({(0, 0, 0, 0, 0): 1})
    for pair, first, second in lanes:
        after = Counter()
        for (px, py, a, b, c), mult in states.items():
            for choice in range(4):
                after[px ^ (choice >> 1), py ^ (choice & 1), a+pair[choice],
                      b+first[choice], c+second[choice]] += mult
        states = after
    assert sum(states.values()) == 4**len(lanes)
    return states


def exact_passage(reader, frame):
    """Every pair of physical bank configurations is counted at its true multiplicity."""
    groups, lanes, repeats = lane_tables(reader, frame)
    left, right = half_counts(lanes[:15]), half_counts(lanes[15:])
    p = sum(reader.multiplicities)
    pinned = reader.prices(frame).actual[2]
    accepted, totals = Counter(), Counter()
    for sx, sy in product(range(2), repeat=2):
        right_items = [(s[2:], m) for s, m in right.items() if s[:2] == (sx, sy)]
        counts = np.array([s for s, _ in right_items], dtype=np.int64)
        ways = np.array([m for _, m in right_items], dtype=np.int64)
        for (x, y, a, b, c), m in left.items():
            costs = pinned + np.minimum((a,b,c), counts) @ repeats
            key = x ^ sx, y ^ sy
            accepted[key] += m*int(ways[16*costs < 45*p].sum())
            # Accumulate in Python integers to allow a full score moment above 2^63.
            totals[key] += m*int(ways @ costs)
    rates = []
    for signs in product(range(2), repeat=2):
        word = frame
        for mask, sign in zip(groups, signs, strict=True):
            if (word & mask).bit_count() % 2 != sign:
                word ^= mask & -mask
        expected = sum(reader.prices(word).conditional)
        assert Fraction(totals[signs], 1 << 58) == expected
        rates.append(Fraction(accepted[signs], 1 << 58))
    return rates


def main():
    graph = nx.MultiGraph()
    graph.add_edges_from([(0, 1)]*3)
    for decorated in (False, True):
        case = independent_set_print(graph, decorated, seed=193114+decorated)
        pins = physical_pins(case, case.frame(0, Random(31341)))
        raw = case.native.printed
        receiver = NumberedFewFieldSAT(raw)
        frame = receiver.read_pins(pins)
        reader = ObservedFramePrices.received(receiver)
        before = exact_passage(reader, frame)
        aligned = reader.section(frame, adjust_pins=True)
        after = exact_passage(reader, aligned)
        assert all(0 < p < 1 for p in before+after)
        assert max(before) < min(after)
        for x in (frame, reader.section(frame), aligned):
            loss, physical = receiver.native.complete(x)
            assert loss == sum(reader.prices(x).actual) == literal_loss(raw, physical, set(physical))
        print("exact P251 named passing counts / 2^58", decorated, len(raw), "observed",
              [int(p*(1 << 58)) for p in before], "aligned", [int(p*(1 << 58)) for p in after],
              "intervals", [float(q) for q in (min(before), max(before), min(after), max(after))], flush=True)


if __name__ == "__main__":
    main()
