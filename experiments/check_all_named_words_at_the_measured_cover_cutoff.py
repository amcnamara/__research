"""Check regular three-set systems, all retained exterior states and both sides of a strict native cutoff."""

from collections import Counter
from math import ceil
from fractions import Fraction

import networkx as nx
import numpy as np

from check_registered_cyclic_planar_sat_words import checked_repeated_words
from check_sat_loss_at_five_row_junctions import print_native
from check_signed_cover_samples_on_original_sat_prisms import RepeatedRows
from exact_cover_at_the_native_cutoff_of_measured_sat_lanes import MeasuredCoverLanes
from normalizing_unobserved_sites_on_numbered_sat import NormalizedMeasuredPrint
from planar_independent_sets_in_named_buffered_sat_reference_words import independent_set_print, triangle_rich_cubic


CASES = (
    ((0, 1, 5), (0, 2, 5), (0, 3, 4), (1, 4, 7), (1, 6, 8),
     (2, 5, 7), (2, 6, 8), (3, 4, 8), (3, 6, 7)),
    ((0, 1, 3), (0, 1, 8), (0, 4, 7), (1, 2, 7), (2, 3, 5),
     (2, 5, 8), (3, 4, 6), (4, 6, 8), (5, 6, 7)),
)


class RegularCover:
    def __init__(self, elements, triples):
        self.elements = elements
        self.triples = tuple(tuple(t) for t in triples)
        if elements <= 0 or elements % 3 or any(len(t) != 3 or len(set(t)) != 3 for t in self.triples):
            raise ValueError("expected proper triples on a universe of size 3q")
        if Counter(v for t in self.triples for v in t) != Counter({i: 3 for i in range(elements)}):
            raise ValueError("every element must have exactly three occurrences")
        self.size = len(self.triples)
        self.pairs = 0
        self.rows = [(tuple(i for i, t in enumerate(self.triples) if v in t), 1)
                     for v in range(elements)]

    def counts(self, mask):
        return [sum((mask >> i) & 1 for i in terms) for terms, _ in self.rows]


def one_extra_private_assignment(decorated):
    anchor, last, (block,) = print_native([(1, 2, 3)], decorated)
    private = np.arange(1 << (last - anchor), dtype=np.int32)
    result = {}
    for public in range(16):
        words = public | (private << anchor)
        loss = np.zeros(len(words), dtype=np.int16)
        for row in block:
            truth = np.zeros(len(words), dtype=np.int8)
            for v in row:
                truth |= ((words >> (abs(v) - 1)) & 1) ^ int(v < 0)
            loss += 1 - truth
        best = int((public & 7) == 0)
        assert int(loss.min()) == best
        result[public] = int(private[np.flatnonzero(loss == best + 1)[0]])
    print("private assignments, sign and shared anchor cases", 16 * len(private), len(result), flush=True)
    return result


def edit_pinned_private_rows(native, word, pinned, changes, replacements):
    """One unit on each of distinct unrepeated triples; keep every shared named bit."""
    result = word.copy()
    anchor = 1 + max(abs(v) for row in native.source for v in row)
    stride = 13 if native.decorated else 10
    eligible = {p for p, mask in zip(native.checks.pivots, native.rows, strict=True)
                if not mask & ~pinned}

    def value(v):
        name = native.mapping[abs(v)]
        return word[abs(name)] ^ int(name < 0) ^ int(v < 0)

    used = 0
    for i, row in enumerate(native.source):
        if used == changes:
            break
        if not any(abs(v) in eligible for v in row):
            continue
        key = (value(anchor) << 3) | sum(value(v) << j for j, v in enumerate(row))
        assignment = replacements[key]
        for j in range(stride):
            name = native.mapping[anchor + i * stride + j + 1]
            result[abs(name)] = ((assignment >> j) & 1) ^ int(name < 0)
        used += 1
    assert used == changes
    return result


def literal_pair(case, repetitions, words, expected):
    pivots, _, clauses, costs = checked_repeated_words(
        case.native, case.fiber.pinned, repetitions, words)
    assert (pivots, costs) == (14345, expected)
    return 2 * clauses


def physical(decorated):
    graph, _ = triangle_rich_cubic(nx.MultiGraph([(0, 1)] * 3))
    case = independent_set_print(graph, decorated, repeats=1, seed=92113 + decorated)
    layout = MeasuredCoverLanes(case.native.printed)
    repeats = 2 * len(layout.graph) + 31
    scoring = RepeatedRows(case, repeats)
    cutoff = Fraction(45 * scoring.pivots, 16)
    last_pass = ceil(cutoff) - 1
    plus_one = one_extra_private_assignment(decorated)
    assert last_pass == 40345 and repeats == 107
    common = None
    checked_rows = 0
    for i, triples in enumerate(CASES):
        system = RegularCover(9, triples)
        ev = layout.compile(system, single_sites=True)
        legal = {m for m in range(1 << system.size) if all(c & 1 for c in system.counts(m))}
        assert legal == ({52, 103, 428, 511}, {271, 316, 460, 511})[i]
        raw = NormalizedMeasuredPrint(case.native.printed, layout.pins, ev.observations, repeats=repeats)
        assert len(raw.free) == 2
        assert len(raw.echelon) == len(raw.variables) - 2
        assert max(len(r) for r, _ in ev.observations) == 3
        assert max(Counter(v for row, _ in ev.observations for v in row).values()) == 3
        obtained = {}
        words = []
        costs = []
        for j in range(1 << len(raw.free)):
            exterior = raw.exterior(j)
            word = raw.complete(exterior)
            assert all(word[v] == b for v, b in layout.pins.items())
            assert all(sum(word[v] for v in row) % 2 == b for row, b in ev.observations)
            features = ev.read(word)
            assert features[system.size:] == ev.padding
            mask = sum(b << j for j, b in enumerate(features[:system.size]))
            price = raw.price(exterior)
            assert price == scoring.price(word)[1] == repeats * (ev.base + 2 * mask.bit_count())
            assert mask not in obtained
            obtained[mask] = price, word
            assert (price < cutoff) == all(c == 1 for c in system.counts(mask))
            words.append(word)
            costs.append(price)
        assert set(obtained) == legal
        for start in (0, 2):
            checked_rows += literal_pair(case, repeats, words[start:start + 2], tuple(costs[start:start + 2]))
        if common is None:
            common = obtained[511][1]
        assert obtained[511][1] == common
        winner = raw.passing_word()
        assert (winner is not None) == (i == 0)
        if winner is not None:
            price = scoring.price(winner)[1]
            assert price == 40232
            pair = [edit_pinned_private_rows(raw.native, winner, case.fiber.pinned,
                                             target - price, plus_one)
                    for target in (last_pass, last_pass + 1)]
            assert ev.read(pair[0]) == ev.read(pair[1]) == ev.read(winner)
            assert all(w.keys() == winner.keys() and all(w[abs(v)] == winner[abs(v)]
                       for v in raw.names) for w in pair)
            assert [scoring.price(w)[1] for w in pair] == [last_pass, last_pass + 1]
            checked_rows += literal_pair(case, repeats, pair, (last_pass, last_pass + 1))
        print("decorated, incidence instance, raw rank/nullity, normalized costs, cutoff, common word cost",
              decorated, i, (len(raw.echelon), len(raw.free)),
              sorted((m, p) for m, (p, _) in obtained.items()), cutoff, obtained[511][0], flush=True)
    return checked_rows


if __name__ == "__main__":
    print("original numbered clause evaluations", sum(physical(d) for d in (False, True)))
