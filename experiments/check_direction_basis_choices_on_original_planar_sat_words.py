"""Price two choices of measured planar SAT sites on the same original clauses."""

from fractions import Fraction
from random import Random

import networkx as nx

from check_extensive_measured_lane_constraints_on_planar_sat_stars import layers_of_received_pairs
from check_registered_cyclic_planar_sat_words import checked_repeated_words
from exchanging_equally_measured_sites_on_a_planar_sat_word import exchanged_exterior
from joining_cyclic_planar_sat_piece_interfaces import NumberedCyclicSAT
from planar_independent_sets_in_named_buffered_sat_reference_words import independent_set_print, triangle_rich_cubic
from pricing_observed_planar_sat_frames_at_the_native_verifier import ObservedFramePrices
from repairing_measured_named_planar_sat_words import MeasuredNativeRepair


def physical_name(native, site):
    return native.mapping[native.sites[site]]


def measurement(native, literals, false_parity):
    sites = []
    rhs = false_parity
    for site, sign in literals:
        name = physical_name(native, site)
        sites.append(abs(name))
        rhs ^= int(name < 0) ^ 1 ^ sign
    return tuple(sites), rhs


def xor_rows(a, b):
    names = set()
    for v in (*a[0], *b[0]):
        names.symmetric_difference_update((v,))
    return tuple(sorted(names)), a[1] ^ b[1]


def different_basis(rows, seed):
    """Invertible row additions with wraparound and permutation, followed by dependent rows."""
    rng = Random(seed)
    changed = list(rows)
    for _ in range(3 * len(rows)):
        i, j = rng.sample(range(len(rows)), 2)
        changed[j] = xor_rows(changed[i], changed[j])
    rng.shuffle(changed)
    changed.extend((xor_rows(changed[0], changed[-1]), ((), 0)))
    return changed


def affine_span(rows):
    names = {v: j + 1 for j, v in enumerate(sorted({v for sites, _ in rows for v in sites}))}
    vectors = {}
    for sites, bit in rows:
        mask = bit
        for v in sites:
            mask ^= 1 << names[v]
        while mask:
            pivot = mask.bit_length() - 1
            if pivot not in vectors:
                vectors[pivot] = mask
                break
            mask ^= vectors[pivot]
    for low in sorted(vectors):
        for high in vectors:
            if high > low and vectors[high] >> low & 1:
                vectors[high] ^= vectors[low]
    return tuple(names), tuple(sorted(vectors.items()))


def original_cost(native, word):
    expected = {abs(lit) for row in native.printed for lit in row}
    assert word.keys() == expected and set(word.values()) <= {0, 1}
    return sum(all(word[abs(lit)] == int(lit < 0) for lit in row) for row in native.printed)


def respects(word, rows):
    return all(sum(word[v] for v in sites) % 2 == rhs for sites, rhs in rows)


class PairedChoices:
    def __init__(self, printed):
        reader = self.reader = NumberedCyclicSAT(printed)
        ref = self.ref = reader.condition(0)
        prices = self.prices = ObservedFramePrices.received(reader)
        layers, self.slots = layers_of_received_pairs(ref, prices)
        self.layers = layers
        reserved = set(self.slots[0] + self.slots[1])
        pinned = {}
        for v in range(ref.sites):
            if ref.pinned >> v & 1:
                signs = prices.literal_signs[v]
                pinned[v] = next(iter(signs)) if len(signs) == 1 else 0
        graph = self.graph = nx.Graph()
        self.mixed, self.choices = {}, {}
        for kind, groups, ends, _ in prices.tables:
            if kind == 0:
                graph.add_edge(*groups)
            if kind != 1:
                continue
            free, partner = ends
            for v, sign in partner:
                pinned[v] = 1 ^ sign
            special, = [j for j, (v, _) in enumerate(free) if len(prices.literal_signs[v]) == 2]
            good, bad = [], []
            for j, lit in enumerate(free):
                if j != special and layers[lit[0]] not in reserved:
                    (good if j // 15 == special // 15 else bad).append(lit)
            # With the received column order the opposite-bank direction is selected first.
            earlier, later = min(bad), max(good)
            assert earlier[0] < later[0]
            choice = earlier, later, free[special]
            assert self.choices.setdefault(groups[0], choice) == choice
            self.mixed[groups[0]] = free
        self.pins = {abs(physical_name(reader.native, v)): value ^ 1 ^ int(physical_name(reader.native, v) < 0)
                     for v, value in pinned.items()}
        self.fixed = sum(value << v for v, value in pinned.items())
        assert reader.read_pins(self.pins) == self.fixed
        order = self.order = []
        while len(order) < len(graph):
            used = set(order)
            order.append(min(set(graph) - used, key=lambda v: (-len(set(graph[v]) & used), v)))

    def observations(self, thick_count, *, force_opposite=False):
        native = self.reader.native
        thick = set(self.order[:thick_count])
        eqs = []
        for v in self.order:
            depth = 2 + int(v in thick)
            selected = set(self.slots[0][:depth] + self.slots[1][:depth])
            end = self.mixed[v]
            for lit in end:
                if self.layers[lit[0]] in selected:
                    eqs.append(measurement(native, (lit,), 1))
            bad, good, _ = self.choices[v]
            if force_opposite:
                # The parent's odd-residual constraint in one bank, plus total parity.
                eqs.append(measurement(native, end[:15], (depth + 1) % 2))
            else:
                eqs.append(measurement(native, (bad, good), 1))
            eqs.append(measurement(native, end, 0))
        return tuple(eqs)

    def floor(self, thick_count, *, opposite):
        thick = set(self.order[:thick_count])
        levels = {v: 2 + int(v in thick) for v in self.order}
        ordinary = sum(min(levels[u], levels[v]) for u, v in self.graph.edges())
        mixed = 2 * sum(p + int(opposite) for p in levels.values())
        return ordinary, mixed, 0


def acquired(decorated):
    rich, _ = triangle_rich_cubic(nx.MultiGraph([(0, 1)] * 3))
    packet = independent_set_print(rich, decorated, repeats=1, seed=92113 + decorated)
    return PairedChoices(packet.native.printed)


def compare_bases(layout, thick, *, force_opposite=False):
    rows = layout.observations(thick, force_opposite=force_opposite)
    alternate = different_basis(rows, 87031 + thick)
    assert affine_span(rows) == affine_span(alternate)
    ref, native = layout.ref, layout.reader.native
    a = MeasuredNativeRepair(layout.reader, layout.pins, rows)
    b = MeasuredNativeRepair(layout.reader, layout.pins, alternate)
    assert a.rank == b.rank == 5 * len(ref.nodes) + 2 * thick
    before = a.repair()
    other = b.repair()
    assert before == other
    fixed_parity = before.word
    assert a.repair(fixed_parity) == before == b.repair(fixed_parity)
    after, exchanges = exchanged_exterior(a, before)
    assert exchanged_exterior(b, other) == (after, exchanges)
    assert all(not ((before.word ^ after) & ref.bundles[v]).bit_count() % 2 for v in ref.nodes)
    assert before.word & ref.pinned == after & ref.pinned == layout.fixed
    if force_opposite:
        assert after == before.word and not exchanges
    else:
        assert len(exchanges) == len(ref.nodes) and {delta for _, _, delta in exchanges} == {2}
    expected = [layout.floor(thick, opposite=True), layout.floor(thick, opposite=force_opposite)]
    words = []
    for exterior, price in zip((before.word, after), expected, strict=True):
        assert layout.prices.prices(exterior).actual == price
        cost, word = native.complete(exterior)
        assert cost == original_cost(native, word) == sum(price)
        assert respects(word, rows) and respects(word, alternate)
        assert all(word[v] == bit for v, bit in layout.pins.items())
        words.append(word)
    repeats = 2 * len(ref.nodes) + 31
    pivots, _, number, costs = checked_repeated_words(native, ref.pinned, repeats, words)
    assert costs == tuple(repeats * sum(p) for p in expected)
    assert 16 * costs[0] < 45 * pivots or thick >= 12
    if thick == 12 and not force_opposite:
        assert 16 * costs[1] < 45 * pivots <= 16 * costs[0]
    print('decorated,forced,thick,rank,exchanges,physical rows,scores', native.decorated, force_opposite,
          thick, a.rank, len(exchanges), number, costs, flush=True)
    return number * 2, costs


def verify_layout(decorated):
    layout = acquired(decorated)
    n = len(layout.order)
    repeats = 2 * n + 31
    pivots = (7 * repeats + 6) * n // 2
    assert (n, repeats, pivots) == (38, 107, 14345)
    crossing = lambda values: next(i for i, c in enumerate(values) if c * 16 >= 45 * pivots)
    bounds = [Fraction(repeats * (7 * (5 * n + 2 * i) + n), 4) for i in range(n + 1)]
    computed = tuple(crossing([repeats * sum(layout.floor(i, opposite=opposite)) for i in range(n + 1)])
                     for opposite in (True, False))
    assert (crossing(bounds), *computed) == (11, 12, 33)
    totals = 0
    for t in (11, 12, 32, 33):
        count, _ = compare_bases(layout, t)
        totals += count
    for t in (11, 12):
        count, _ = compare_bases(layout, t, force_opposite=True)
        totals += count
    print('basis review rank prices and registered clauses', [5 * n + 2 * i for i in (11, 12, 33)], totals, flush=True)
    return layout, totals


if __name__ == '__main__':
    for decoration in (False, True):
        verify_layout(decoration)
