"""Check the signed terminal and parity requirements on both original measured SAT layouts."""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from random import Random

import networkx as nx

from check_direction_basis_choices_on_original_planar_sat_words import (
    PairedChoices, acquired, different_basis, measurement, respects,
)
from check_joint_lane_cuts_on_the_numbered_measured_sat_source import complete_and_check, measured_factors
from check_registered_cyclic_planar_sat_words import checked_repeated_words
from coupled_lane_choices_on_measured_planar_sat_words import MeasuredBankCut
from parity_restricted_cuts_on_measured_planar_sat_words import ParityRestrictedBankCut, received_parity_word
from planar_independent_sets_in_named_buffered_sat_reference_words import independent_set_print, triangle_rich_cubic
from repairing_measured_named_planar_sat_words import MeasuredNativeRepair


def shore_terms(r, heavier):
    a = tuple(range(2*r+1))
    b = tuple(range(len(a), 2*len(a)))
    decoy = tuple(range(2*len(a), 6*r+2))
    scale = max(1, (2*r-1)//4)
    edges = [(i, j, 1) for group in (a, b, decoy) for i, j in combinations(group, 2)]
    for i in range(3):
        edges.extend([(a[i], b[i], 1)] * (scale * (1 + int(heavier and i == 2))))
    for i in range(2):
        edges.extend([(a[3+i], decoy[i], 1)] * scale)
    fields = [(a[3], 0, 2), (b[3], 1, 2)] * scale
    parity = (*b, *decoy[:-1])
    return edges, fields, parity


def all_prices():
    charts = {}
    for heavier in (False, True):
        edges, fields, parity = shore_terms(2, heavier)
        parity_mask = sum(1 << i for i in parity)
        prices, relaxed = [], []
        for word in range(1 << 14):
            boundary = sum(w for i, j, w in edges if ((word >> i) ^ (word >> j)) & 1)
            price = sum(w for i, bit, w in fields if ((word >> i) & 1) != bit)
            prices.append(boundary + price)
            # Independent motion of the two terminals also permits the wrong common shore.
            terminal_costs = [sum(w for i, h, w in fields if ((word >> i) & 1) != ((t >> h) & 1))
                              for t in range(4)]
            relaxed.append(boundary + min(terminal_costs))
        odd = [x for x in range(1 << 14) if (x & parity_mask).bit_count() % 2]
        best = min(prices[x] for x in odd)
        rootless = min(relaxed[x] for x in odd)
        adjusted = min((prices[x], x) for x in odd if relaxed[x] == rootless)
        neighbor = min((prices[x], x) for x in odd if x.bit_count() in (1, 13))
        three = min(prices[x] for x in odd if min(x.bit_count(), 14-x.bit_count()) <= 3)
        assert (best, rootless, adjusted[0], neighbor[0], three) == (3+int(heavier), 2, 4, 4, 4)
        for j in range(14):
            for bit in range(2):
                fixed = [i for i in range(1 << 14) if (i >> j & 1) == bit]
                assert min(prices[x] for x in fixed) == 2
                assert all(not ((x & parity_mask).bit_count() % 2) for x in fixed if prices[x] == 2)
        charts[heavier] = prices, adjusted[1], neighbor[1]
        print('all 16384 rooted prices and 28 singly pinned minima', heavier,
              'exact odd sizes', Counter(x.bit_count() for x in odd if prices[x] == best),
              'unrooted, best reorientation, one/three corrections', rootless, adjusted[0], neighbor[0], three,
              flush=True)
    return charts


def small_cut_tests():
    rng = Random(73061)
    cases = 0
    for n in range(4, 9):
        for rank in (1, 2):
            for _ in range(4):
                q = object.__new__(ParityRestrictedBankCut)
                q.moves = tuple(1 << j for j in range(n))
                gauge = rng.getrandbits(n)
                q.constant = rng.randrange(9)
                q.unaries = [rng.randrange(-5, 6) for _ in range(n)]
                q.interactions = {(i, j): rng.randrange(1, 5) * (1 if ((gauge >> i) ^ (gauge >> j)) & 1 else -1)
                                  for i in range(n) for j in range(i) if rng.randrange(3) == 0}
                q.checks = [((1 << j) | (rng.getrandbits(n-rank) << rank)) for j in range(rank)]
                optimum = min(q.cost(word) for word in range(1 << n) if q.feasible(word))
                assert q.cost(q.best_mask()) == optimum
                cases += 1
    print('signed parity-constrained cuts with arbitrary gauges and rank one/two', cases, flush=True)


def triangle_component_control(cut):
    graph = nx.Graph()
    graph.add_nodes_from(range(len(cut.moves)))
    graph.add_edges_from(cut.interactions)
    triangles = graph.copy()
    triangles.remove_edges_from([(u, v) for u, v in graph.edges if not (set(graph[u]) & set(graph[v]))])
    parts = list(nx.connected_components(triangles))
    assert len(parts) == 3
    _, gauge = cut.cut_network()
    base = sum(gauge[v] << v for v in graph)
    candidates = []
    for selector in range(8):
        change = sum(1 << v for j, part in enumerate(parts) if selector >> j & 1 for v in part)
        mask = base ^ change
        if cut.feasible(mask):
            candidates.append((cut.cost(mask), mask))
    return min(candidates)


def numbered(layout, heavy, comparison=None, r=2):
    native = layout.reader.native
    edges, fields, parity = shore_terms(r, heavy)
    n = 6*r + 2
    scale = max(1, (2*r-1)//4)
    vertices = len(layout.graph)
    repeats = 2*vertices + 31
    pivots = (7*repeats + 6)*vertices//2
    # Duplicate edges in one bundle use two registered copies of each designated site bit.
    multiplicities = Counter((i, j) for i, j, _ in edges)
    factors = [('edge', i, j, min(2, w-offset)) for (i, j), w in multiplicities.items()
               for offset in range(0, w, 2)]
    factors += [('unary', i, bit, w) for i, bit, w in fields]
    target = Fraction(45*pivots, 16*repeats) - 8*scale
    thick = max(t for t in range(vertices+1) if sum(layout.floor(t, opposite=False)) <= target)
    floor = sum(layout.floor(thick, opposite=False))
    pairs = -((floor-target)//2)
    assert 0 <= pairs <= 3
    factors += [('unary', 0, 0, 1), ('unary', 0, 1, 1)] * pairs
    floor += 2*pairs
    colors = nx.coloring.greedy_color(layout.graph, strategy='saturation_largest_first')
    assert max(colors.values()) <= 2
    rows, copies = measured_factors(layout, factors, n, thick, colors)
    chosen = [copies[i][0] for i in parity]
    rhs = (1 + sum(offset for _, offset in chosen)) % 2
    observable = measurement(native, [lit for lit, _ in chosen], rhs)
    rows.append(observable)
    scrambled = different_basis(rows, 526931)
    repair = MeasuredNativeRepair(layout.reader, layout.pins, scrambled)
    try:
        MeasuredBankCut(repair)
    except ValueError as exc:
        assert 'disjoint' in str(exc)
    else:
        raise AssertionError("the previous independent-support reader unexpectedly accepted")

    cut = ParityRestrictedBankCut(repair)
    assert cut.full and len(cut.moves) == n and len(cut.checks) == 1
    try:
        ParityRestrictedBankCut(repair, max_parities=0)
    except ValueError as exc:
        assert 'rank' in str(exc)
    else:
        raise AssertionError("the acquired parity was lost")
    twin = ParityRestrictedBankCut(MeasuredNativeRepair(layout.reader, layout.pins, rows))
    assert (twin.base, twin.moves, twin.checks) == (cut.base, cut.moves, cut.checks)
    groups = {sum(1 << lit[0] for lit, _ in values): i for i, values in copies.items()}
    order = [groups[s] for s in cut.moves]
    origin = 0
    for i, values in copies.items():
        origins = {((cut.base >> lit[0]) & 1) ^ lit[1] ^ offset for lit, offset in values}
        assert len(origins) == 1
        origin |= origins.pop() << i
    def mask(word):
        return sum((((word ^ origin) >> i) & 1) << j for j, i in enumerate(order))
    assert {order[j] for j in range(n) if cut.checks[0] >> j & 1} == set(parity)
    assert sum((origin >> i) & 1 for i in parity) % 2 == 1

    parity_mask = sum(1 << i for i in parity)
    if comparison is not None:
        prices, decoy, one = comparison
        assert (thick, floor) == (30, 371)
        for word, price in enumerate(prices):
            m = mask(word)
            assert cut.feasible(m) == bool((word & parity_mask).bit_count() % 2)
            assert cut.cost(m) == floor + 2*price
    else:
        decoy = sum(1 << i for i in range(4*r+2, n))
        neighbors = (mask(x) for i in parity for x in (1 << i, ((1 << n)-1) ^ (1 << i)))
        single = min(neighbors, key=cut.cost)
        one = origin ^ sum(((single >> j) & 1) << i for j, i in enumerate(order))
        assert cut.cost(single) >= floor + 8*scale
    b = sum(1 << i for i in range(2*r+1, 4*r+2))
    cheapest = cut.best_mask()
    assert triangle_component_control(cut)[0] == cut.cost(cheapest) == floor + (6+2*int(heavy))*scale
    if not heavy:
        assert cheapest == mask(b)
        for word in (0, (1 << n)-1, decoy, ((1 << n)-1)^decoy):
            assert (word ^ b).bit_count() >= 2*r+1
            assert sum(cut.moves[j].bit_count() for j in range(n) if (mask(word)^cheapest) >> j & 1) >= (2*r+1)*4*r
    words = [complete_and_check(cut, m, scrambled, layout.pins) for m in (0, mask(decoy), mask(one), cheapest)]
    assert all(respects(w, rows) for w in words)
    assert received_parity_word(native.printed, layout.pins, scrambled) == (cut.cost(cheapest), words[-1])
    reports = [checked_repeated_words(native, layout.ref.pinned, repeats, words[j:j+2]) for j in (0, 2)]
    costs = reports[0][-1] + reports[1][-1]
    if r == 2:
        assert costs[1:] == (40553, 40553, 40339+214*int(heavy))
    assert costs[1] == repeats*(floor+8*scale)
    assert (16*costs[-1] < 45*pivots) != heavy and 16*min(costs[:-1]) >= 45*pivots
    print('named odd cuts', r, native.decorated, heavy, 'phase/physical ranks', len(cut.moves)-1, repair.rank,
          'canonical, terminal-relaxed after repair, nearest valid, exact', costs,
          'pivots, names, literal rows', reports[0][:3], flush=True)


if __name__ == '__main__':
    comparisons = all_prices()
    small_cut_tests()
    for decoration in (False, True):
        layout = acquired(decoration)
        for heavy in (False, True):
            numbered(layout, heavy, comparisons[heavy])
        physical, _ = triangle_rich_cubic(nx.circular_ladder_graph(3))
        packet = independent_set_print(physical, decoration, repeats=1, seed=92119+decoration)
        larger = PairedChoices(packet.native.printed)
        del packet
        for heavy in (False, True):
            numbered(larger, heavy, r=3)
