"""Check the signed terminal and parity requirements on both original measured SAT layouts."""

from collections import Counter
from itertools import combinations
from random import Random

import networkx as nx

from check_direction_basis_choices_on_original_planar_sat_words import (
    acquired, different_basis, measurement, respects,
)
from check_joint_lane_cuts_on_the_numbered_measured_sat_source import complete_and_check, measured_factors
from check_registered_cyclic_planar_sat_words import checked_repeated_words
from coupled_lane_choices_on_measured_planar_sat_words import MeasuredBankCut
from parity_restricted_cuts_on_measured_planar_sat_words import ParityRestrictedBankCut, received_parity_word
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


def numbered(layout, heavy, comparison):
    native = layout.reader.native
    edges, fields, parity = shore_terms(2, heavy)
    # Duplicate edges in one bundle use two registered copies of each designated site bit.
    multiplicities = Counter((i, j) for i, j, _ in edges)
    factors = [('edge', i, j, w) for (i, j), w in multiplicities.items()]
    factors += [('unary', i, bit, w) for i, bit, w in fields]
    factors += [('unary', 0, 0, 1), ('unary', 0, 1, 1)]
    colors = nx.coloring.greedy_color(layout.graph, strategy='saturation_largest_first')
    rows, copies = measured_factors(layout, factors, 14, 30, colors)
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
    assert cut.full and len(cut.moves) == 14 and len(cut.checks) == 1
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
    assert {order[j] for j in range(14) if cut.checks[0] >> j & 1} == set(parity)
    assert sum((origin >> i) & 1 for i in parity) % 2 == 1

    prices, decoy, one = comparison
    parity_mask = sum(1 << i for i in parity)
    floor = sum(layout.floor(30, opposite=False)) + 2
    assert floor == 371
    for word, price in enumerate(prices):
        m = mask(word)
        assert cut.feasible(m) == bool((word & parity_mask).bit_count() % 2)
        assert cut.cost(m) == floor + 2*price
    cheapest = cut.best_mask()
    words = [complete_and_check(cut, m, scrambled, layout.pins) for m in (0, mask(decoy), mask(one), cheapest)]
    assert all(respects(w, rows) for w in words)
    assert received_parity_word(native.printed, layout.pins, scrambled) == (cut.cost(cheapest), words[-1])
    reports = [checked_repeated_words(native, layout.ref.pinned, 107, words[j:j+2]) for j in (0, 2)]
    costs = reports[0][-1] + reports[1][-1]
    assert costs[1:] == (40553, 40553, 40339+214*int(heavy))
    assert (16*costs[-1] < 45*14345) != heavy and 16*min(costs[:-1]) >= 45*14345
    print('named odd cuts', native.decorated, heavy, 'phase/physical ranks', len(cut.moves)-1, repair.rank,
          'canonical, terminal-relaxed after repair, nearest valid, exact', costs,
          'pivots, names, literal rows', reports[0][:3], flush=True)


if __name__ == '__main__':
    comparisons = all_prices()
    small_cut_tests()
    for decoration in (False, True):
        layout = acquired(decoration)
        for heavy in (False, True):
            numbered(layout, heavy, comparisons[heavy])
