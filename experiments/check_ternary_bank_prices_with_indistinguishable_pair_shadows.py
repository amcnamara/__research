"""Score the two Pasch trades using only the signed planar SAT print, pins and measurements."""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb
from random import Random

import networkx as nx
import numpy as np

from check_direction_basis_choices_on_original_planar_sat_words import (
    PairedChoices, acquired, different_basis, respects,
)
from check_joint_lane_cuts_on_the_numbered_measured_sat_source import complete_and_check, measured_factors
from check_registered_cyclic_planar_sat_words import checked_repeated_words
from coupled_lane_choices_on_measured_planar_sat_words import MeasuredBankCut
from cubic_bank_prices_on_numbered_measured_sat_words import (
    CubicMeasuredBankCut, cubic_switches, received_cubic_word, switch_terms,
)
from parity_restricted_cuts_on_measured_planar_sat_words import ParityRestrictedBankCut
from planar_independent_sets_in_named_buffered_sat_reference_words import independent_set_print, triangle_rich_cubic
from repairing_measured_named_planar_sat_words import MeasuredNativeRepair


TRADES = (((0, 1, 2), (0, 3, 4), (1, 3, 5), (2, 4, 5)),
          ((0, 1, 3), (0, 2, 4), (1, 2, 5), (3, 4, 5)))
FIELDS = (2, 4, 1, 1, 0, 0)
WINNERS = (11, 7)


def prices(mask, trade):
    return (2*sum(any(mask >> v & 1 for v in tri) for tri in TRADES[trade])
            + sum(w for v, w in enumerate(FIELDS) if not mask >> v & 1))


def check_trades():
    pair_counts = [Counter(pair for tri in triples for pair in combinations(tri, 2)) for triples in TRADES]
    assert pair_counts[0] == pair_counts[1] and len(pair_counts[0]) == 12
    a, b = ([prices(mask, trade) for mask in range(64)] for trade in range(2))
    assert min(max(v, w) for v, w in zip(a, b, strict=True)) == 8
    for table, target in zip((a, b), WINNERS, strict=True):
        assert table[target] == 7 and all(v >= 8 for i, v in enumerate(table) if i != target)
    local = [i for i in range(64) if i.bit_count() != 3]
    assert len(local) == 44 and all(a[i] == b[i] for i in local)
    print('Pasch pair counts, equal radius-two prices, unique best, best common cost',
          len(pair_counts[0]), len(local), WINNERS, 8, flush=True)


def common_passing_count(m, strict_limit):
    best = 0
    for h in range(m+1):
        last = min(h, (strict_limit-1-8*m+h)//2)
        covered = sum(comb(h, j) for j in range(last+1)) << (m-h)
        best = max(best, covered)
    return best


def compare_portfolios():
    for m in (1, 2, 3):
        # All 64^m complete candidates on a path, or a triangle when m=3.
        words = np.indices((64,)*m, dtype=np.int16).reshape(m, -1)
        joins = list(nx.path_graph(m).edges())
        if m == 3:
            joins.append((0, 2))
        coupling = sum((words[i] ^ words[j]) & 1 for i, j in joins)
        tables = np.array([[prices(x, t) for x in range(64)] for t in range(2)], dtype=np.int16)
        counts = np.array([coupling + sum(tables[(types >> i)&1, word] for i, word in enumerate(words))
                           for types in range(1 << m)])
        for limit in range(7*m, 10*m+1):
            direct = int(np.count_nonzero(counts < limit, axis=0).max())
            assert direct == common_passing_count(m, limit)
    for m in (4, 16, 32, 64, 128, 256):
        assert common_passing_count(m, 7*m+1) == 1
        reached = common_passing_count(m, 15*m//2)
        assert 0 < reached < 1 << (m-1)
        print('half-unit slack per cell: best common candidate among 2^m trade streams', m, reached, flush=True)


def phase_tests():
    rng = Random(266191)
    cases = 0
    for n in range(3, 8):
        for k in (0, 1, 2):
            for _ in range(8):
                terms = Counter({(i,): rng.randrange(-6, 7) for i in range(n)})
                for t in combinations(range(n), 3):
                    w = rng.randrange(-3, 4)
                    terms[t] = w
                    for pair in combinations(t, 2):
                        terms[pair] -= max(0, w)
                for pair in combinations(range(n), 2):
                    terms[pair] -= rng.randrange(3)
                gauge = {i: rng.randrange(2) for i in range(n)}
                cut = CubicMeasuredBankCut.__new__(CubicMeasuredBankCut)
                cut.moves = tuple(1 << i for i in range(n))
                cut.terms = switch_terms(terms, gauge)
                cut.checks = [(1 << i) | (rng.getrandbits(n-k) << k) for i in range(k)]
                target = min(cut.cost(x) for x in range(1 << n) if cut.feasible(x))
                assert cut.cost(cut.best_mask()) == target
                cases += 1
    for polynomial, reason in (({(0,1):-1, (0,1,2):2}, 'both signs'),
                               ({(0,1):1, (0,2):1, (1,2):1}, 'cycle')):
        try:
            cubic_switches(polynomial, 3)
        except ValueError as exc:
            assert reason in str(exc)
        else:
            raise AssertionError('an impossible orientation was accepted')
    print('signed cubic optima compared with exhaustive parity minima', cases, flush=True)


def trade_terms(types, blocks, gauges):
    factors = []
    for i, t in enumerate(types):
        for side, triples in enumerate(TRADES):
            for tri in triples:
                entries = tuple((6*i+v, gauges[6*i+v]) for v in tri)
                factors.append(('capped', entries, int(t == side), 2))
        for v, w in enumerate(FIELDS):
            for offset in range(0, w, 2):
                factors.append(('unary', 6*i+v, 1 ^ gauges[6*i+v], min(2, w-offset)))
    for i, j in blocks:
        # Reference site zero wins in both trades. These genuine pair couplings have zero optimum.
        assert gauges[6*i] == gauges[6*j]
        factors.append(('edge', 6*i, 6*j, 1))
    return factors


def raw_price(native, named, pinned, repeats):
    pivots = dict(zip(native.checks.pivots, native.rows, strict=True))
    total = 0
    for row in native.source:
        pivot, = (abs(lit) for lit in row if abs(lit) in pivots)
        if all(named[abs(native.mapping[abs(lit)])] == ((native.mapping[abs(lit)] < 0) ^ (lit < 0))
               for lit in row):
            total += repeats if pivots[pivot] & ~pinned else 1
    return total


def numbered(layout, first_types, edges, physical_gauge):
    native = layout.reader.native
    m = len(first_types)
    n = 6*m
    vertices = len(layout.graph)
    repeats = 2*vertices+31
    pivots = (7*repeats+6)*vertices//2
    cutoff = Fraction(45*pivots, 16*repeats)
    upper = cutoff - 2*(7*m+1)
    t = max(j for j in range(vertices+1) if sum(layout.floor(j, opposite=False)) <= upper)
    floor = sum(layout.floor(t, opposite=False))
    constant = -((floor-upper)//2)
    assert 0 <= constant <= 3
    floor += 2*constant
    colors = nx.coloring.greedy_color(layout.graph, strategy='saturation_largest_first')
    assert max(colors.values()) <= 2
    saved = None
    for types in (first_types, tuple(1-v for v in first_types)):
        factors = trade_terms(types, edges, physical_gauge)
        factors += [('unary', 0, 0, 1), ('unary', 0, 1, 1)]*constant
        rows, copies = measured_factors(layout, factors, n, t, colors, neutral_offsets=physical_gauge)
        scrambled = different_basis(rows, 88507)
        repair = MeasuredNativeRepair(layout.reader, layout.pins, scrambled)
        for predecessor in (MeasuredBankCut, ParityRestrictedBankCut):
            try:
                predecessor(repair)
            except ValueError as exc:
                assert 'two measured components' in str(exc)
            else:
                raise AssertionError('a binary incumbent accepted a three-phase bank')
        cut = CubicMeasuredBankCut(repair)
        assert cut.full and not cut.checks and len(cut.moves) == n
        classes = {sum(1 << lit[0] for lit, _ in group): i for i, group in copies.items()}
        order = [classes[change] for change in cut.moves]
        origin = 0
        for i, group in copies.items():
            base = {((cut.base >> site) & 1) ^ sign ^ offset ^ physical_gauge[i] for (site, sign), offset in group}
            assert len(base) == 1
            origin |= base.pop() << i
        assert origin == 0
        def encode(x):
            return sum((((x ^ origin) >> v) & 1) << j for j, v in enumerate(order))
        def energy(x):
            return (sum(prices((x >> (6*i)) & 63, v) for i, v in enumerate(types))
                    + sum(((x >> (6*i)) ^ (x >> (6*j))) & 1 for i, j in edges))
        optimum = sum(WINNERS[v] << (6*i) for i, v in enumerate(types))
        other = sum(WINNERS[1-v] << (6*i) for i, v in enumerate(types))
        probes = list(range(64)) if m == 1 else [0, (1 << n)-1, origin, optimum, other]
        assert all(cut.cost(encode(x)) == floor + 2*energy(x) for x in probes)
        assert sum(len(term) == 3 for term in cut.terms) == 4*m
        cheapest = cut.best_mask()
        assert cheapest == encode(optimum)
        quadratic = CubicMeasuredBankCut.__new__(CubicMeasuredBankCut)
        quadratic.moves, quadratic.checks = cut.moves, cut.checks
        quadratic.terms = {t:v for t, v in cut.terms.items() if len(t) <= 2}
        assert quadratic.best_mask() == encode((1 << n)-1)
        words = [complete_and_check(cut, k, scrambled, layout.pins)
                 for k in (encode(0), encode(other), encode((1 << n)-1), cheapest)]
        assert received_cubic_word(native.printed, layout.pins, scrambled) == (cut.cost(cheapest), words[-1])
        assert all(respects(word, rows) for word in words)
        reports = [checked_repeated_words(native, layout.ref.pinned, repeats, words[j:j+2]) for j in (0, 2)]
        costs = reports[0][-1] + reports[1][-1]
        raw = tuple(raw_price(native, word, layout.ref.pinned, repeats) for word in words)
        assert raw == costs
        assert costs == tuple((floor+2*energy(x))*repeats for x in (0, other, (1 << n)-1, optimum))
        assert 16*costs[-1] < 45*pivots <= 16*(costs[-1]+2*repeats)
        signature = (tuple(sites for sites, _ in scrambled), cut.moves, order, origin)
        if saved is not None:
            assert signature == saved[0]
            assert sum(v != w for v, w in zip(saved[1], rows, strict=True)) == 16*m
            assert saved[2] == quadratic.terms
        saved = (signature, rows, quadratic.terms)
        print('numbered Pasch source', native.decorated, types, 'raw/native uniform, other optimum, inverse, exact',
              costs, 'thick, adjusted base, pivots, names, rows', t, floor, *reports[0][:3], flush=True)


if __name__ == '__main__':
    check_trades()
    compare_portfolios()
    phase_tests()
    for decorated in (False, True):
        numbered(acquired(decorated), (0,), (), (0,1,0,1,1,0))
        physical, _ = triangle_rich_cubic(nx.circular_ladder_graph(3))
        packet = independent_set_print(physical, decorated, repeats=1, seed=92119+decorated)
        layout = PairedChoices(packet.native.printed)
        del packet
        numbered(layout, (0,1,1,0), tuple(nx.cycle_graph(4).edges()), (1,0,1,1,0,0)*4)
