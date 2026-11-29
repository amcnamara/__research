"""Check the exact oracle, a complete failure table, and the original native witnesses."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import prod
from random import Random

import networkx as nx

from check_modes_of_whole_component_failure_priors import literal_masks
from check_pivot_words_from_signed_minimal_conflict_volumes import paths
from check_sat_loss_at_five_row_junctions import print_native
from check_small_components_of_the_balanced_exterior import pad
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from resampling_whole_exterior_failures import (
    ComponentEvent, EliminatedFailure, EnumeratedFailure, WholeEventSystem, native_whole_word,
)


def path_bundles(branches, stages, first):
    root = first
    guard = (root, first+stages, first+stages+1, -root)
    pairs = [(-u, v) for u, v in zip(guard, guard[1:])]
    cursor = first+stages+2
    junctions = [-root, *range(first+1, first+stages), root]
    for source, target in zip(junctions, junctions[1:]):
        for _ in range(branches):
            pairs.extend(((-source, cursor), (-cursor, target)))
            cursor += 1
    return pairs, cursor


def balanced_layout(graph, branches, stages):
    cells = len(graph)
    length = 3 + 2*branches*stages
    edges = sorted(tuple(sorted(edge)) for edge in graph.edges)
    count = cells*length + len(edges)
    port = {}
    for i, (u, v) in enumerate(edges, cells*length+1):
        for j in (u, v):
            corner = sorted(graph[j]).index(v if u == j else u)
            assert corner < 8
            port[j, corner, 3+corner % 2] = (i, int(j == v))
    fresh = count+1
    rows = []
    for j in range(cells):
        for corner in range(8):
            pairs, fresh = path_bundles(branches, stages, fresh)
            for i, (a, b) in enumerate(pairs):
                p = 1+j*length+i
                negative = (corner >> (i % 3)) & 1
                p, negative = port.get((j, corner, i), (p, negative))
                rows.append((-p if negative else p, a, b))
    return pad(rows, range(1, count+1), fresh)


def test_readout_table():
    total = checked = 0
    rng = Random(71408)
    for b, m in ((2, 2), (2, 3)):
        pairs, _ = path_bundles(b, m, 1)
        demands, _ = literal_masks(pairs)
        width = len(pairs)
        full = (1 << width)-1
        feasible = bytearray(1 << width)
        for d in demands:
            feasible[full ^ d] = 1
        for i in range(width):
            bit = 1 << i
            for start in range(0, len(feasible), 2*bit):
                for mask in range(start, start+bit):
                    feasible[mask] |= feasible[mask | bit]
        law = EliminatedFailure(sorted({abs(v) for pair in pairs for v in pair}), pairs, 2)
        groups = [[3+2*(b*j+k) for k in range(b)] for j in range(m)]
        for mask, permitted in enumerate(feasible):
            analytic = mask & 7 == 7 and all(any(mask >> i & 3 == 3 for i in group) for group in groups)
            assert analytic == (not permitted)
            total += 1
        for _ in range(65):
            q = [F(rng.randrange(7), 6) for _ in pairs]
            expected = prod(q[:3])*prod(1-prod(1-q[i]*q[i+1] for i in group) for group in groups)
            assert law.probability(q) == expected
            checked += 1
    return total, checked


def oracle_laws():
    pairs = paths() + [(1, 8)]
    sites = tuple(range(1, 9))
    rows = [((-1)**i*(20+i), a, b) for i, (a, b) in enumerate(pairs)]
    names = [abs(row[0]) for row in rows]
    table = EnumeratedFailure(sites, pairs)
    eliminated = EliminatedFailure(sites, pairs, 2)
    checked = transitions = 0
    rng = Random(9634)
    for _ in range(100):
        q = [F(rng.randrange(8), 7) for _ in pairs]
        assert table.probability(q) == eliminated.probability(q)
        checked += 1
    for prior_values in ([F(1, 2)]*10, [F(1+(3*i) % 10, 11) for i in range(10)],
                         [F(3, 4) if i % 3 else F(1, 5) for i in range(10)]):
        event = ComponentEvent(rows, sites, dict(zip(names, prior_values)), 9, 2)
        assert set(event.essential) == set(range(9))
        q = event.q
        recovered = defaultdict(F)
        weights = [prod(q[i] if mask >> i & 1 else 1-q[i] for i in range(10)) for mask in range(1024)]
        for mask, bad in enumerate(table.values):
            if not bad:
                continue
            original = tuple((mask >> i) & 1 for i in range(10))
            outputs = {mask: weights[mask]}
            for i, keep in event.retention_coins(original):
                assert 0 < keep <= 1
                if keep == 1:
                    continue
                additional = {z ^ (1 << i): w*(1-keep) for z, w in outputs.items()}
                outputs = {z: w*keep for z, w in outputs.items()} | additional
            for z, weight in outputs.items():
                assert z & ~mask == 0 and (z >> 9) == (mask >> 9)
                recovered[z] += weight
                transitions += 1
        for z, weight in enumerate(weights):
            assert recovered[z] == event.mass*weight
            checked += 1
    return checked, transitions


def signed_nonneighbors():
    # Two essential occurrences agree at pivot one. The only opposed occurrence
    # at pivot two is inessential to the first component.
    rows = []
    extra = 3
    for j, first in enumerate((100, 120, 140)):
        local_pairs = paths() + ([(1, 8)] if j == 0 else [])
        for i, pair in enumerate(local_pairs):
            if i == 0:
                p = -1 if j == 2 else 1
            elif (j, i) == (0, 9):
                p = 2
            elif (j, i) == (1, 1):
                p = -2
            else:
                p, extra = extra, extra+1
            a, b = ((first+abs(v)-1)*(1 if v > 0 else -1) for v in pair)
            rows.append((p, a, b))
    system = WholeEventSystem(pad(rows, range(1, extra), 160), table_limit=0,
                              orders={-100: (*range(101, 108), 100)})
    assert system.neighbors == {-100: {-140}, -120: {-140}, -140: {-100, -120}}
    start = dict.fromkeys(system.prior, 0)
    first, other = system.events[-100], system.events[-120]
    assert first.failed(start) and not other.failed(start)
    rng = Random(92089)
    changed = 0
    for _ in range(64):
        word = start.copy()
        first.resample(word, rng)
        assert word[2] == 0 and not other.failed(word)
        changed += word != start
    assert changed > 0
    return changed


def named_draws():
    rng = Random(92034)
    calls = ordinary_rows = physical_rows = checked_events = 0
    torus = nx.convert_node_labels_to_integers(nx.grid_2d_graph(3, 3, periodic=True))
    for graph, b, m in ((nx.empty_graph(1), 5, 8), (nx.path_graph(2), 5, 8),
                        (nx.cycle_graph(4), 5, 8), (nx.path_graph(2), 8, 14), (torus, 5, 8)):
        cells = len(graph)
        rows, _ = transformed(balanced_layout(graph, b, m), rng)
        system = WholeEventSystem(rows, table_limit=6)
        assert nx.is_connected(system.model.interaction) and len(system.events) == 8*cells
        assert max(map(len, system.neighbors.values())) <= 8
        assert sum(map(len, system.neighbors.values())) == 56*cells + 2*graph.number_of_edges()
        p = (1-F(3, 4)**b)**m/8
        assert F(b, 4)**m/8 > F(694, 1000)
        for c, event in system.events.items():
            assert event.mass == p and len(event.essential) == 3+2*b*m
            assert p < F(3, 40)*F(9, 10)**len(system.neighbors[c])
            checked_events += 1
        for _ in range(12):
            result = system.draw(rng, 8*len(system.events)+32)
            assert result.word is not None and literal_score(rows, result.word) == 0
            assert len(result.word) == len({abs(v) for row in rows for v in row})
            ordinary_rows += len(rows)
            calls += result.calls
        if (cells, b, m) == (2, 5, 8):
            for decorated in (False, True):
                _, _, blocks = print_native(rows, decorated)
                printed, _ = transformed([row for block in blocks for row in block], rng)
                result = native_whole_word(printed, rng, 200, table_limit=6)
                assert result.word is not None and literal_score(printed, result.word) == 0
                assert len(result.word) == len({abs(v) for row in printed for v in row})
                physical_rows += len(printed)
        if cells == 1:
            # Force one actual violation in the fresh-product coin interface on this run.
            event = next(iter(system.events.values()))
            start = dict.fromkeys(system.prior, 0)
            start.update({abs(p): int(p < 0) for p in event.literals})
            assert event.failed(start)
            class InitialBits:
                def __init__(self):
                    self.bits = iter(1-start[p] for p in sorted(start))

                def randrange(self, denominator):
                    assert denominator == 2
                    return next(self.bits)

            rejected = system.draw(InitialBits(), 0)
            assert rejected.word is None and rejected.calls == 0
    assert calls > 0
    return checked_events, calls, ordinary_rows, physical_rows


if __name__ == "__main__":
    print("Full literal boundaries and conditioned width-two probabilities", test_readout_table(), flush=True)
    print("Exact product-law atom and prefix checks, supported transitions", oracle_laws(), flush=True)
    print("Changed words in the signed nonneighbor test", signed_nonneighbors(), flush=True)
    print("Signed events, resamplings, ordinary and microscopic clause scores", named_draws(), flush=True)
