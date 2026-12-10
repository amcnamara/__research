"""Check the two feasible Exact Cover measurements at the original strict native cutoff."""

from collections import Counter
from fractions import Fraction
from itertools import product
from random import Random

import networkx as nx

from check_direction_basis_choices_on_original_planar_sat_words import original_cost, respects
from check_joined_planar_sat_boundary_multiplicities import joined_diamonds
from check_registered_cyclic_planar_sat_words import checked_repeated_words
from check_six_measured_planar_sat_names_against_all_completions import pivot_minimum
from coupled_lane_choices_on_measured_planar_sat_words import received_measured_word
from exact_cover_at_the_native_cutoff_of_measured_sat_lanes import (
    CoverParities, MeasuredCoverLanes, diamond_order, tune_cutoff,
)
from exchanging_equally_measured_sites_on_a_planar_sat_word import exchanged_exterior
from planar_independent_sets_in_named_buffered_sat_reference_words import independent_set_print, triangle_rich_cubic
from repairing_measured_named_planar_sat_words import MeasuredNativeRepair


COMMON = ((0, 2, 4), (0, 2, 5), (0, 3, 4))
LAST = ((1, 3, 5), (1, 2, 4))


def model_controls():
    rng = Random(8912)
    seen = 0
    for p in (2, 3):
        for a, b, z in product(range(16-p), range(16-p), (0, 1)):
            if a % 2 == b % 2 == z:
                assert min(a+p, b+p) >= p+z
                seen += 1
    for n in (3, 6, 9):
        for _ in range(20):
            triples = [tuple(rng.sample(range(n), 3)) for _ in range(6)]
            job = CoverParities(n, triples)
            for take in product((0, 1), repeat=len(triples)):
                bits = job.complete(take)
                exact_cover = all(sum(b for b,t in zip(take, triples) if i in t)==1 for i in range(n))
                weight = sum(bits[:job.charged])
                assert weight >= n//3 and (weight-n//3) % 2 == 0
                assert (weight == n//3) == exact_cover
                assert sum(bits) == weight + job.pairs
                seen += 1
    print("full bank-count and signed sparse-system controls", seen, flush=True)


def growing_price():
    for cells in (4, 16, 64, 128):
        graph, _ = triangle_rich_cubic(joined_diamonds(cells))
        shuffled = list(graph)
        Random(743112+cells).shuffle(shuffled)
        graph = nx.relabel_nodes(graph, dict(zip(graph, shuffled, strict=True)))
        order = diamond_order(graph)
        n = len(graph)
        boundary = peak = 0
        used = set()
        for j, v in enumerate(order, 1):
            boundary += 3 - 2*sum(u in used for u in graph[v])
            used.add(v)
            peak = max(boundary, peak)
            if j % 76 == 0 and j < n:
                assert boundary == 2
        assert peak <= 2+3*76
        job = CoverParities(6, COMMON + (LAST[0],), reserve_pairs=3)
        thick, zeros, base = tune_cutoff(graph, order, job)
        n_edges = graph.subgraph(thick).number_of_edges()
        assert base == 7*n + 2*len(thick) + n_edges + 2*(n - job.size - zeros + job.pairs)
        repeats = 2*n + 31
        pivots = (7*repeats + 6)*n//2
        assert 16*repeats*(base+4) < 45*pivots <= 16*repeats*(base+6)
        print("recovered growing cells, free sites, largest cut, thick, idle zeroes, budget units",
              cells, n, peak, len(thick), zeros, base, flush=True)


def perturb_unmeasured_sites(evidence, initial):
    layout = evidence.layout
    rng = Random(173879)
    exact = pivot_minimum(layout.native, initial)
    checks = tuple(evidence_checks(evidence))
    for _ in range(12):
        word = initial
        for v in layout.order:
            fixed = set(evidence.forced[v])
            if evidence.single_sites:
                fixed.update((*evidence.feature[v], layout.special[v]))
            end = layout.mixed[v]
            for bank in (end[:15], end[15:]):
                sites = [i for i, sign in bank if (i, sign) not in fixed and rng.randrange(2)]
                if not evidence.single_sites and len(sites) % 2:
                    sites.pop()
                for i in sites:
                    word ^= 1 << i
        price = pivot_minimum(layout.native, word)
        assert price >= exact
        assert all(((word & mask).bit_count() % 2) == bit for mask, bit in checks)


def evidence_checks(evidence):
    """Convert only the measured input names back to the exterior bit convention."""
    native = evidence.layout.native
    physical = {}
    for i in range(evidence.layout.ref.sites):
        address = native.mapping[native.sites[i]]
        physical[abs(address)] = (i, 1 ^ int(address < 0))
    for names, rhs in evidence.observations:
        mask = 0
        for j in names:
            site, offset = physical[j]
            mask ^= 1 << site
            rhs ^= offset
        yield mask, rhs


def physical(decorated):
    rich, _ = triangle_rich_cubic(nx.MultiGraph([(0, 1)]*3))
    short = independent_set_print(rich, decorated, repeats=1, seed=92113+decorated)
    layout = MeasuredCoverLanes(short.native.printed)
    n = len(layout.order)
    strength = 2*n+31
    pivots = (7*strength+6)*n//2
    assert (n, strength, pivots) == (38, 107, 14345)
    unmeasured = MeasuredNativeRepair(layout.reader, layout.pins, ()).repair()
    pure_cost, pure_word = layout.native.complete(unmeasured.word)
    assert pure_cost == original_cost(layout.native, pure_word) == 0
    total_rows = 0
    for (last, optimum), single_sites in product(zip(LAST, (2, 4), strict=True), (False, True)):
        job = CoverParities(6, COMMON+(last,), reserve_pairs=3)
        evidence = layout.compile(job, single_sites=single_sites)
        obs = evidence.observations
        prices = Counter()
        best = None
        for selected in product((0, 1), repeat=len(job.triples)):
            bits = job.complete(selected)
            count = sum(bits[:job.charged])
            x = evidence.section(bits)
            expected = evidence.base + 2*count
            assert sum(layout.prices.prices(x).actual) == expected
            assert pivot_minimum(layout.native, x) == expected
            prices[count] += 1
            if best is None or count < best[0]:
                best = (count, x)
        assert min(prices)==optimum==best[0]
        perturb_unmeasured_sites(evidence, best[1])
        # Recover the earlier canonical and equal-column words directly from the physical observations.
        earlier = MeasuredNativeRepair(layout.reader, layout.pins, obs)
        feature_rank = job.elements + len(job.prefixes) + job.pairs
        assert earlier.rank == (5+int(single_sites))*n + 2*len(evidence.thick) - job.size + feature_rank
        assert len(earlier.fiber.logical) == (0 if single_sites else n)
        phase = earlier.repair()
        exchanged, _ = exchanged_exterior(earlier, phase)
        reference = best[1]
        words, short_scores = [], []
        for x in (reference, phase.word, exchanged):
            price, named = layout.native.complete(x)
            assert price == original_cost(layout.native, named) == pivot_minimum(layout.native, x)
            assert respects(named, obs)
            assert all(named[v] == b for v,b in layout.pins.items())
            values = evidence.read(named)
            assert all(sum(values[i] for i in row) % 2 == rhs for row, rhs in job.rows)
            assert values[job.size:] == evidence.padding
            assert price >= evidence.base + 2*sum(values[:job.charged])
            words.append(named)
            short_scores.append(price)
        try:
            cut_cost, cut_word = received_measured_word(short.native.printed, layout.pins, obs)
        except ValueError as error:
            cut_result = str(error)
        else:
            assert cut_cost == original_cost(layout.native, cut_word) and respects(cut_word, obs)
            assert all(cut_word[v] == b for v,b in layout.pins.items())
            words.append(cut_word)
            short_scores.append(cut_cost)
            cut_result = cut_cost*strength
        words.append(pure_word)
        short_scores.append(pure_cost)
        if len(words) % 2:
            words.append(words[0])
            short_scores.append(short_scores[0])
        for offset in range(0, len(words), 2):
            pp, _, rows, costs = checked_repeated_words(layout.native, layout.ref.pinned, strength,
                                                        words[offset:offset+2])
            assert pp == pivots and costs == tuple(strength*k for k in short_scores[offset:offset+2])
            total_rows += 2*rows
        assert (16*strength*short_scores[0] < 45*pivots) == (optimum==2)
        assert 16*strength*(evidence.base+4) < 45*pivots <= 16*strength*(evidence.base+6)
        occur = Counter(v for sites, _ in obs for v in sites)
        print("decorated, triple, individual features, feasible weights, thick, idle zeroes, base, actual rank, logical rank, "
              "equations/width/maximum load, native optimum/canonical/exchange, coupled, unconstrained, cutoff",
              decorated, last, single_sites, sorted(prices.items()), len(evidence.thick), evidence.padding.count(0),
              evidence.base, earlier.rank, len(earlier.fiber.logical),
              (len(obs), max(len(s) for s,_ in obs), max(occur.values())),
              tuple(strength*k for k in short_scores[:3]), cut_result, 0, Fraction(45*pivots,16), flush=True)
    return total_rows


if __name__ == "__main__":
    model_controls()
    growing_price()
    print("complete original word-clause evaluations", sum(physical(d) for d in (False, True)))
