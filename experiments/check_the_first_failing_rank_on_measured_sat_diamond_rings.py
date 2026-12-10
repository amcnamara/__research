"""Check the first possible additive excess on the growing registered ring for the two priced channels."""

from fractions import Fraction

import networkx as nx

from check_all_named_words_at_the_measured_cover_cutoff import CASES, RegularCover, literal_pair
from check_direction_basis_choices_on_original_planar_sat_words import measurement
from check_joined_planar_sat_boundary_multiplicities import joined_diamonds
from exact_cover_at_the_native_cutoff_of_measured_sat_lanes import MeasuredCoverLanes
from normalizing_unobserved_sites_on_numbered_sat import NormalizedMeasuredPrint
from planar_independent_sets_in_named_buffered_sat_reference_words import independent_set_print, triangle_rich_cubic
from recovering_the_minimum_weight_section_of_measured_sat_banks import ReceivedBankSection, section_budget


def check_small_cuts():
    cases = transitions = 0
    for cells in (3, 4):
        base = joined_diamonds(cells)
        edge_masks = [(1 << u) | (1 << v) for u, v in base.edges()]
        for selection in range(1, (1 << (4*cells))-1):
            size = sum((selection & pair).bit_count() == 1 for pair in edge_masks)
            cases += 1
            if size > 2:
                continue
            assert size == 2
            chunks = [(selection >> (4*j)) & 15 for j in range(cells)]
            assert set(chunks) == {0, 15}
            assert sum(a != b for a, b in zip(chunks, chunks[1:]+chunks[:1], strict=True)) == 2
            transitions += 1
    # Residues of 112t-27N when an extensive two-edge boundary is present and D=0.
    residues = {112*6*ell % 76 for ell in range(-2, 3)}
    assert residues.isdisjoint({168 % 76, 172 % 76}) and 176 % 76 in residues
    print("nonconstant old cuts, two-seam cuts, two-seam residues", cases, transitions, sorted(residues))


def growing(cells):
    blocks, rem = divmod(27*cells + 20, 112)
    assert not rem and 0 < blocks < cells
    old = joined_diamonds(cells)
    graph, _ = triangle_rich_cubic(old)
    original = set(old)
    chosen = set(range(4*blocks))
    thick = set(chosen)
    packets = 0
    for inside in nx.connected_components(graph.subgraph(set(graph) - original)):
        ends = {u for v in inside for u in graph[v] if u in original}
        assert len(inside) == 12 and len(ends) == 2
        packets += 1
        if ends <= chosen:
            thick.update(inside)
    n = len(graph)
    t = len(thick)
    boundary = nx.cut_size(graph, thick)
    assert (n, t, boundary) == (76*cells, 76*blocks-12, 2)
    repetitions = 2*n + 31
    p = (7*repetitions + 6)*n // 2
    cost = repetitions*(9*n + 2*t + graph.subgraph(thick).number_of_edges())
    cutoff = Fraction(45*p, 16)
    assert cost - cutoff == Fraction(9*n, 16) + Fraction(279, 2)
    assert cost - 2*repetitions < cutoff < cost
    for site in (False, True):
        cap, excess = section_budget(n, t, boundary, n, site)
        assert (cap, excess) == (n-1, Fraction(22, 7))
    print("actual graph sites, twelve-site packets, thick sites, boundary, exact excess, native margin",
          n, packets, t, boundary, str(excess), str(cost-cutoff))


def physical(decorated):
    graph, _ = triangle_rich_cubic(nx.MultiGraph([(0, 1)] * 3))
    case = independent_set_print(graph, decorated, repeats=1, seed=92113+decorated)
    layout = MeasuredCoverLanes(case.native.printed)
    n = len(layout.order)
    checks = 0
    for single in (False, True):
        skeleton = layout.compile(RegularCover(9, CASES[0]), single_sites=single)
        structural = []
        for v in layout.order:
            structural.extend(measurement(layout.native, (lit,), 1) for lit in skeleton.forced[v])
            end, rhs = ((layout.special[v],), 1) if single else (layout.mixed[v], 0)
            structural.append(measurement(layout.native, end, rhs))
        t = len(skeleton.thick)
        b = nx.cut_size(layout.graph, skeleton.thick)
        max_weight, _ = section_budget(n, t, b, n, single)
        rank = max_weight + 1
        results = []
        for last in (0, 1):
            features = [measurement(layout.native, skeleton.feature[v], 1 if j < rank-1 else last)
                        for j, v in enumerate(layout.order[:rank])]
            obs = tuple(structural + features)
            if single:
                reader = NormalizedMeasuredPrint(case.native.printed, layout.pins, obs, repeats=107)
                word = reader.complete(reader.exterior(0))
            else:
                reader = ReceivedBankSection(case.native.printed, layout.pins, obs)
                assert reader.rank == rank
                _, word = reader.complete(reader.features(0))
            assert len(reader.free) == (0 if single else n-rank)
            assert all(sum(word[v] for v in row) % 2 == bit for row, bit in obs)
            results.append(word)
        checks += literal_pair(case, 107, results, (40232, 40446))
        print("finite signed layout, single site, identical rank, adjacent optimum prices",
              decorated, single, (4+int(single))*n+2*t+rank, (40232, 40446))
    return checks


if __name__ == "__main__":
    check_small_cuts()
    for size in (20, 132, 244):
        growing(size)
    print("registered clause evaluations for pairs with identical rank", sum(physical(d) for d in (False, True)))
