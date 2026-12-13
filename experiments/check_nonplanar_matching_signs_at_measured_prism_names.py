"""Both original printers, a signed K3,3 switch and an obstruction on one sector only."""

from fractions import Fraction
from random import Random

import networkx as nx

from check_amplified_named_sat_words_from_reversible_preparations import literal_loss
from check_perfect_matchings_from_received_prism_ports import setup
from check_registered_cyclic_planar_sat_words import checked_repeated_words
from check_signed_two_use_matchings_on_both_prism_shores import paired_parity, rejected
from disjoint_name_pairs_at_the_original_planar_sat_floor import physical_port_equations
from hot_rows_and_cold_hard_equations_on_the_genuine_sat_restriction import COLD_CELL
from included_rows_at_one_common_sat_temperature import grid_weight
from learning_nonplanar_pfaffian_signs_only_on_the_measured_prism_sector import CorrectedReference
from measuring_supported_affine_codes_on_planar_sat_ornaments import physical_spin_check
from planar_matchings_with_parities_on_reused_prism_ports import PlaneMatchingReference, edge
from shore_syndrome_intersections_on_numbered_sat_prisms import MeasuredShoreReference
from signed_prism_ports_as_general_perfect_matchings import GeneralMatchingReference


TEN = [(0, 1), (0, 2), (0, 6), (1, 5), (1, 7), (2, 4), (2, 8), (3, 4),
       (3, 5), (3, 8), (4, 6), (5, 9), (6, 7), (7, 9), (8, 9)]
A_TEN = [(0, 1), (2, 4), (3, 5), (6, 7), (8, 9)]


def fixture(large):
    if large:
        return nx.Graph(TEN), A_TEN
    return nx.complete_bipartite_graph(3, 3), [(0, 3), (1, 4), (2, 5)]


def packet(prism, case, large, bit):
    first, nominated = fixture(large)
    k = len(first)//2
    links = list(prism.edges)
    colors = nx.bipartite.color(prism)
    checks = []
    for side in (0, 1):
        def start(i):
            return len(prism) + 12*i + (0 if colors[links[i][0]] ^ side else 5)
        graph = nx.circular_ladder_graph(k) if side else first
        local = [(i, i+k) for i in range(k)] if side else nominated
        mate = {x: y for u, v in local for x, y in ((u, v), (v, u))}
        port = {}
        for v in graph:
            ordered = sorted(set(graph[v]) - {mate[v]}) + [mate[v]]
            for w, digit in zip(ordered, (5, 6, 3), strict=True):
                port[v, w] = start(v) + digit
        for u, v in sorted(edge(x, y) for x, y in graph.edges):
            if not side and (u, v) == nominated[0]:
                relay = start(len(first))
                checks.extend(((port[u, v], relay+3, 0), (port[v, u], relay+4, 0)))
            else:
                checks.append((port[u, v], port[v, u], 0))
        if not side:
            marked = [start(u)+4 for u, v in nominated[:3]]
            probe = start(nominated[0][1])+4
    obs = physical_port_equations(case, checks) + paired_parity(case, marked, bit)
    names, offset = physical_spin_check(case, (probe,), 0)
    obs += tuple(((names[j], names[j+1]), offset if j == 0 else 0) for j in range(0, 28, 2))
    assert len({v for pair, _ in obs for v in pair}.union(names[-2:])) == 2*len(obs)+2
    return obs, tuple(names[-2:])


def raw(decorated, registered=True):
    prism, case, reader, pins, repeats = setup(decorated)
    weight = grid_weight(COLD_CELL)**repeats
    print("rows, decorated, repeats", len(case.native.printed), decorated, repeats)
    words = []
    for large in (False, True):
        for bit in (1, 0):
            obs, query = packet(prism, case, large, bit)
            if bit:
                prior, first_query = obs, query
            else:
                assert query == first_query and sum(x != y for x, y in zip(prior, obs, strict=True)) == 1
                assert all(x == y for (x, _), (y, _) in zip(prior, obs, strict=True))
            other = MeasuredShoreReference(reader, pins, obs, weight=weight, width_limit=18)
            actual = other.measured_pair(query)[0]
            print("measure", large, bit, len(obs), query, other.minima.weights, actual)
            assert "two nonunary" in rejected(lambda: GeneralMatchingReference(reader, pins, obs, weight=weight))
            assert "planar" in rejected(lambda: PlaneMatchingReference(reader, pins, obs, weight=weight))
            rng = Random(9201+bit+2*large)
            def learned():
                return CorrectedReference(reader, pins, obs, rng, weight=weight, epsilon=Fraction(1, 2**36))
            if large and not bit:
                assert "no affine" in rejected(learned)
                assert sorted(other.minima.weights) == [0, 42]
                continue
            model = learned()
            assert not model.alarm and model.fiber.logical_count * weight < Fraction(1, 2**1000)
            positive = [w for w in other.minima.weights if w]
            assert [s.mass() for s in model.shores] == positive
            masses, p = (([24, 99], Fraction(35, 41)) if large else
                         ([1458, 2916], Fraction(7, 9)) if bit else ([972], Fraction(0)))
            assert sorted(positive) == masses and actual == p
            active, = [s for s in model.shores if not nx.check_planarity(s.graph)[0]]
            assert active.rank == 1
            pair = model.draw_pair(query, rng)
            named = model.draw(rng)
            loss, full = reader.native.complete(named)
            assert not model.alarm and all(full[v] == b for v, b in pins.items())
            assert all(full[v] ^ full[u] == b for (v, u), b in obs)
            assert loss == literal_loss(case.native.printed, full, set(full))
            print("matching, constant, pair, loss", active.model.total, active.constant, pair, loss)
            if bit:
                words.append(full)
    if registered:
        print("registered", decorated, checked_repeated_words(reader.native, reader.fibers.pinned, repeats, words))


if __name__ == "__main__":
    for layout in (False, True):
        raw(layout)
