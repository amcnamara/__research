"""Two crossing parity checks on three unlabelled parallel-rail regions of both original files."""

from fractions import Fraction
from random import Random
from types import SimpleNamespace

import networkx as nx

from check_amplified_named_sat_words_from_reversible_preparations import literal_loss
from check_perfect_matchings_from_received_prism_ports import setup
from check_registered_cyclic_planar_sat_words import checked_repeated_words
from check_signed_two_use_matchings_on_both_prism_shores import paired_parity, rejected
from disjoint_name_pairs_at_the_original_planar_sat_floor import physical_port_equations
from hot_rows_and_cold_hard_equations_on_the_genuine_sat_restriction import COLD_CELL
from included_rows_at_one_common_sat_temperature import grid_weight
from joining_planar_prism_matching_regions_at_recovered_edge_cuts import JoinedReference, JoinedShore
from measuring_supported_affine_codes_on_planar_sat_ornaments import physical_spin_check
from planar_matchings_with_parities_on_reused_prism_ports import PlaneMatchingReference
from shore_syndrome_intersections_on_numbered_sat_prisms import MeasuredShoreReference
from signed_prism_ports_as_general_perfect_matchings import GeneralMatchingReference


def rails(prism):
    edges = list(prism.edges)
    color = nx.bipartite.color(prism)
    constant, query = [v for v in prism if not color[v]][:2]
    comparisons = []
    extra = [[constant], []]
    for side in (0, 1):
        def at(i, pos):
            return len(prism) + 12*i + (0 if color[edges[i][0]] ^ side else 5) + pos

        for i in (0, 4, 8):
            for pos in (3, 5):
                for j in (i, i+2):
                    comparisons.append((at(j, pos), at(j+1, pos), 0))
        comparisons.extend((at(u, 6), at(v, 6), 0) for u, v in
                           [(0, 2), (1, 4), (3, 6), (5, 8), (7, 10), (9, 11)])
        for j in (0, 1):
            extra[j].extend(at(4*j+p, 4) for p in (0, 2, 5, 7))
    return comparisons, extra, query


def compact():
    prism = nx.circular_ladder_graph(4)
    checks, groups, _ = rails(prism)
    color = nx.bipartite.color(prism)
    old = sum(color[v] << v for v in prism)
    law = SimpleNamespace(n=len(prism), ends=list(prism.edges()))
    for sign in (0, 1):
        rows = [(0, (1 << a) | (1 << b), bit) for a, b, bit in checks]
        rows += [(0, sum(1 << v for v in row), t) for row, t in zip(groups, (sign, 0), strict=True)]
        for j, side in enumerate((old, old ^ ((1 << law.n)-1))):
            s = JoinedShore(law, side, rows, limit=1)
            assert s.rank == 2 and s.mass() == 17-(j ^ sign)
            assert len(s.join.regions) > 1 and max(r.info.rank for r in s.join.regions) == 1
            print("parallel branches", sign, j, s.mass(), s.join.retained)


def observations(prism, case, sign):
    comparisons, groups, query = rails(prism)
    obs = physical_port_equations(case, comparisons)
    for row, value in zip(groups, (sign, 0), strict=True):
        obs += paired_parity(case, row, value)
    names, b = physical_spin_check(case, (query,), 0)
    obs += tuple(((names[j], names[j+1]), b if not j else 0) for j in range(0, 28, 2))
    visited = [v for pair, _ in obs for v in pair]
    assert len(visited) == len(set(visited)) and set(names[-2:]).isdisjoint(visited)
    return obs, names[-2:]


def replay(decorated):
    prism, case, reader, pins, repeats = setup(decorated)
    q = grid_weight(COLD_CELL)**repeats
    words = []
    trials = []
    for sign in (0, 1):
        obs, query = observations(prism, case, sign)
        trials.append((obs, query))
        model = JoinedReference(reader, pins, obs, weight=q, limit=1)
        assert "rank" in rejected(lambda: PlaneMatchingReference(reader, pins, obs, weight=q, limit=1))
        assert "two nonunary" in rejected(lambda: GeneralMatchingReference(reader, pins, obs, weight=q))
        plane = PlaneMatchingReference(reader, pins, obs, weight=q)
        other = MeasuredShoreReference(reader, pins, obs, weight=q, width_limit=18)
        assert model.g == plane.g == other.g == 33
        assert model.fiber.logical_count * q < Fraction(1, 2**1000)
        assert other.measured_pair(query)[0] == Fraction(16+sign, 33)
        for s, unsplit in zip(model.shores, plane.shores, strict=True):
            assert s.mass() == unsplit.mass() and s.rank == 2
            assert max(r.info.rank for r in s.join.regions) == 1
            assert {frozenset(s.join.unrank(j).items()) for j in range(s.join.count)} == {
                frozenset(unsplit.signed.unrank(j).items()) for j in range(unsplit.count)}
        pair = model.draw_pair(query, Random(87214))
        rejected(lambda: model.draw_pair(obs[0][0], Random(71)))
        draw = model.draw(Random(77657))
        score, named = reader.native.complete(draw)
        assert all(named[v] == b for v, b in pins.items())
        assert all(named[u] ^ named[v] == t for (u, v), t in obs)
        assert literal_loss(case.native.printed, named, set(named)) == score
        words.append(named)
        print("format, sign, short rows, observations, query, ground XOR, draws, join lengths", decorated, sign,
              len(case.native.printed), len(obs), query, other.measured_pair(query)[0], pair,
              [len(s.join.regions) for s in model.shores])
    (a, u), (b, v) = trials
    assert u == v and [x for x, _ in a] == [y for y, _ in b]
    assert sum(x != y for x, y in zip(a, b, strict=True)) == 1
    print("full matching word costs", decorated,
          checked_repeated_words(reader.native, reader.fibers.pinned, repeats, words))


if __name__ == "__main__":
    compact()
    for layout in (False, True):
        replay(layout)
