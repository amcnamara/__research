"""A three-arm test with independently forbidden terminal states on both native formats."""

from fractions import Fraction
from random import Random
from types import SimpleNamespace

import networkx as nx

from check_amplified_named_sat_words_from_reversible_preparations import literal_loss
from check_perfect_matchings_from_received_prism_ports import setup
from check_registered_cyclic_planar_sat_words import checked_repeated_words
from check_signed_two_use_matchings_on_both_prism_shores import paired_parity, rejected
from hot_rows_and_cold_hard_equations_on_the_genuine_sat_restriction import COLD_CELL
from included_rows_at_one_common_sat_temperature import grid_weight
from measuring_supported_affine_codes_on_planar_sat_ornaments import physical_spin_check
from planar_matchings_with_parities_on_reused_prism_ports import PlaneMatchingReference, PlaneShore
from recovering_many_planar_matching_attachments_from_prism_parity_rows import AttachedReference, AttachedShore
from shore_syndrome_intersections_on_numbered_sat_prisms import MeasuredShoreReference


def rail(prism):
    ends = list(prism.edges)
    color = nx.bipartite.color(prism)
    constant, probe = [v for v in prism if not color[v]][:2]
    checks, marks = [], [[], [], [], [constant]]
    for side in (0, 1):
        def at(v, j):
            return len(prism)+12*v+(0 if color[ends[v][0]] ^ side else 5)+j
        def shift(v):
            # On the opposite shore the dormant A bit is 1 and B,C are 0.
            return len(prism)+12*v+int(not (color[ends[v][0]] ^ side))
        # Replace a perfect matching in the triangular prism by three parallel-pair gadgets.
        for j, (u, v) in enumerate(((0, 1), (2, 5), (3, 4))):
            x, y = 6+2*j, 7+2*j
            checks.extend(((at(u, 3), at(x, 6), shift(u)), (at(v, 3), at(y, 6), shift(v)),
                           (at(x, 3), at(y, 5), shift(x)), (at(x, 5), at(y, 3), shift(y))))
            marks[j].extend([at(u, 4), at(v, 4), at(x, 4)])
            marks[3].append(at(y, 4))
        cycle = (0, 2, 1, 4, 5, 3)
        for i, u in enumerate(cycle):
            checks.append((at(u, 5), at(cycle[i-1], 6)))
    return checks, marks, probe


def compact():
    prism = nx.circular_ladder_graph(4)
    checks, marks, _ = rail(prism)
    colors = nx.bipartite.color(prism)
    old = sum(colors[v] << v for v in prism)
    law = SimpleNamespace(n=len(prism), ends=list(prism.edges))
    for bit in (0, 1):
        rows = [(0, sum(1 << u for u in group), 0) for group in checks]
        rows += [(0, sum(1 << u for u in group), b) for group, b in zip(marks, [0, 1, 1, bit], strict=True)]
        for x in (old, old ^ 255):
            s = AttachedShore(law, x, rows)
            plane = PlaneShore(law, x, rows)
            print("compact", bit, x, len(s.graph), s.rank, s.mass(), s.join.price, s.join.width,
                  [l.transforms(set()) for l in s.join.leaves])
            assert s.mass() == plane.mass() == (1+bit if x == old else 2-bit)
            assert len(s.join.leaves) == 3 and s.join.price == 2 and s.join.width == 1
            assert sorted(l.transforms(set())[0] for l in s.join.leaves) == [(1, 0), (1, 1), (1, 1)]


def observation(prism, case, bit):
    checks, marks, probe = rail(prism)
    obs = tuple(row for group in checks for row in paired_parity(case, group, 0))
    for group, rhs in zip(marks, [0, 1, 1, bit], strict=True):
        obs += paired_parity(case, group, rhs)
    names, offset = physical_spin_check(case, (probe,), 0)
    obs += tuple(((names[j], names[j+1]), offset if not j else 0) for j in range(0, 28, 2))
    assert len({v for pair, _ in obs for v in pair}.union(names[-2:])) == 2*len(obs)+2
    return obs, tuple(names[-2:])


def raw(decorated):
    prism, case, reader, pins, repeats = setup(decorated)
    q = grid_weight(COLD_CELL)**repeats
    words = []
    for bit in (0, 1):
        obs, query = observation(prism, case, bit)
        if bit:
            assert query == oldquery
            assert sum(a != b for a, b in zip(oldobs, obs, strict=True)) == 1
            assert [x for x, _ in oldobs] == [x for x, _ in obs]
        else:
            oldobs, oldquery = obs, query
        model = AttachedReference(reader, pins, obs, weight=q, limit=2)
        plane = PlaneMatchingReference(reader, pins, obs, weight=q)
        assert "budget" in rejected(lambda: PlaneMatchingReference(reader, pins, obs, weight=q, limit=2))
        other = MeasuredShoreReference(reader, pins, obs, weight=q, width_limit=18)
        p = other.measured_pair(query)[0]
        print("raw", decorated, len(case.native.printed), len(obs), query, bit, other.minima.weights, p)
        assert model.g == other.g == plane.g == 3 and p == Fraction(2-bit, 3)
        assert model.fiber.logical_count * q < Fraction(1, 2**1000)
        for s, unsplit in zip(model.shores, plane.shores, strict=True):
            assert s.mass() == unsplit.mass() and s.rank == 4
            assert len(s.join.leaves) == 3 and s.join.price == 2 and s.join.width == 1
            assert sorted(l.transforms(set())[0] for l in s.join.leaves) == [(1, 0), (1, 1), (1, 1)]
            assert {frozenset(s.join.unrank(j).items()) for j in range(s.join.count)} == {
                frozenset(unsplit.signed.unrank(j).items()) for j in range(unsplit.count)}
        rng = Random(19134+bit)
        print("drawn pair", model.draw_pair(query, rng))
        loss, full = reader.native.complete(model.draw(rng))
        assert all(full[x] == b for x, b in pins.items())
        assert all(full[x] ^ full[y] == b for (x, y), b in obs)
        assert loss == literal_loss(case.native.printed, full, set(full))
        words.append(full)
    print("full", decorated, checked_repeated_words(reader.native, reader.fibers.pinned, repeats, words))


if __name__ == "__main__":
    compact()
    for layout in (False, True):
        raw(layout)
