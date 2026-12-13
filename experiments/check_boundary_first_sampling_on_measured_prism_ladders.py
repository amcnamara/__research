"""Two interlocked four-leg ladders on both native formats."""

from fractions import Fraction
from random import Random
from types import SimpleNamespace

import networkx as nx

from check_amplified_named_sat_words_from_reversible_preparations import literal_loss
from check_few_field_draws_from_original_numbered_sat_stars import physical_pins
from joining_cyclic_planar_sat_piece_interfaces import NumberedCyclicSAT
from planar_independent_sets_in_named_buffered_sat_reference_words import (
    independent_set_print, triangle_rich_cubic,
)
from check_registered_cyclic_planar_sat_words import checked_repeated_words
from check_signed_two_use_matchings_on_both_prism_shores import paired_parity, rejected
from hot_rows_and_cold_hard_equations_on_the_genuine_sat_restriction import COLD_CELL
from included_rows_at_one_common_sat_temperature import grid_weight
from measuring_supported_affine_codes_on_planar_sat_ornaments import physical_spin_check
from planar_matchings_with_parities_on_reused_prism_ports import PlaneMatchingReference, PlaneShore
from unranking_four_edge_prism_matchings_before_private_edge_pins import FourReference, FourShore
from shore_syndrome_intersections_on_numbered_sat_prisms import MeasuredShoreReference



PORTS = (0, 3, 7, 4)
MARKS = [(0, 1), (3, 7), (5, 6)]
JOINT = (0, 4)


def twin():
    g = nx.disjoint_union(nx.ladder_graph(4), nx.ladder_graph(4))
    g.add_edges_from((v, PORTS[(j+1) % 4]+8) for j, v in enumerate(PORTS))
    return g, [dict(enumerate(range(8))), dict(enumerate(range(8, 16)))]


def program(g, blocks, switch, *, compact):
    prism = nx.circular_ladder_graph(2*((len(g)+5)//6))
    ends = list(prism.edges)
    color = nx.bipartite.color(prism)
    constant, probe = [v for v in prism if not color[v]][:2]
    old = sum(color[v] << v for v in prism)
    checks, private, shared = [], [[] for _ in blocks], []
    for side in (0, 1):
        def at(v, j):
            return len(prism)+12*v+(0 if color[ends[v][0]] ^ side else 5)+j
        nominated = {v: min(g[v]) for v in g}
        for i, d in enumerate(blocks):
            for v, w in ((1, 0), (7, 3), (5, 6)):
                nominated[d[v]] = d[w]
                private[i].append(at(d[v], 4))
            nominated[d[4]] = d[0]
            shared.append(at(d[4], 4))
        if compact:
            nominated[3] = 15
            shared.append(at(3, 4))
        ports = {}
        for v in g:
            order = sorted(set(g[v])-{nominated[v]})+[nominated[v]]
            for w, j in zip(order, (5, 6, 3), strict=True):
                ports[v, w] = at(v, j)
        for v, w in g.edges:
            sites = [ports[v, w], ports[w, v]]
            if (nominated[v] == w) ^ (nominated[w] == v):
                u = v if nominated[v] == w else w
                sites.append(len(prism)+12*u+int(not (color[ends[u][0]] ^ side)))
            checks.append((sites, 0))
    if compact:
        shared.append(constant)
    else:
        private[0].append(constant)
    checks.extend((sites, 1 ^ (switch if not compact and j == 0 else 0)) for j, sites in enumerate(private))
    checks.append((shared, ((len(blocks)+int(compact)) % 2) ^ (switch if compact else 0)))
    assert len(set(v for sites, _ in checks for v in sites)) == sum(len(sites) for sites, _ in checks)
    return prism, old, checks, probe


def typed(g, blocks, bit, compact=False):
    prism, old, checks, _ = program(g, blocks, bit, compact=compact)
    law = SimpleNamespace(n=len(prism), ends=list(prism.edges))
    return law, old, [(0, sum(1 << v for v in sites), rhs) for sites, rhs in checks]


def small():
    for bit in (0, 1):
        law, old, rows = typed(*twin(), bit, True)
        for x in (old, old ^ ((1 << law.n)-1)):
            s = FourShore(law, x, rows)
            print("typed", bit, x, s.rank, s.join.width, s.join.price, s.constant, s.join.count)
            assert s.constant == 9 and s.join.count == (5 if bit ^ int(x != old) else 11)
            assert len(s.join.cells) == 2 and s.join.width == 1 and s.join.price == 2
            other = PlaneShore(law, x, rows)
            assert s.mass() == other.mass()
            assert {frozenset(s.join.unrank(j).items()) for j in range(s.join.count)} == {
                frozenset(other.signed.unrank(j).items()) for j in range(other.count)}


def observation(prism, case, bit):
    test, _, checks, probe = program(*twin(), bit, compact=True)
    assert list(test.edges) == list(prism.edges)
    obs = tuple(row for sites, rhs in checks for row in paired_parity(case, sites, rhs))
    names, offset = physical_spin_check(case, (probe,), 0)
    obs += tuple(((names[j], names[j+1]), offset if not j else 0) for j in range(0, 28, 2))
    assert len({v for pair, _ in obs for v in pair}.union(names[-2:])) == 2*len(obs)+2
    return obs, tuple(names[-2:])


def raw(decorated):
    prism = nx.circular_ladder_graph(6)
    rich, _ = triangle_rich_cubic(prism)
    case = independent_set_print(rich, decorated, repeats=1, seed=38070+decorated)
    pins = physical_pins(case, case.frame(0, Random(403)))
    repeats = 2*len(rich) + 31
    reader = NumberedCyclicSAT(case.native.printed)
    print("acquired", decorated, len(case.native.printed), repeats)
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
        model = FourReference(reader, pins, obs, weight=q, limit=2)
        plane = PlaneMatchingReference(reader, pins, obs, weight=q)
        assert "budget" in rejected(lambda: PlaneMatchingReference(reader, pins, obs, weight=q, limit=2))
        other = MeasuredShoreReference(reader, pins, obs, weight=q, width_limit=18)
        p = other.measured_pair(query)[0]
        print("raw", decorated, len(case.native.printed), len(obs), query, bit, other.minima.weights, p)
        assert model.g == other.g == plane.g == 144 and p == Fraction(5+6*bit, 16)
        # At row six the A comparison tests the internal edge (2,6).
        # Its duplicate is still free and can be measured with fifteen new pairs.
        colors = nx.bipartite.color(prism)
        position = len(prism) + 12*6 + (0 if colors[list(prism.edges)[6][0]] else 5) + 4
        pinned = []
        for answer in (0, 1):
            obs2 = obs + paired_parity(case, [position], answer)
            assert len({v for pair, _ in obs2 for v in pair}.union(query)) == 2*len(obs2)+2
            fixed = MeasuredShoreReference(reader, pins, obs2, weight=q, width_limit=18)
            pinned.append(fixed.g)
        assert pinned == ([81, 63] if not bit else [18, 126])
        print("physical pin counts", pinned)
        assert model.fiber.logical_count * q < Fraction(1, 2**1000)
        for s, unsplit in zip(model.shores, plane.shores, strict=True):
            assert s.mass() == unsplit.mass() and s.rank == 3
            assert len(s.join.cells) == 2 and s.join.price == 2 and s.join.width == 1
            assert sorted(leaf.rank for leaf in s.join.cells) == [1, 1]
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
    small()
    for layout in (False, True):
        raw(layout)
