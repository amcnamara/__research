"""Signed ladder controls on the actual printed prism and a growing planar-width comparison."""

from fractions import Fraction
from random import Random
from types import SimpleNamespace

import networkx as nx

from check_amplified_named_sat_words_from_reversible_preparations import literal_loss
from check_few_field_draws_from_original_numbered_sat_stars import physical_pins
from check_registered_cyclic_planar_sat_words import checked_repeated_words
from check_signed_two_use_matchings_on_both_prism_shores import paired_parity, rejected
from disjoint_name_pairs_at_the_original_planar_sat_floor import physical_port_equations
from hot_rows_and_cold_hard_equations_on_the_genuine_sat_restriction import COLD_CELL
from included_rows_at_one_common_sat_temperature import grid_weight
from joining_cyclic_planar_sat_piece_interfaces import NumberedCyclicSAT
from measuring_supported_affine_codes_on_planar_sat_ornaments import physical_spin_check
from named_parities_on_observed_planar_sat_fibers import NamedParityFiber
from perfect_matchings_in_received_exact_one_prism_ports import EmptyShore
from planar_independent_sets_in_named_buffered_sat_reference_words import (
    independent_set_print, triangle_rich_cubic,
)
from planar_matchings_with_parities_on_reused_prism_ports import (
    PlaneMatchingReference, PlaneShore, SignedPlane, edge, reduce_equations,
)
from shore_syndrome_intersections_on_numbered_sat_prisms import MeasuredShoreReference
from signed_prism_ports_as_general_perfect_matchings import GeneralMatchingReference, GeneralShore


def packet(r, graph=None, first=None):
    """Install a comparison for each edge, and one cross-shore XOR of duplicate positions."""
    if graph is None:
        graph = nx.circular_ladder_graph(r)
        first = {v: v ^ 1 for v in graph}
    prism = nx.circular_ladder_graph(2 * ((len(graph) + 6)//6))
    old_edges = list(prism.edges())
    color = nx.bipartite.color(prism)
    old = sum(color[v] << v for v in prism)
    checks = []
    taps = [[], []]
    for side in (0, 1):
        def active(v):
            return len(prism) + 12*v + (0 if color[old_edges[v][0]] ^ side else 5)

        port = {}
        for v in graph:
            order = sorted(set(graph[v]) - {first[v]}) + [first[v]]
            for u, digit in zip(order, (5, 6, 3), strict=True):
                port[v, u] = active(v) + digit
        for u, v in sorted(edge(a, b) for a, b in graph.edges):
            a, b = port[u, v], port[v, u]
            if (u, v) == (0, 1) and side == 0:
                relay = active(len(graph))
                checks.extend(((a, relay+3, 0), (b, relay+4, 0)))
            else:
                checks.append((a, b, 0))
        taps[side] = [active(i) + 4 for i in range(0, 2*r, 2)]
        if side == 0:
            probe = active(1) + 4
    return prism, old, checks, taps, probe


def typed(data, sign, *, swapped=False, shorter=()):
    prism, old, checks, taps, probe = data
    sites = [v for i, row in enumerate(taps) for j, v in enumerate(row)
             if i not in shorter or j not in {0, len(row)//2}]
    if swapped:
        offset, probe = [v for v in prism if not (old >> v & 1)][:2]
        sites.append(offset)
    rows = [(0, (1 << u) ^ (1 << v), b) for u, v, b in checks]
    rows.append((0, sum(1 << i for i in sites), sign))
    return SimpleNamespace(n=len(prism), ends=list(prism.edges())), old, rows, probe


def physical(data, case, sign, *, swapped=False):
    prism, old, checks, taps, probe = data
    sites = taps[0] + taps[1]
    if swapped:
        offset, probe = [v for v in prism if not (old >> v & 1)][:2]
        sites.append(offset)
    obs = physical_port_equations(case, checks) + paired_parity(case, sites, sign)
    names, offset = physical_spin_check(case, (probe,), 0)
    obs += tuple(((names[j], names[j+1]), offset if not j else 0) for j in range(0, 28, 2))
    touched = [a for pair, _ in obs for a in pair]
    assert len(set(touched)) == len(touched) and set(names[-2:]).isdisjoint(touched)
    return obs, names[-2:]

def actual_print(decorated, *, registered=True):
    data = packet(6)
    rich, _ = triangle_rich_cubic(data[0])
    case = independent_set_print(rich, decorated, repeats=1, seed=38070+decorated)
    pins = physical_pins(case, case.frame(0, Random(403)))
    repeats = 2*len(rich) + 31
    weight = grid_weight(COLD_CELL)**repeats
    reader = NumberedCyclicSAT(case.native.printed)
    print("acquired", decorated, len(case.native.printed), repeats)
    chosen = []
    for swapped in (False, True):
        witnesses = []
        for bit in (0, 1):
            obs, query = physical(data, case, bit, swapped=swapped)
            witnesses.append((obs, query))
            model = PlaneMatchingReference(reader, pins, obs, weight=weight)
            assert "two nonunary" in rejected(lambda: GeneralMatchingReference(reader, pins, obs, weight=weight))
            assert "budget" in rejected(lambda: PlaneMatchingReference(reader, pins, obs, weight=weight, limit=0))
            masses = [s.mass() for s in model.shores]
            wanted = [243 * (31, 3)[bit], 729 * (18, 2)[bit ^ swapped]]
            assert sorted(masses) == sorted(wanted)
            assert all(s.signed.rank == 1 and len(s.constraints) == 1 and len(s.constraints[0][0]) == 6
                       for s in model.shores)
            assert model.fiber.logical_count * weight < Fraction(1, 2**1000)
            other = MeasuredShoreReference(reader, pins, obs, weight=weight, width_limit=18)
            assert other.minima.weights == masses
            p = Fraction(wanted[1] + (0 if swapped else 243*(5, 1)[bit]), sum(wanted))
            assert p == other.measured_pair(query)[0]
            cells = []
            for x in (0, 1):
                for y in (0, 1):
                    pinned = NamedParityFiber(reader.native, model.ref, obs + (((query[0],), x), ((query[1],), y)))
                    assert 2*pinned.lift_count == model.fiber.lift_count
                    mass = 0
                    for s in model.shores:
                        try:
                            mass += PlaneShore(model.law, s.old, pinned.logical).mass()
                        except EmptyShore:
                            continue
                    cells.append(mass)
            assert cells == [model.g*(p if i in (1, 2) else 1-p) for i in range(4)]
            pair = model.draw_pair(query, Random(5900+bit))
            rejected(lambda: model.draw_pair(obs[0][0], Random(0)))
            print("sign, exchanged, observations, query, matching masses, four cells, exact ground XOR, width, sample",
                  bit, swapped, len(obs), query, sorted(masses), cells, p, [s.width for s in other.minima.shores], pair)
            if swapped:
                word = model.draw(Random(133*bit+71))
                loss, named = reader.native.complete(word)
                assert all(named[v] == b for v, b in pins.items())
                assert all(named[v] ^ named[u] == b for (v, u), b in obs)
                assert loss == literal_loss(case.native.printed, named, set(named))
                chosen.append(named)
        (a, u), (b, v) = witnesses
        assert u == v and [x for x, _ in a] == [y for y, _ in b]
        assert sum(x != y for x, y in zip(a, b, strict=True)) == 1
    if registered:
        print("switched original scores", decorated,
              checked_repeated_words(reader.native, reader.fibers.pinned, repeats, chosen))

def plane_inventory():
    """Exercise signed orientation, empty/disconnected minors, and every returned matching."""
    checked = sectors = words = zeros = 0
    rng = Random(77201)

    def matchings(active):
        if not active:
            yield frozenset()
            return
        v = min(active)
        for w in active.intersection(g[v]):
            for rest in matchings(active - {v, w}):
                yield rest | {edge(v, w)}

    graphs = [g for g in nx.graph_atlas_g() if len(g) <= 6 and not len(g) % 2]
    graphs.extend([nx.circular_ladder_graph(6), nx.disjoint_union(nx.cycle_graph(4), nx.cycle_graph(4))])
    for g in graphs:
        if not nx.check_planarity(g)[0]:
            continue
        labels = {edge(u, v): rng.randrange(8) for u, v in g.edges}
        plane = SignedPlane(g, labels, 0, 3)
        expected = [set() for _ in range(8)]
        for matching in matchings(set(g)):
            mask = 0
            for e in matching:
                mask ^= labels[e]
            expected[mask].add(matching)
        for t, valid in enumerate(expected):
            assert plane.count(g, t) == len(valid)
            plane.target = t
            got = set()
            for i in range(len(valid)):
                mate = plane.unrank(i)
                got.add(frozenset(edge(x, mate[x]) for x in g))
            assert got == valid
            words += len(got)
            zeros += not valid
            sectors += 1
        checked += 1
    print("planar graphs, signed sectors, true zero sectors, unranked matchings", checked, sectors, zeros, words)


def typed_ladders():
    for r in (6, 10, 14, 30):
        data = packet(r)
        for bit in (0, 1):
            law, old, rows, _ = typed(data, bit)
            for j, side in enumerate((old, old ^ ((1<<law.n)-1))):
                model = PlaneShore(law, side, rows)
                assert model.signed.rank == 1 and len(model.constraints[0][0]) == r
                assert "two nonunary" in rejected(lambda: GeneralShore(law, side, rows))
                vals = model.signed.transforms(model.graph)
                assert (vals[0] - abs(vals[1])) == (6, 4)[j]
                if bit:
                    assert model.count == (3, 2)[j]
                else:
                    assert model.count >= 2**(r//2)
                print("ladder length, observed sign, shore, character counts, conditioned mass",
                      r, bit, j, vals, model.count)
    # Drop a whole cut on both shores. Now either remaining XOR has even cut count.
    data = packet(6)
    for bit in (0, 1):
        law, old, rows, _ = typed(data, bit, shorter=(0, 1))
        for j, side in enumerate((old, old ^ ((1<<law.n)-1))):
            if bit:
                assert "opposed" in rejected(lambda: PlaneShore(law, side, rows))
                continue
            model = PlaneShore(law, side, rows)
            assert model.signed.rank == 0 and model.count == (34, 20)[j]
            args = reduce_equations(model.graph, model.ports.taps, model.constraints, degree_rows=False)
            plain = SignedPlane(model.graph, *args)
            assert plain.rank == 1 and plain.count(model.graph, plain.target ^ 1) == 0
            assert list(map(abs, plain.transforms(model.graph))) == [model.count, model.count]
    print("degree-row reductions and exact zero via signed cancellation", 4)


if __name__ == "__main__":
    plane_inventory()
    typed_ladders()
    for layout in (False, True):
        actual_print(layout)
