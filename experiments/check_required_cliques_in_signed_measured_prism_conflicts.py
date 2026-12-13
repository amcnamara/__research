"""Reconstruct required hits on actual ports. Check the weighted reduction and physical outputs."""

from fractions import Fraction as F
from itertools import combinations, product
from math import comb, factorial, prod
from random import Random

import networkx as nx

from all_matching_sizes_on_measured_sat_prism_ports import MonomerShore
from check_amplified_named_sat_words_from_reversible_preparations import literal_loss
from check_few_field_draws_from_original_numbered_sat_stars import physical_pins
from check_registered_cyclic_planar_sat_words import checked_repeated_words
from check_shared_matching_ports_on_the_numbered_sat_prism import active, arguments, reject
from check_two_unmeasured_names_in_a_guarded_sat_prism import spins, sector_count
from conditioning_on_exceptional_vertices_in_numbered_prism_laws import ExceptionalHardCore, exception_reference
from disjoint_name_pairs_at_the_original_planar_sat_floor import physical_port_equations, port_layout
from hot_rows_and_cold_hard_equations_on_the_genuine_sat_restriction import COLD_CELL
from included_rows_at_one_common_sat_temperature import grid_weight
from joining_cyclic_planar_sat_piece_interfaces import NumberedCyclicSAT
from mixed_private_gates_from_received_prism_observations import PrivateGateShore
from named_parities_on_observed_planar_sat_fibers import NamedParityFiber
from perfect_matchings_in_received_exact_one_prism_ports import EmptyShore, ReceivedMatchingReference, exact_permanent
from planar_independent_sets_in_named_buffered_sat_reference_words import independent_set_print, triangle_rich_cubic
from pricing_observed_planar_sat_frames_at_the_native_verifier import ObservedFramePrices
from required_cliques_in_signed_measured_prism_conflicts import (
    ModuleShore, ReceivedModuleReference, ReceivedTiltReference, contract,
    mandatory_layers, small_modules, tilted_count,
)
from signed_prism_ports_as_general_perfect_matchings import GeneralShore
from two_unmeasured_sat_names_in_a_parsimonious_prism import ComparedPrismReference, GuardedPrism, ThreeFillShore


def forced_pairs(graph, indices):
    rows = [((u, 0), (v, 0)) for u, v in sorted(graph.edges)]
    job = GuardedPrism(None, *port_layout(len(graph), rows, reserve=0))
    start = 3+job.source_edges
    for j in indices:
        # The third service indicator must equal a known zero on a fresh source coordinate.
        k = 3+j
        _, v = list(job.prism.edges())[k]
        zero = len(job.prism)+12*k+nx.bipartite.color(job.prism)[v]
        job.checks += ((active(job.prism, start+j)+3, zero, 0),)
    return job


def biased_claw(high):
    g = nx.Graph([(0, 1), (1, 2), (1, 3)])
    job = forced_pairs(g, [0])
    assert job.spare == 4
    # Both sources for each nonprobe leaf now have the single-fill orientation at occupation.
    def switch(a):
        return int((a-len(job.prism))//12 in (8, 10))

    checks = [(a, b, h ^ switch(a) ^ switch(b)) for a, b, h in job.checks]
    u, offset = active(job.prism, 4)+2, 0
    for j in range(14, 18):
        base = active(job.prism, j)
        checks.append((u, base+3, high ^ offset))
        u, offset = base+4, high
    job.checks = tuple(checks)
    job.spare = 0
    return job


def stable_sets(graph):
    assert len(graph) <= 12
    for size in range(len(graph)+1):
        for group in combinations(graph, size):
            if all(not graph.has_edge(u, v) for u, v in combinations(group, 2)):
                yield frozenset(group)


def maximum(graph, multiplicity):
    return max(sum(multiplicity[v] for v in group) for group in stable_sets(graph))


def exact(graph, weights, required=()):
    return sum(prod(weights[v] for v in group) for group in stable_sets(graph)
               if all(group & s for s in required))


def ordinary(graph, weights, rel, failure, rng):
    # Deliberately move the exact positive total to either allowed endpoint.
    return exact(graph, weights)*(1+(rel if rng.getrandbits(1) else -rel))


def local():
    for g, expected in [(nx.star_graph(3), (9, 5, 2)), (nx.complete_graph(3), (4, 2, 0))]:
        for q, truth in zip((0, 1, 3), expected, strict=True):
            job = forced_pairs(g, range(q))
            args = arguments(job)
            assert ThreeFillShore(*args).count == truth*job.ground_factor
            if truth:
                assert ModuleShore(*args).mass(exact_permanent) == truth*job.ground_factor
            else:
                reject("infeasible", ModuleShore, *args)
    for high, mass in ((0, 30348), (1, 44928)):
        args = arguments(biased_claw(high))
        sh = ModuleShore(*args)
        assert sh.mass(exact_permanent) == ThreeFillShore(*args).count == mass
        assert PrivateGateShore(*args).mass(F(1,100)) == mass
        assert sorted(sh.weights.values()) == sorted([1, F(1,4), F(1,4), 16 if high else F(1,16)])
    checks, zeros = 0, 0
    eta = F(1, 2048)
    rng = Random(8541)
    for g in nx.graph_atlas_g():
        if len(g) > 5:
            break
        cliques = [frozenset(c) for c in nx.enumerate_all_cliques(g) if len(c) <= 3]
        weights = {i: F(1 << rng.randrange(16), 1 << rng.randrange(16)) for i in g}
        for pair in product(cliques, repeat=2):
            expected = exact(g, weights, pair)
            got = tilted_count(g, weights, pair, maximum, ordinary, eta, eta, rng)
            assert abs(expected-got) <= eta*expected
            zeros += int(expected == 0)
            checks += 1
    print("claw 9/5/2, triangle 4/2/0, signed bias 30348/44928, tilted checks, zeros",
          checks, zeros, flush=True)


def crown_board(r):
    small = nx.complete_bipartite_graph(4, 4)
    small.remove_edges_from((i, i+4) for i in range(4))
    board = nx.convert_node_labels_to_integers(nx.line_graph(nx.complete_bipartite_graph(r, r)),
                                               ordering="sorted")
    graph = nx.relabel_nodes(nx.lexicographic_product(board, small),
                             {(i, j): 8*i+j for i in board for j in small})
    rows = [((u, 0), (v, 0)) for u, v in sorted(graph.edges)]
    rows.append(((0, 0), (5, 0), (8, 0)))
    job = GuardedPrism(None, *port_layout(len(graph), rows, reserve=0))
    return job, graph


def growing(r):
    job, graph = crown_board(r)
    law, old, logical = arguments(job)
    sh = ModuleShore(law, old, logical)
    assert len(sh.graph) == 8*r*r and len(sh.quotient) == r*r and len(sh.needed) == 1
    assert set(sh.blocks) == {frozenset(range(8*i, 8*i+8)) for i in range(r*r)}
    assert set(map(frozenset, sh.graph.edges)) == set(map(frozenset, graph.edges))
    assert sorted(sum(d.values()) for d in sh.table.values()) == [9, 18]+[34]*(r*r-2)
    assert sh.mass(exact_permanent) == job.ground_factor*27*sum(
        comb(r-1, k)**2*factorial(k)*34**k for k in range(r))
    if r >= 3:
        # The duplicate endpoint of an induced path creates an induced fork.
        u, v, w, z = [8*i for i in (0, 1, r+1, r+2)]
        assert set(map(frozenset, graph.subgraph([u, u+1, v, w, z]).edges)) == {
            frozenset(e) for e in [(u, v), (u+1, v), (v, w), (w, z)]}
    assert (graph.number_of_nodes()+1).bit_length()-1 < 8*r*r-13*r
    if r == 2:
        reject("more than two nonunary", GeneralShore, law, old, logical)
        reject("more than two active", PrivateGateShore, law, old, logical)
        reject("clique", MonomerShore, law, old, logical)
        reject("no deletion set", ExceptionalHardCore, graph, (1,)*len(graph))
    rng = Random(543+r)
    # Scramble the recovered graph names and do not supply the old blocks.
    # Biasing the distinguished position prices its individual occupation.
    for high in (F(1,16), F(16)):
        rename = dict(enumerate(rng.sample(range(1000, 2000), len(graph))))
        fresh = nx.relabel_nodes(graph, rename)
        weights = {v: (high if v == rename[0] else F(1)) for v in fresh}
        needed = [frozenset(rename[v] for v in (0, 5, 8))]
        blocks = small_modules(fresh)
        quotient, table, projected = contract(fresh, weights, needed, blocks)
        assert len(blocks) == r*r
        total = sum(F(exact_permanent(m.matrix), d)
                    for _, m, d in mandatory_layers(quotient, table, projected))
        assert 3*total*job.ground_factor == (high+2)*sh.mass(exact_permanent)
    for _ in range(4):
        word = sh.draw(exact_permanent, rng)
        assert all(((word >> a) ^ (word >> b)) & 1 == h for a, b, h in job.checks)
        bits = [(word >> a & 1)^h for a, h in job.taps]
        assert bits[0]+bits[5]+bits[8] == 1
        assert not any(bits[a] and bits[b] for a, b in graph.edges)
    print("crown board, variables, logical joins, recovered modules, normalized mass",
          r, len(graph), len(logical), len(sh.blocks), sh.mass(exact_permanent)/job.ground_factor,
          flush=True)


def physical(decorated):
    jobs = [biased_claw(h) for h in (0, 1)]
    prism = jobs[0].prism
    rich, _ = triangle_rich_cubic(prism)
    case = independent_set_print(rich, decorated, repeats=1, seed=12253+decorated)
    reader = NumberedCyclicSAT(case.native.printed)
    pins = physical_pins(case, case.frame(0, Random(5448)))
    prices = ObservedFramePrices.received(reader)
    R = 2*len(rich)+31
    weight = grid_weight(COLD_CELL)**R
    (first, a), (other, b) = [j.physical(case) for j in jobs]
    assert a == b and [s for s, _ in first] == [s for s, _ in other]
    assert sum(x != y for x, y in zip(first, other, strict=True)) == 1
    words, expected = [], []
    for i, (job, den, mass) in enumerate(zip(jobs, (281, 26), (30348, 44928), strict=True)):
        obs, probe = job.physical(case)
        assert len(obs) == 524 and len({v for s, _ in obs for v in s}) == 1048
        assert not set(probe).intersection(pins) and all(set(probe).isdisjoint(s) for s, _ in obs)
        model = ReceivedModuleReference(reader, pins, obs, weight=weight)
        sh, = model.shores
        assert len(sh.required) == 1 and nx.is_isomorphic(sh.graph, nx.star_graph(3))
        assert sh.mass(exact_permanent) == mass
        assert model.fiber.logical_count == 1 << 211 and model.fiber.lift_count == 1 << 6105
        assert model.law.q == weight < F(1, 1 << (7*R))
        reject("too many nonunit", ExceptionalHardCore, sh.graph, sh.weights)
        for op in (ReceivedMatchingReference, exception_reference):
            try:
                op(reader, pins, obs, weight=weight)
            except ValueError as exc:
                print("predecessor", op.__name__, str(exc), flush=True)
            else:
                raise AssertionError("an incumbent accepted the signed claw")
        reject("more than two nonunary", GeneralShore, model.law, sh.old, model.fiber.logical)
        reject("three distinct", MonomerShore, model.law, sh.old, model.fiber.logical)
        old = ComparedPrismReference(reader, pins, obs, weight=weight)
        assert old.g == mass
        joint = []
        for x, y in product((0, 1), repeat=2):
            fixed = obs+(((probe[0],), x), ((probe[1],), y))
            fiber = NamedParityFiber(reader.native, model.ref, fixed)
            assert 2*fiber.lift_count == model.fiber.lift_count
            joint.append(F(sector_count(old, fiber), 2*mass))
        assert joint == [F(25 if x^y else den-25, 2*den) for x, y in product((0, 1), repeat=2)]
        tilt = ReceivedTiltReference(reader, pins, obs, weight=weight)
        alt = tilt.draw(Random(410+i), maximum=maximum, ordinary=ordinary, recognize=lambda g: len(g) <= 12)
        labels = []
        for named in (alt, model.draw(Random(232+i))):
            assert model.law.energy(spins(model, named)) == model.law.floor
            cost, word = reader.native.complete(named)
            assert literal_loss(case.native.printed, word, set(word)) == cost
            assert all(word[u] == d for u, d in pins.items())
            assert all(word[u]^word[v] == d for (u, v), d in obs)
            bits = [(sum(word[v] for v in names)+d) % 2 for names, d in job.decoder(case)]
            assert bits[0]+bits[1] == 1 and not (bits[1] and (bits[2] or bits[3]))
            assert bits[0] == word[probe[0]] ^ word[probe[1]]
            labels.append((bits, cost))
        a, b, c = prices.prices(named).actual
        assert cost == a+b+c
        words.append(word)
        expected.append(R*(a+b)+c)
        print("layout, probe, mass, joint, widths, tilted and module draws", decorated, probe, mass,
              joint, [s.width for s in old.minima.shores], labels, flush=True)

    P, sites, rows, scores = checked_repeated_words(reader.native, reader.fibers.pinned, R, words)
    assert R == 487 and P == 389310 and tuple(expected) == scores
    print("repetition, pivots, sites, rows, registered scores, passes", R, P, sites, rows,
          scores, [16*loss < 45*P for loss in scores], flush=True)

    # Active shore requires one of two signed sources. Opposite shore permits all states.
    checks = [(active(prism, j)+3, active(prism, 2)+5+j, 1) for j in (0, 1)]
    old_zero = next(u for u, bit in nx.bipartite.color(prism).items() if not bit)
    checks.append((active(prism, 2)+3, old_zero, 0))
    obs = physical_port_equations(case, checks)
    model = ReceivedModuleReference(reader, pins, obs, weight=weight)
    old = ComparedPrismReference(reader, pins, obs, weight=weight)
    masses = [s.mass(exact_permanent) for s in model.shores]
    assert masses == old.minima.weights and sorted(masses) == [4*3**15, 3**18]
    print("two surviving shores, smaller fraction", min(masses)/sum(masses), flush=True)


if __name__ == "__main__":
    local()
    for side in (2, 3, 4):
        growing(side)
    for layout in (False, True):
        physical(layout)
