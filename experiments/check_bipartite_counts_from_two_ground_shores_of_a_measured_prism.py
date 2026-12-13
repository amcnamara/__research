"""Cross-check the original two-name transfer and unweighted oracle calls."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import prod
from random import Random

import networkx as nx

from absorbing_incidence_weights_on_measured_prism_pairs import OpposedShore
from bipartite_counts_from_two_ground_shores_of_a_measured_prism import comparison, recover, schedule
from check_amplified_named_sat_words_from_reversible_preparations import literal_loss
from check_few_field_draws_from_original_numbered_sat_stars import physical_pins
from check_registered_cyclic_planar_sat_words import checked_repeated_words
from check_shared_matching_ports_on_the_numbered_sat_prism import arguments, reject
from check_two_unmeasured_names_in_a_guarded_sat_prism import spins, sector_count
from check_weighted_order_ideals_on_measured_prism_implications import both, small
from hot_rows_and_cold_hard_equations_on_the_genuine_sat_restriction import COLD_CELL
from included_rows_at_one_common_sat_temperature import grid_weight
from joining_cyclic_planar_sat_piece_interfaces import NumberedCyclicSAT
from named_parities_on_observed_planar_sat_fibers import NamedParityFiber
from planar_independent_sets_in_named_buffered_sat_reference_words import independent_set_print, triangle_rich_cubic
from pricing_observed_planar_sat_frames_at_the_native_verifier import ObservedFramePrices
from shores_of_measured_implications_with_a_bipartite_count_oracle import (
    BipartiteCountShore, EstimateIdeals, ReceivedBipartiteCountReference, clone_graph, satellites,
)
from signed_prism_ports_as_general_perfect_matchings import GeneralShore
from two_unmeasured_sat_names_in_a_parsimonious_prism import ComparedPrismReference, ThreeFillShore
from weighted_order_ideals_on_measured_prism_implications import IdealShore


def bis_exact(graph):
    """Enumerate occupied twin classes on one side, summing the other by free choices."""
    n = len(graph)//2
    groups = Counter(frozenset(graph[i]) for i in range(n))
    assert len(groups) <= 18
    assert all(i < n <= j or j < n <= i for i, j in graph.edges)
    total = 0
    for k in range(len(groups)+1):
        for selected in combinations(groups, k):
            covered = frozenset().union(*selected)
            total += prod(2**groups[s]-1 for s in selected)*2**(n-len(covered))
    return total


def oracle(graph, eps, failure, rng):
    sign = 1 if rng.getrandbits(1) else -1
    return bis_exact(graph)*(1+sign*eps)


def independent(g):
    return sum(all(not (take[i] and take[j]) for i, j in g.edges)
               for take in product((0, 1), repeat=len(g)))


def count_order(dag):
    # Small controls only, including the private unary attachments.
    return sum(all(row[u] or not row[v] for u, v in dag.edges)
               for bits in product((0, 1), repeat=len(dag)) for row in [dict(zip(dag, bits, strict=True))])


def census(g, copies, power, bounded, check_oracle=False):
    cmp = comparison(g, copies, power, bounded=bounded)
    law, old, rows = arguments(cmp.job)
    Z = independent(g)
    for a, expected in [(old, Z**copies), (old ^ ((1 << law.n)-1), 2**power)]:
        args = law, a, rows
        sh = BipartiteCountShore(*args)
        assert set(sh.weights.values()) <= {1}
        assert nx.dag_longest_path_length(sh.poset) <= (1 if a == old else 0)
        assert sh.mass(count_order) == expected*cmp.base
        assert ThreeFillShore(*args).count == expected*cmp.base
        degrees = Counter(i for table in sh.tables if len(table.roots) == 2 for i in table.roots)
        if bounded:
            assert max(degrees.values(), default=0) <= 3
        else:
            assert all(len(s["members"]) == 1 for _, s in sh.poset.nodes(data=True))
        if check_oracle:
            rng = Random(428)
            count = EstimateIdeals(len(sh.expanded), F(1, 4), oracle, rng)
            assert abs(sh.mass(count)/(expected*cmp.base)-1) <= count.eta
            word = sh.draw(count, rng)
            assert all(((word >> u) ^ (word >> v)) & 1 == b for u, v, b in cmp.job.checks)

def test_graphs():
    checked = 0
    cross = list(product(range(2), (2, 3)))
    for mask in range(16):
        g = nx.empty_graph(4)
        g.add_edges_from(row for i, row in enumerate(cross) if mask >> i & 1)
        for copies in (1, 2):
            for power in range(1, copies*len(g)+1):
                census(g, copies, power, True, check_oracle=(power == 1))
                checked += 1
    for g in [nx.cycle_graph(6), nx.star_graph(4), nx.complete_bipartite_graph(4, 4)]:
        for bounded in (False, True):
            for power in (1, len(g)):
                census(g, 1, power, bounded, check_oracle=True)
                checked += 1
    print("bipartite switch comparisons", checked, flush=True)


def compare_unit():
    # Direct grouped inputs. OpposedShore already works in the uniqueness and exception budgets.
    for left, right, budget in [(2, 6, 1), (5, 5, 0), (6, 6, 2)]:
        g = nx.complete_bipartite_graph(left, right)
        Z = 2**left+2**right-1
        for power in (1, len(g)):
            cmp = comparison(g, 1, power, bounded=False)
            law, old, rows = arguments(cmp.job)
            a = OpposedShore(law, old, rows)
            b = OpposedShore(law, old ^ ((1 << law.n)-1), rows)
            assert a.activity == (1,)*len(g) and nx.is_isomorphic(a.graph, g)
            assert len(a.sectors.exceptions) == budget and a.constant == cmp.base
            assert b.activity == (1,) and b.constant == cmp.base*2**(power-1)
            assert a.constant*independent(g) == cmp.base*Z
            print("opposed unit graph, exceptions, reversed scalar, odds", left, right, budget,
                  b.constant//cmp.base, Z, 2**power, flush=True)
    cmp = comparison(nx.complete_bipartite_graph(6, 6), 3, 1, bounded=False)
    args = arguments(cmp.job)
    reject("no deletion set", OpposedShore, *args)
    sh = BipartiteCountShore(*args)
    assert len(sh.poset) == 36 and set(sh.weights.values()) == {1}
    assert nx.dag_longest_path_length(sh.poset) == 1
    assert all(len(s["members"]) == 1 for _, s in sh.poset.nodes(data=True))
    assert set(dict(sh.poset.degree).values()) == {6}


def exact_weighted():
    rng = Random(6212)
    # Both signs of the exponents, true two-shore calibration and a vanishing denominator test.
    totals = []
    for job in [small(k, h)[0] for k in ("diamond", "chain") for h in (0, 1)]+[both()]:
        law, old, rows = arguments(job)
        choices = [old] if len(job.checks) > 14 else [old, old ^ ((1 << law.n)-1)]
        for a in choices:
            s = BipartiteCountShore(law, a, rows)
            truth = ThreeFillShore(law, a, rows).count
            assert s.mass(count_order) == truth
            for operation in (oracle, lambda *args: 0):
                estimate = EstimateIdeals(len(s.expanded), F(1, 10), operation, rng)
                if operation == oracle:
                    assert abs(s.mass(estimate)/truth - 1) < estimate.eta
                sample = s.draw(estimate, rng)
                assert all(((sample >> u) ^ (sample >> v)) & 1 == d for u, v, d in job.checks)
            totals.append(truth)
    print("oracle draw controls, true counts", totals, flush=True)
    checked = 0
    for n in range(1, 5):
        pairs = list(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            dag = nx.empty_graph(n, create_using=nx.DiGraph)
            dag.add_edges_from(row for j, row in enumerate(pairs) if mask >> j & 1)
            dag = nx.transitive_closure_dag(dag)
            w = {i: F(2)**rng.randint(-1, 1) for i in dag}
            expanded, scale = satellites(dag, w)
            y = sum(prod(w[i] for i in dag if take[i])
                    for take in product((0, 1), repeat=n)
                    if all(take[i] >= take[j] for i, j in dag.edges))
            assert scale*count_order(expanded) == y
            for k in (1, 2, 6):
                g = clone_graph(expanded, k)
                B = 2**k-1
                assert 0 <= F(bis_exact(g), B**len(expanded))-y/scale <= F(3**len(expanded), B)
                checked += 1
    print("weighted expansions and finite clone bounds", checked, flush=True)


def thresholds():
    checked = 0
    for n in range(1, 7):
        for delta in (F(1, 2), F(1, 9)):
            b, copies, trials = schedule(n, delta, F(1, 8), F(1, 4))
            assert trials % 2
            for z in range(1, 2**n+1):
                # Worst extremal answers, even when the middle band is ambiguous.
                power = z**copies
                for edge in (-b, b):
                    value = recover(n, copies, lambda j: power > F(2)**(j+edge))
                    assert abs(value/z-1) < delta
                    checked += 1
    print("two-sided hostile threshold decisions", checked, flush=True)

def physical(decorated):
    # Identical numbered clauses, pins and hidden addresses in all four experiments.
    sources = [nx.cycle_graph(6), nx.star_graph(4)]
    base = comparison(sources[0], 1, 3, side=6)
    rich, _ = triangle_rich_cubic(base.job.prism)
    case = independent_set_print(rich, decorated, repeats=1, seed=28130+decorated)
    reader = NumberedCyclicSAT(case.native.printed)
    pins = physical_pins(case, case.frame(0, Random(8770)))
    R = 2*len(rich)+31
    q = grid_weight(COLD_CELL)**R
    assert q < F(1, 2**(7*R))
    scores = ObservedFramePrices.received(reader)
    _, target = base.job.physical(case)
    for g in sources:
        words, expected = [], []
        for power in (3, 5):
            cmp = comparison(g, 1, power, side=6)
            obs, pair = cmp.job.physical(case)
            assert pair == target and len(obs) == 30*len(cmp.job.checks)+14
            assert len({i for s, _ in obs for i in s}) == 2*len(obs)
            assert set(pair).isdisjoint(pins) and all(set(pair).isdisjoint(s) for s, _ in obs)
            model = ReceivedBipartiteCountReference(reader, pins, obs, weight=q)
            assert model.law.q == q and len(model.shores) == 2
            assert model.fiber.logical_count == 1 << (228-len(cmp.job.checks))
            assert model.fiber.lift_count == 1 << (29*(228-len(cmp.job.checks))-14)
            direct = ComparedPrismReference(reader, pins, obs, weight=q)
            masses = [s.mass(count_order) for s in model.shores]
            Z = independent(g)
            assert masses == direct.minima.weights
            assert sorted(masses) == sorted([cmp.base*Z, cmp.base*2**power])
            active, = [s for s in model.shores if s.mass(count_order) == cmp.base*Z]
            assert len(active.poset) == len(g) and nx.dag_longest_path_length(active.poset) == 1
            assert all(all(w == 1 for w in sh.weights.values()) for sh in model.shores)
            degrees = Counter(i for table in active.tables if len(table.roots) == 2 for i in table.roots)
            assert max(degrees.values()) <= 3
            args = model.law, active.old, model.fiber.logical
            if Z == 18:
                reject("transitive orientation", IdealShore, *args)
                GeneralShore(*args)
            else:
                assert IdealShore(*args).count == cmp.base*Z
                reject("more than two nonunary", GeneralShore, *args)
            joint = []
            for x, y in product((0, 1), repeat=2):
                extra = obs+(((pair[0],), x), ((pair[1],), y))
                fiber = NamedParityFiber(reader.native, model.ref, extra)
                assert 2*fiber.lift_count == model.fiber.lift_count
                joint.append(F(sector_count(direct, fiber), 2*sum(masses)))
            p = F(Z, Z+2**power)
            assert joint == [(1-p)/2, p/2, p/2, (1-p)/2]
            named = model.draw(Random(23+power), oracle=oracle)
            logical = spins(model, named)
            assert model.law.energy(logical) == model.law.floor
            cost, word = reader.native.complete(named)
            assert all(word[u] == d for u, d in pins.items())
            assert all(word[u]^word[v] == d for (u, v), d in obs)
            assert literal_loss(case.native.printed, word, set(word)) == cost
            branch = word[pair[0]] ^ word[pair[1]]
            assert branch == int(logical & ((1 << model.law.n)-1) == active.old)
            a, b, c = scores.prices(named).actual
            assert cost == a+b+c
            expected.append(R*(a+b)+c)
            words.append(word)
            print("layout, Z, power, observations, probe, masses, joint, branch, cost",
                  decorated, Z, power, len(obs), pair, masses, joint, branch, cost, flush=True)
        P, sites, rows, losses = checked_repeated_words(reader.native, reader.fibers.pinned, R, words)
        assert R == 487 and P == 389310 and tuple(expected) == losses
        print("repeated", P, sites, rows, losses, [16*x < 45*P for x in losses], flush=True)

if __name__ == "__main__":
    test_graphs()
    compare_unit()
    exact_weighted()
    thresholds()
    for layout in (False, True):
        physical(layout)
