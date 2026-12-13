"""Check compressed mass ratios, the reference event and the two original layouts."""

from fractions import Fraction as F
from itertools import product
from math import prod
from random import Random

import networkx as nx

from absorbing_incidence_weights_on_measured_prism_pairs import OpposedShore
from cancelling_large_exponents_in_measured_prism_orders import (
    BothOrders, OrderShore, ReceivedResidualReference, ResidualCuts, enumerate_masks,
)
from check_amplified_named_sat_words_from_reversible_preparations import literal_loss
from check_few_field_draws_from_original_numbered_sat_stars import physical_pins
from check_registered_cyclic_planar_sat_words import checked_repeated_words
from check_shared_matching_ports_on_the_numbered_sat_prism import arguments, reject
from check_two_unmeasured_names_in_a_guarded_sat_prism import spins, sector_count
from check_weighted_order_ideals_on_measured_prism_implications import prior_miss, small, both
from hot_rows_and_cold_hard_equations_on_the_genuine_sat_restriction import COLD_CELL
from included_rows_at_one_common_sat_temperature import grid_weight
from joining_cyclic_planar_sat_piece_interfaces import NumberedCyclicSAT
from named_parities_on_observed_planar_sat_fibers import NamedParityFiber
from planar_independent_sets_in_named_buffered_sat_reference_words import independent_set_print, triangle_rich_cubic
from pricing_observed_planar_sat_frames_at_the_native_verifier import ObservedFramePrices
from printing_opposing_prices_in_both_measured_sat_shores import opposing, split_order
from two_unmeasured_sat_names_in_a_parsimonious_prism import ComparedPrismReference, ThreeFillShore
from weighted_order_ideals_on_measured_prism_implications import IdealShore


def compare(merged):
    cut = merged.cut
    costs = [F(0)]*len(merged.shores)
    total = 0
    seen = set()
    for x in range(1 << cut.n):
        w = cut.evaluate(x)
        total += w
        assert 0 < w <= 1 and w.denominator.bit_length() <= cut.bits
        p = merged.acceptance(x)
        assert 0 <= p <= 1
        if not p:
            continue
        b, sites = merged.unfold(x)
        sh = merged.shores[b]
        assert all(u in sites or v not in sites for u, v in sh.poset.edges)
        expected = sh.constant*prod(sh.weights[u] for u in sites)
        assert 2*w*p*merged.normalizer == expected
        key = b, frozenset(sites)
        assert key not in seen
        seen.add(key)
        costs[b] += expected
    assert sum(costs)/(2*merged.normalizer*total) >= F(4, 9)
    return costs


def physical(decorated):
    jobs = [opposing([-10, 8], [(0, 1)], j) for j in (7, 9)]
    rich, _ = triangle_rich_cubic(jobs[0].prism)
    case = independent_set_print(rich, decorated, repeats=1, seed=782312+decorated)
    reader = NumberedCyclicSAT(case.native.printed)
    pins = physical_pins(case, case.frame(0, Random(24327)))
    prices = ObservedFramePrices.received(reader)
    R = 2*len(rich)+31
    q = grid_weight(COLD_CELL)**R
    target = jobs[0].physical(case)[1]
    words, expected = [], []
    for j, job in zip((7, 9), jobs, strict=True):
        assert not job.spare
        obs, pair = job.physical(case)
        assert target == pair and len(obs) == 30*len(job.checks)+14
        assert len({v for row, _ in obs for v in row}) == 2*len(obs)
        assert set(pair).isdisjoint(pins) and all(set(pair).isdisjoint(s) for s, _ in obs)
        model = ReceivedResidualReference(reader, pins, obs, weight=q)
        assert model.law.q == q < F(1, 2**(7*R)) and len(model.shores) == 2
        assert model.fiber.logical_count == 1 << (380-len(job.checks))
        assert model.fiber.lift_count == 1 << (29*(380-len(job.checks))-14)
        direct = ComparedPrismReference(reader, pins, obs, weight=q)
        costs = direct.minima.weights
        merged = BothOrders(model.shores)
        assert compare(merged) == costs
        assert compare(BothOrders(model.shores[::-1])) == costs[::-1]
        g, c = 1281, 3*(1 << j)
        assert sorted(costs) == sorted([g, c])
        for s, cost in zip(model.shores, costs, strict=True):
            assert IdealShore(model.law, s.old, model.fiber.logical).count == cost
        joint = []
        for x, y in product((0, 1), repeat=2):
            extra = obs+(((pair[0],), x), ((pair[1],), y))
            fiber = NamedParityFiber(reader.native, model.ref, extra)
            assert 2*fiber.lift_count == model.fiber.lift_count
            joint.append(F(sector_count(direct, fiber), 2*(g+c)))
        p = F(g, g+c)
        assert joint == [(1-p)/2, p/2, p/2, (1-p)/2]
        named = model.draw(Random(4596+j), sampler=enumerate_masks)
        logical = spins(model, named)
        assert model.law.energy(logical) == model.law.floor
        cost, word = reader.native.complete(named)
        assert all(word[u] == d for u, d in pins.items())
        assert all(word[u]^word[v] == d for (u, v), d in obs)
        assert literal_loss(case.native.printed, word, set(word)) == cost
        branch = word[pair[0]] ^ word[pair[1]]
        a, b, k = prices.prices(named).actual
        assert cost == a+b+k
        expected.append(R*(a+b)+k)
        words.append(word)
        print("layout, j, measured pairs, pair, costs, law, adjustment, bits, XOR, cost",
              decorated, j, len(obs), pair, costs, joint, merged.adjustment, merged.cut.bits, branch, cost,
              flush=True)
    P, sites, rows, losses = checked_repeated_words(reader.native, reader.fibers.pinned, R, words)
    assert R == 791 and P == (7*R+6)*190 and tuple(expected) == losses
    print("repeated", P, sites, rows, losses, [16*x < 45*P for x in losses], flush=True)


def all_cuts():
    """Compare every feasible and infeasible mask, and each Boolean square."""
    masks = squares = 0
    for n in range(5):
        rng = Random(408+n)
        for _ in range(80):
            prices = [rng.randint(-27, 27) for _ in range(n)]
            rules = [(i, j) for i in range(n) for j in range(i) if rng.randrange(2)]
            cut = ResidualCuts(prices, rules)
            score = {x: sum(p for i, p in enumerate(prices) if x >> i & 1)
                     for x in range(1 << n) if all(x >> u & 1 <= x >> v & 1 for u, v in rules)}
            assert max(score.values()) == cut.optimum
            excess = F(0)
            for x in range(1 << n):
                w = cut.evaluate(x)
                assert 1 >= w > 0 and w.denominator.bit_length() <= cut.bits
                exact = F(2)**(score[x]-cut.optimum) if x in score else F(0)
                assert w*cut.correction(x) == exact
                if w != exact:
                    assert w <= F(1, 2**cut.cap)
                excess += w-exact
                masks += 1
                for i in range(n):
                    if x >> i & 1:
                        continue
                    a = 1 << i
                    for j in range(i):
                        b = 1 << j
                        if not (x & b):
                            assert w*cut.evaluate(x | a | b) >= cut.evaluate(x | a)*cut.evaluate(x | b)
                            squares += 1
            assert 0 <= excess <= F(1, 8)
    for H in (8, 10**6):
        cut = ResidualCuts([-H, H+2], [(1, 0)])
        assert cut.bits == 23 and cut.optimum == 2
        assert [cut.penalty(x) for x in range(4)] == [2, 7, 5, 0]
        assert cut.correction(1) == F(1, 1 << (H-5))
        # Capping the original prices gives equal weight at both extremes.
        assert min(H+2, 5)-min(H, 5) == 0
        assert cut.evaluate(3) == 4*cut.evaluate(0)
    print("cut masks, positive squares, million-exponent bits", masks, squares, cut.bits, flush=True)


def small_controls():
    cases = [small(k, h)[0] for k in ("diamond", "chain") for h in (0, 1)]
    cases.append(both())
    checked = []
    for case in cases:
        law, old, rows = arguments(case)
        choices = [old] if len(case.checks) > 14 else [old, old ^ ((1 << law.n)-1)]
        shores = [OrderShore(law, a, rows) for a in choices]
        expected = [ThreeFillShore(law, a, rows).count for a in choices]
        assert compare(BothOrders(shores)) == expected
        assert compare(BothOrders(shores[::-1])) == expected[::-1]
        checked.extend(expected)
    print("previous measured orders, exact sector counts", checked, flush=True)


def thermal():
    # One accepted proposal for each ground word, uniform proposal over all words in the tail.
    # Count the full outcome law after the marker test, without taking a thermal limit.
    cases = 0
    for n in range(1, 7):
        D = 1 << n
        for G in range(1, D+1):
            gaps = [0]*G+[1+i % 5 for i in range(D-G)]
            q = F(1, D)
            # The anchor is exactly one of the G grounds. There is no factor G in this sum.
            W = [F(1, G)/(1+D*q) if not h else F(1, G)*(D*q)/(1+D*q)/D*q**(h-1)
                 for h in gaps]
            assert all(w == W[0]*q**h for w, h in zip(W, gaps, strict=True))
            assert sum(W) >= F(1, 2)
            if 1 < G < D:
                assert W[G]*G != W[0]*q
            cases += D
    print("unnormalized positive-temperature coordinates", cases, flush=True)


def inserted_graph(r, original):
    # The old balanced bipartite graph gains three universal vertices on each side.
    assert r >= 4
    g = [(i, j) for i, j in product(range(r), repeat=2)
         if (i, j) in original or max(i, j) >= r-3]
    arcs = [(i, j+r) for i, j in product(range(r), repeat=2) if i != j]
    arcs.extend((i+r, j+2*r) for i, j in g)
    return arcs, g


def middle_sum(r, g, H):
    """Each pair is empty, split, or full. Sum both outside layers given the middle."""
    both = 1 << H
    any_state = 2*both+1
    total = 0
    for row in product(range(3), repeat=r):
        forced = {i for j, b in enumerate(row) if b for i in range(r) if i != j}
        shut = {j for i, j in g if row[i] != 2}
        k = len(forced)+len(shut)
        total += both**(k+r-row.count(1))*any_state**(2*r-k)
    return total


def planted():
    # Independent count from each inserted graph and exact price with and without splits.
    cases = 0
    for r in (4, 5, 6):
        k = r-3
        for mask in range(1 << (k*k)):
            graph = {(i, j) for i, j in product(range(k), repeat=2) if mask >> (i*k+j) & 1}
            arcs, g = inserted_graph(r, graph)
            Z = sum(2**(k-len({j for i, j in graph if x >> i & 1})) for x in range(1 << k))
            subsets = sum(2**(r-len({j for i, j in g if not (x >> i & 1)}))
                          for x in range(1 << r))
            assert subsets == Z+14*2**k
            ideals = Z+14*2**k+(1 << r)+r-1
            if mask < 8 or mask == (1 << (k*k))-1:
                H = 6*r+11
                scaled = F(middle_sum(r, g, H), 1 << (3*r*H))
                assert 0 < scaled-ideals < F(1, 2**10)
            cases += 1
    print("balanced bipartite insertion controls", cases, flush=True)


def check_ideal_mass(shore):
    # Exhaustive for the small recovered orders only.
    order = list(nx.topological_sort(shore.poset))
    chosen = set()

    def visit(k, w):
        if k == len(order):
            return w
        v = order[k]
        total = visit(k+1, w)
        if all(i in chosen for i in shore.poset.pred[v]):
            chosen.add(v)
            total += visit(k+1, w*shore.weights[v])
            chosen.remove(v)
        return total

    return visit(0, shore.constant)


def growing():
    from check_required_triangles_in_recovered_prism_line_graphs import widths

    for r, H, covers in [(4, 35, False), (4, 35, True), (5, 17, True)]:
        original = {(i, i) for i in range(r-4)}
        arcs, g = inserted_graph(r, original)
        job = split_order(arcs, 3*r, H, r, covers_only=covers)
        law, old, rows = args = arguments(job)
        first, second = [OrderShore(law, a, rows) for a in [old, old ^ ((1 << law.n)-1)]]
        assert len(first.poset) == 6*r and len(second.poset) == 1
        assert set(first.weights.values()) == {F(2)**H, F(2)**(-H)}
        assert set(second.weights.values()) == {1}
        base = 3**job.spare
        assert first.constant == base*2**(3*r*H)
        assert second.constant*2 == 3*base*2**(3*r*H+r)
        # The intermediate weight is reconstructed independently from the complete old poset.
        assert nx.is_directed_acyclic_graph(first.poset)
        assert check_ideal_mass(first) == base*middle_sum(r, g, H)
        assert len(nx.transitive_reduction(first.poset).edges) == 3*r+len(arcs)
        merged = BothOrders([first, second])
        assert merged.cut.n == 6*r+2 and merged.adjustment == F(3, 2)
        assert merged.cut.bits <= 1+(merged.cut.n+2)**2*merged.cut.cap
        assert any(w > merged.cut.cap for _, _, w in merged.cut.arcs)
        assert merged.normalizer == first.constant*2**r
        reject("transitive orientation", IdealShore, *args)
        reject("incompatible forbidden", OpposedShore, *args)
        prior_miss(args)
        order_widths, budget = widths(*args)
        assert min(order_widths) > budget
        print("split order", r, H, covers, "joins", len(rows), "widths", order_widths, budget,
              "order size, bound", merged.cut.n, merged.cut.bits, flush=True)


if __name__ == "__main__":
    all_cuts()
    small_controls()
    thermal()
    planted()
    growing()
    for layout in (False, True):
        physical(layout)
