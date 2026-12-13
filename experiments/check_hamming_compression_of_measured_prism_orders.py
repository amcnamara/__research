"""Finite oracle checks and original repeated SAT words with nonpairwise weights."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb
from random import Random

from cancelling_large_exponents_in_measured_prism_orders import BothOrders, OrderShore, enumerate_masks
from check_amplified_named_sat_words_from_reversible_preparations import literal_loss
from check_few_field_draws_from_original_numbered_sat_stars import physical_pins
from check_registered_cyclic_planar_sat_words import checked_repeated_words
from check_shared_matching_ports_on_the_numbered_sat_prism import arguments, reject
from check_two_unmeasured_names_in_a_guarded_sat_prism import spins, sector_count
from check_weighted_order_ideals_on_measured_prism_implications import both, small
from compressing_log_supermodular_weights_with_hamming_distance import (
    HammingProposal, Support, finite_minimum, rounded_log,
)
from hot_rows_and_cold_hard_equations_on_the_genuine_sat_restriction import COLD_CELL
from included_rows_at_one_common_sat_temperature import grid_weight
from joining_cyclic_planar_sat_piece_interfaces import NumberedCyclicSAT
from named_parities_on_observed_planar_sat_fibers import NamedParityFiber
from planar_independent_sets_in_named_buffered_sat_reference_words import independent_set_print, triangle_rich_cubic
from pricing_observed_planar_sat_frames_at_the_native_verifier import ObservedFramePrices
from printing_opposing_prices_in_both_measured_sat_shores import opposing
from sampling_the_measured_prism_after_summing_independent_sites import (
    JoinedMarginals, ReceivedHammingReference, Retained,
)
from two_unmeasured_sat_names_in_a_parsimonious_prism import ComparedPrismReference, ThreeFillShore
from weighted_order_ideals_on_measured_prism_implications import IdealShore


def third_ratio(values):
    """For every log-quadratic table on three bits the ratio is one."""
    return F(values[7]*values[1]*values[2]*values[4], values[0]*values[3]*values[5]*values[6])


def probe(j):
    arcs = [(i, v) for v, row in enumerate([(0, 1, 2), (0, 1), (0, 2), (1, 2)], 3) for i in row]
    return opposing([0, 0, 0, 0, -1, 0, 0], arcs, j)


def prices(merged):
    proxy = merged.proxy
    sums = [F(0) for _ in merged.parts]
    V = 0
    for x in range(1 << proxy.d):
        w = merged.weight(x)
        v = proxy.evaluate(x)
        V += v
        assert v*proxy.acceptance(x)*2 == proxy.factor*w
        sums[x >> merged.marker] += w
    assert sum(sums)*proxy.factor*16 >= 15*V
    return sums


def physical(decorated):
    rich, _ = triangle_rich_cubic(probe(3).prism)
    case = independent_set_print(rich, decorated, repeats=1, seed=271993+decorated)
    reader = NumberedCyclicSAT(case.native.printed)
    pins = physical_pins(case, case.frame(0, Random(197)))
    scores = ObservedFramePrices.received(reader)
    R = 2*len(rich)+31
    q = grid_weight(COLD_CELL)**R
    target = probe(3).physical(case)[1]
    words, expected = [], []
    for j in (3, 5):
        job = probe(j)
        obs, pair = job.physical(case)
        assert target == pair and len(obs) == 30*len(job.checks)+14
        assert len({v for row, _ in obs for v in row}) == 2*len(obs)
        assert set(pair).isdisjoint(pins) and all(set(pair).isdisjoint(s) for s, _ in obs)
        model = ReceivedHammingReference(reader, pins, obs, weight=q, minimum=finite_minimum)
        assert model.law.q == q < F(1, 2**(7*R)) and len(model.shores) == 2
        assert model.fiber.logical_count == 1 << (228-len(job.checks))
        assert model.fiber.lift_count == 1 << (29*(228-len(job.checks))-14)
        direct = ComparedPrismReference(reader, pins, obs, weight=q)
        costs = direct.minima.weights
        merged = model.ground_proposal()
        assert prices(merged) == costs
        assert prices(JoinedMarginals(model.shores[::-1], finite_minimum)) == costs[::-1]
        assert sorted(costs) == sorted([43, 3 << j])
        assert merged.proxy.d == 4 and BothOrders(model.shores).cut.n == 9
        part, = [p for p in merged.parts if len(p.index) == 3]
        values = [part.calculate(x)[0] for x in range(8)]
        assert sorted(values) == [2, 2, 2, 2, 3, 4, 4, 24]
        ratio = third_ratio(values)
        assert ratio in (F(1, 2), 2)
        for s, cost in zip(model.shores, costs, strict=True):
            if cost == 43:
                reject("transitive orientation", IdealShore, model.law, s.old, model.fiber.logical)
            else:
                assert IdealShore(model.law, s.old, model.fiber.logical).count == cost
        joint = []
        for x, y in product((0, 1), repeat=2):
            extra = obs+(((pair[0],), x), ((pair[1],), y))
            fiber = NamedParityFiber(reader.native, model.ref, extra)
            assert 2*fiber.lift_count == model.fiber.lift_count
            joint.append(F(sector_count(direct, fiber), 2*sum(costs)))
        p = F(43, 43+(3 << j))
        assert joint == [(1-p)/2, p/2, p/2, (1-p)/2]
        named = model.draw(Random(840+j), sampler=enumerate_masks, epsilon=F(1, 1 << 80))
        logical = spins(model, named)
        assert model.law.energy(logical) == model.law.floor
        cost, word = reader.native.complete(named)
        assert all(word[u] == d for u, d in pins.items())
        assert all(word[u]^word[v] == d for (u, v), d in obs)
        assert literal_loss(case.native.printed, word, set(word)) == cost
        branch = word[pair[0]] ^ word[pair[1]]
        a, b, k = scores.prices(named).actual
        assert cost == a+b+k
        expected.append(R*(a+b)+k)
        words.append(word)
        print("layout, j, observations, probe, costs, joint, third ratio, bits, XOR, cost",
              decorated, j, len(obs), pair, costs, joint, ratio, merged.proxy.bits, branch, cost,
              flush=True)
    P, sites, rows, losses = checked_repeated_words(reader.native, reader.fibers.pinned, R, words)
    assert R == 487 and P == 389310 and tuple(expected) == losses
    print("repeated", P, sites, rows, losses, [16*x < 45*P for x in losses], flush=True)


def check_proxy(proposal):
    d = proposal.d
    values = list(range(1 << d))
    costs = [proposal.cost(x) for x in values]
    smoothed = [proposal.smoothed(x) for x in values]
    raw = [proposal.weight(x) if proposal.close(x) == x else F(0) for x in values]
    proxy = [proposal.evaluate(x) for x in values]
    assert min(smoothed) == 0
    for x in values:
        assert 0 < proxy[x] <= 1
        assert max(proxy[x].numerator.bit_length(), proxy[x].denominator.bit_length()) <= proposal.bits
        assert raw[x]*proposal.factor == 2*proxy[x]*proposal.acceptance(x)
        assert smoothed[x] == min(costs[y]+proposal.distance*(x ^ y).bit_count()
                                  for y in values if raw[y]) - proposal.low
        for y in values:
            assert raw[x]*raw[y] <= raw[x & y]*raw[x | y]
            for table in (costs, smoothed):
                assert table[x]+table[y] >= table[x & y]+table[x | y]
    assert 15*sum(proxy) <= 16*sum(raw)*proposal.factor
    return len(values)**2


def generic():
    q = F(5, 4)
    for j in range(-20, 21):
        assert rounded_log(q, q**j) == -j
        assert rounded_log(q, q**j*F(100, 101)) == 1-j
    weights = [2*3**x.bit_count() for x in range(4)]
    raw = [rounded_log(q, w) for w in weights]
    assert raw == [-3, -8, -8, -12] and raw[1]+raw[2] < raw[0]+raw[3]
    test = HammingProposal(2, 5, weights.__getitem__, finite_minimum)
    assert [test.cost(i) for i in range(4)] == [-3, -7, -7, -12]
    check_proxy(test)
    for sign in (-1, 1):
        def counter(d, bits, value, eps, delta, rng):
            return (1+eps*sign)*sum(map(value, range(1 << d)))
        got = test.estimate(enumerate_masks, counter, Random(111+sign), F(1, 3), F(1, 8))
        assert abs(got/sum(weights)-1) < F(1, 3)
    cases = pairs = 0
    rng = Random(1963)
    for d in range(6):
        for sample in range(24):
            factors = [(rng.randrange(1 << d), F(rng.randint(2, 9), 2)) for _ in range(4)]
            unary = [F(rng.randint(1, 9), rng.randint(1, 9)) for _ in range(d)]
            def weight(x):
                out = F(1)
                for i, w in enumerate(unary):
                    if x >> i & 1:
                        out *= w
                for a, w in factors:
                    if x & a == a:
                        out *= w
                return out
            arcs = [(i, j) for i in range(d) for j in range(d)
                    if i != j and sample % 3 and rng.randrange(5) == 0]
            pins = rng.randrange(1 << d) if sample % 2 else 0
            ban = rng.randrange(1 << d) if sample % 5 == 0 else 0
            legal = [x for x in range(1 << d) if x & pins == pins and not x & ban
                     and all((x >> u & 1) <= (x >> v & 1) for u, v in arcs)]
            if not legal:
                reject("empty support", Support, d, arcs, pins, ban)
                continue
            support = Support(d, arcs, pins, ban)
            assert [x for x in range(1 << d) if support.close(x) == x] == legal
            p = HammingProposal(d, 64, weight, finite_minimum, support=support)
            pairs += check_proxy(p)
            cases += 1
    w = HammingProposal(4, 10001, lambda x: F(2)**(10000 if x == 15 else -700),
                       finite_minimum, support=Support(4, [(3, 1), (1, 2)], required=1))
    pairs += check_proxy(w)
    print("submodular tables, pairs and proxy bits at 10001", cases+1, pairs, w.bits, flush=True)


def prior():
    for job in (small("chain", 0)[0], small("diamond", 1)[0], both()):
        law, a, rows = arguments(job)
        choices = [a] if len(job.checks) > 14 else [a, a ^ ((1 << law.n)-1)]
        orders = [OrderShore(law, j, rows) for j in choices]
        merged = JoinedMarginals(orders, finite_minimum)
        p = prices(merged)
        assert p == [ThreeFillShore(law, old, rows).count for old in choices]
        assert check_proxy(merged.proxy) > 0
        print("prior order, full, retained, masses", BothOrders(orders).cut.n, merged.proxy.d, p, flush=True)


def many(k, h):
    """Group each three lower sites into the standard order and add all h-sets."""
    assert k % 3 == 0 and 3 <= h < k
    family = list(combinations(range(k), h))
    m = len(family)
    H = max(0, (m//(8*k)).bit_length()-1)
    prices = [H+(i*i+i//7+1) % 2 for i in range(m)]
    arcs = [(i, k+j) for i, j in product(range(k), repeat=2) if i//3 == j//3 and i != j]
    arcs.extend((v, 2*k+i) for i, row in enumerate(family) for v in row)
    scale = 1 << sum(prices)
    W = 1
    for a in prices:
        W *= (1 << a)+1
    exponent = k+W.bit_length()-1
    job = opposing([0]*(2*k)+[-a for a in prices], arcs, exponent)
    law, old, rows = args = arguments(job)
    first, second = [OrderShore(law, i, rows) for i in [old, old ^ ((1 << law.n)-1)]]
    direct = BothOrders([first, second])
    assert direct.cut.n in (2*k+m+1, 2*k+m+2)
    kept = Retained(first, 0)
    assert len(kept.index) == k
    assert len(kept.missing) == k+m
    assert not Retained(second, k).index
    reject("transitive orientation", IdealShore, *args)
    base = 3**job.spare
    assert Retained(second, k).calculate(0)[0] == base*3*(1 << exponent)
    locations = [sum(1 << v for v in row) for row in family]
    table = []
    for x in range(1 << k):
        c = sum(1 for i in range(k) if all(x >> j & 1 for j in range(k) if j != i and j//3 == i//3))
        value = 1 << c
        for mask, e in zip(locations, prices, strict=True):
            value *= (1 << e)+int(mask & x == mask)
        table.append(value)
    assert Counter(table) == Counter(kept.calculate(x)[0]/base for x in range(1 << k))
    assert table[-1] == W*(1 << k) and table[0] == scale
    total = sum(table) + 3*(1 << exponent)
    assert F(sum(table), total) >= F(1, 4)
    for mask, e in zip(locations, prices, strict=True):
        c = sum(1 for i in range(k) if all(mask >> j & 1 for j in range(k) if j != i and j//3 == i//3))
        threshold = (1 << c)*(1+F(3, 4 << H))
        price = F(table[mask], total)
        empty = F(table[0], total)
        margin = price-threshold*empty
        assert abs(margin) > (1+threshold)*F(1, 1 << (40*k))
        assert (margin > 0) == (e == H)
    print("lift k, h, contacts, former, retained, contrasts, XOR", k, h, len(rows),
          direct.cut.n, k+1, m, float(F(sum(table), total)), flush=True)


def sign_controls():
    # The 2^10 patterns can all be read by the same ten comparisons.
    k, h = 5, 3
    sites = tuple(combinations(range(k), h))
    m = len(sites)
    patterns = set()
    for mask in range(1 << m):
        exponents = [2+(mask >> j & 1) for j in range(m)]
        table = []
        for x in range(1 << k):
            w = 1
            for e, group in zip(exponents, sites, strict=True):
                w *= (1 << e)+int(all(x >> i & 1 for i in group))
            table.append(w)
        comparisons = [F(table[sum(1 << i for i in s)], table[0]) for s in sites]
        patterns.add(tuple(w > F(19, 16) for w in comparisons))
    assert len(patterns) == 1 << m
    for k in [64, 256, 1024, 4096, 16384]:
        h = 3
        while h**3 < k*k.bit_length():
            h += 1
        m = comb(k, h)
        H = (m//(8*k)).bit_length()-1
        assert H > 0 and (8*k << H) <= m < (16*k << H)
        # With t total binary sites, 2t² entries give at most (6m)^(2t²) patterns.
        assert 2*k*k*(6*m).bit_length() < m
    print("strict comparison patterns and numerical Warren bounds", len(patterns), 5, flush=True)


if __name__ == "__main__":
    generic()
    prior()
    many(6, 3)
    many(9, 4)
    sign_controls()
    for layout in (False, True):
        physical(layout)
