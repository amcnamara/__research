"""Compare the cap optimizer with every priority rule and literal matching words."""

from fractions import Fraction as F
from itertools import permutations
from random import Random

from alternating_cycles_on_diamond_matching_guides import MatchingSource, alternating_components, recombinant
from check_alternating_cycles_on_diamond_matching_guides import enumerate_covers
from hard_caps_on_observed_matching_types import capacity, optimal_report
from passive_packet_perfect_sample import weighted_index
from perfect_fano_winding import integer_weights
from selecting_observed_matching_types import ObservationSelector


def cost(target, report):
    return sum(u*u/q for u, q in zip(target, report))


def priority_law(guide, order, cap):
    remaining = F(1)
    result = [F(0)] * len(guide)
    for i in order:
        if i == len(guide)-1:
            result[i] = remaining**cap
            break
        result[i] = remaining**cap - (remaining-guide[i])**cap
        remaining -= guide[i]
    return result


def asymmetric_controls():
    rng = Random(819)
    vertices = policies = 0
    for types in range(2, 7):
        for trial in range(5):
            g = [rng.randrange(1, 12) for _ in range(types)]
            u = [rng.randrange(1, 12) for _ in range(types)]
            guide = tuple(F(x, sum(g)) for x in g)
            target = tuple(F(x, sum(u)) for x in u)
            cap = 1 + trial
            report = optimal_report(guide, target, cap)
            selector = ObservationSelector(guide, report, cap)
            assert selector.law() == report
            assert 0 <= selector.draw(rng) < types
            # Exact supporting hyperplane at the candidate against all extreme orders.
            for order in permutations(range(types)):
                vertex = priority_law(guide, order, cap)
                assert sum((u/q)**2*(v-q) for u,q,v in zip(target,report,vertex)) <= 0
                vertices += 1
            policies += 1
    return policies, vertices


def decorated_graph():
    arcs = {(i,j) for i in range(3) for j in range(3)}
    for i in range(3):
        entry, a, b, end = range(3+4*i, 7+4*i)
        arcs.update((v,v) for v in (entry,a,b,end))
        arcs.update(((i,entry),(entry,a),(entry,b),(a,end),(b,end),(end,i)))
    return MatchingSource(15, sorted(arcs))


def diamond_controls():
    graph = decorated_graph()
    coarse = list(permutations(range(3)))
    by_type = {p: [] for p in coarse}
    for cover in enumerate_covers(graph):
        word = graph.word(cover)
        assert graph.is_witness(word)
        by_type[tuple(cover[i] if cover[i] < 3 else i for i in range(3))].append(word)
    odd = [p for p in coarse if sum(i == j for i,j in enumerate(p)) == 1]
    assert sorted(map(len, by_type.values())) == [1,1,3,3,3,27]
    groups = [by_type[p] for p in odd] + [[x for p in coarse if p not in odd for x in by_type[p]]]
    # Close the five actually supplied even parents under physical cycle exchange.
    raw = tuple(range(graph.size))
    parents = {raw}
    for branch in (1, 2):
        routed = list(raw)
        for i in range(3):
            entry = 3 + 4*i
            routed[i], routed[entry], routed[entry+branch], routed[entry+3] = entry, entry+branch, entry+3, i
        parents.add(tuple(routed))
        parents.add(tuple((i+branch) % 3 for i in range(3)) + raw[3:])
    while True:
        children = set(parents)
        for first in parents:
            for second in parents:
                cycles = alternating_components(first, second)
                for mask in range(1 << len(cycles)):
                    children.add(recombinant(first, second, [cycle for j, cycle in enumerate(cycles) if mask >> j & 1]))
        if children == parents:
            break
        parents = children
    free_words = sorted(graph.word(p) for p in parents)
    assert set(free_words) == set(groups[-1])
    rng = Random(71)
    counts = reports = 0
    for k in range(1, 5):
        b = 1 + 2**k
        total = b**3 + 3*b + 2
        delta = F(3*b, total)
        rare = k*delta**2
        target = (delta/3,)*3+(1-delta,)
        guide = (rare/3,)*3+(1-rare,)
        cap = 1
        while capacity(rare, cap) < delta:
            cap += 1
        for t in sorted({1, max(1, cap-1), cap, cap+1}):
            q = min(delta, capacity(rare, t))
            law = optimal_report(guide, target, t)
            assert law == (q/3,)*3+(1-q,)
            assert cost(target, law) == 1 + (q-delta)**2/(q*(1-q))
            selector = ObservationSelector(guide, law, t)
            assert selector.law() == law
            if k == 1:
                weights = integer_weights(guide)
                for _ in range(16):
                    retained = {}
                    calls = []
                    def parent_type():
                        i = weighted_index(weights, rng)
                        word = rng.choice(groups[i])
                        calls.append(word)
                        retained.setdefault(i, word)
                        return i
                    reported = selector.select(parent_type, rng)
                    word = rng.choice(free_words) if reported == 3 else retained[reported]
                    assert len(calls) <= t and (word in free_words or word in calls)
                    assert graph.is_witness(word)
                    reports += 1
                probabilities = [p/len(group) for p, group in zip(law,groups) for _ in group]
                assert sum(F(1,total**2)/v for v in probabilities) == cost(target,law)
            counts += 1
    return counts, reports, len(graph.clauses)


if __name__ == '__main__':
    print('asymmetric policies and extreme orders:', *asymmetric_controls())
    print('symmetric cap checks, legal word draws and clauses:', *diamond_controls())
