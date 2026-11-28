"""Literal frustration counts, transfer influences, random radii and absolute native enclosures."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from random import Random

import networkx as nx

from budgeted_cuts_on_euler_clause_orders import certified_visits, order_marks, signed_types, triangle_law
from check_affine_xor_path_evidence import direct_loss
from counted_boundaries_on_a_private_clause_cycle import BITS, IDENTITY, matrix_product
from joint_parity_messages_for_clause_windows import BlockWindowLaw
from separated_frustrated_triangle_records import COLD, PATTERNS, TriangleRecordLaw, separated_names
from thermal_triangle_states_on_euler_orders import TriangleStateLaw


def check_literal():
    counted = 0
    order = (0, 1, 2)
    for types in (((0, 0),)*3, ((0, 1), (1, 0), (1, 0))):
        for native in ((), (0,)):
            law = triangle_law(order, types, frustrated=native)
            model = TriangleRecordLaw(law)
            totals = defaultdict(Counter)
            sites = sorted({abs(v) for row in law.clauses for v in row})
            for bits in product(BITS, repeat=len(sites)):
                word = dict(zip(sites, bits))
                record = tuple(word[f.packet.edge[0]] ^ word[f.packet.edge[1]] for f in law.transfers)
                totals[PATTERNS.index(record)][direct_loss(law.clauses, word)] += 1
                counted += 1
            exact = [sum(c*COLD**d for d, c in totals[r].items()) for r in range(4)]
            assert exact == [model.record_mass((r,)) for r in range(4)]
            assert model.partition_interval(F(1, 2**128)) == (sum(exact),)*2
    return counted


def check_histories():
    order = (0, 3, 1, 4, 2, 5)
    mixed_words = increments = pinned = 0
    for negative in BITS:
        for sites in ((), (0,)):
            law = triangle_law(order, signed_types(order, negative), frustrated=sites)
            model = TriangleRecordLaw(law)
            weights = {r: model.record_mass(r) for r in product(range(4), repeat=2)}
            if not negative:
                dual = TriangleStateLaw(law, allow_frustrated=True)
                assert sum(weights.values()) == sum(dual.state_mass(h) for h in product(BITS, repeat=6))
            for i in range(model.size):
                for s in range(4):
                    values = {1-i:s}
                    p = model.conditional(i, values)
                    actual = [weights[(r, s) if i == 0 else (s, r)] for r in range(4)]
                    assert p == tuple(x/sum(actual) for x in actual)
                    q = [F(0)]*4
                    for radius, mass, parents in model.maps[i]:
                        probs = model.update_weights(i, radius, {j: values[j] for j in parents})
                        assert min(probs) >= 0 and sum(probs) == 1
                        for r in range(4):
                            q[r] += mass*probs[r]
                        increments += 1
                    assert tuple(q) == p
                    assert model.partition_interval(F(1, 2**128), values) == (sum(actual),)*2
                    pinned += 1
                target = [sum(w for a, w in weights.items() if a[i] == r)/sum(weights.values()) for r in range(4)]
                old = [F(0)]*4
                for limit in (1, 2, 3, 4, 5):
                    lower = model.marginal_lower(i, {}, limit)
                    assert all(a <= b <= c for a, b, c in zip(old, lower, target))
                    old = lower
            lo, hi = model.partition_interval(F(1, 2**128))
            assert lo <= sum(weights.values()) <= hi <= (1+F(1, 2**128))*lo
            mixed_words += len(weights)
    return mixed_words, increments, pinned


def check_bridges():
    rng = Random(1734)
    length = 0
    for repeat in range(48):
        matrix = IDENTITY
        for d in range(1, 13):
            base = [1+COLD, 2, 2, 2] if rng.randrange(2) else [2, 2, 2, 1+COLD]
            left, right = rng.randrange(2), rng.randrange(2)
            odds = [COLD**(1+rng.randrange(2)) for _ in range(2)]
            transfer = tuple(base[2*h+k]*odds[0]**(h != left)*odds[1]**(k != right) for h, k in product(BITS, repeat=2))
            matrix = matrix_product(matrix, transfer)
            cross = F(matrix[0]*matrix[3], matrix[1]*matrix[2])
            # tau(T) <= 5^-d is equivalent to these two rational inequalities.
            limit = F(5**d+1, 5**d-1)**2
            assert 1/limit <= cross <= limit
            length += 1
    return length


def dense_preference_control():
    order = (0, 3, 1, 4, 2, 5)
    law = triangle_law(order, signed_types(order), frustrated=(0, 1))
    model = TriangleStateLaw(law, allow_frustrated=True)
    partition = sum(model.state_mass(h) for h in product(BITS, repeat=6))
    assert partition == BlockWindowLaw(law).full_mass()
    assert all(sum((b-a)*len(s) for a, b, s in intervals) <= 40*COLD**2 for intervals in model.intervals)
    bad = triangle_law(order, signed_types(order, True), frustrated=(0, 1))
    try:
        TriangleStateLaw(bad, allow_frustrated=True)
    except ValueError as e:
        assert "direct read bound" in str(e)
    else:
        raise AssertionError("a strongly interacting unprotected bit passed the local check")
    n = 12
    order = order_marks(certified_visits(nx.complete_bipartite_graph(6, 6)))
    law = triangle_law(order, signed_types(order), frustrated=range(n))
    model = TriangleStateLaw(law, allow_frustrated=True)
    word = model.draw(Random(1176))
    assert len(law.clauses) == 51*n and direct_loss(law.clauses, word) >= n
    return 64, len(law.clauses), direct_loss(law.clauses, word)


def minimizing_word(law, order, types, selected, records):
    by_mark = [0]*len(order)
    for j, record in zip(selected, records):
        for role, bit in enumerate(PATTERNS[record]):
            by_mark[3*j+role] = bit
    word = dict.fromkeys(law.core.variables, 0)
    for j in range(len(order)//3):
        word[2*j+2] = word[2*j+1] ^ by_mark[3*j]
        word[2*j+3] = word[2*j+2] ^ by_mark[3*j+1]
        assert (word[2*j+3] ^ word[2*j+1]) == by_mark[3*j+2]
    for i, f in enumerate(law.transfers):
        previous, current = order[i-1], order[i]
        cost = [(1+by_mark[previous])*(h != types[previous][1]) +
                (1+by_mark[current])*(h != types[current][0]) for h in BITS]
        word[f.packet.left] = int(cost[1] < cost[0])
        word[f.packet.helpers[0]] = 1
    return word


def growing_controls():
    rng = Random(4923)
    results = []
    intermediate = far_changes = 0
    for n in (12, 28, 44, 64):
        graph = nx.complete_bipartite_graph(6, 6) if n == 12 else nx.random_regular_graph(6, n, seed=n)
        visits = certified_visits(graph)
        selected = separated_names(visits)
        order = order_marks(visits)
        assert 63*len(selected) >= n
        for negative in BITS:
            types = signed_types(order, negative)
            law = triangle_law(order, types, frustrated=selected)
            assert len(law.clauses) == 45*n+6*len(selected)
            model = TriangleRecordLaw(law)
            assert len(model.frustrated) == len(selected)
            costs = [128 if i in model.frustrated else 1 for i in range(n)]
            for i, maps in enumerate(model.maps):
                load = sum(p*sum(costs[j] for j in parents) for _, p, parents in maps)
                assert 2*load < costs[i]
            if n in (28, 44):
                for i in sorted(model.frustrated)[:1]:
                    values = {j: rng.randrange(4) for j in range(n) if j != i}
                    target = model.conditional(i, values)
                    total = [F(0)]*4
                    for chosen, probabilities in zip(model.maps[i], model.radius_weights(i, values), strict=True):
                        radius, mass, parents = chosen
                        r, probs = probabilities
                        assert r == radius
                        assert sum(probs) == 1 and min(probs) >= 0
                        for r in range(4):
                            total[r] += mass*probs[r]
                        intermediate += 0 < len(parents) < n-1
                    assert tuple(total) == target
                    j = max(values, key=lambda k: model.distances[i][k])
                    changed = model.conditional(i, values | {j:(values[j]+1) % 4})
                    tv = sum(abs(a-b) for a, b in zip(target, changed))/2
                    assert tv <= F(8, 5**(model.distances[i][j]-1))
                    far_changes += tv > 0
            least = (3*n-2 if negative else 0)+len(selected)
            assert (16*least >= len(law.clauses)) == bool(negative)
            tested = 0
            for x in product(range(1, 4), repeat=min(4, len(selected))):
                choices = (*x, *((1,)*(len(selected)-len(x))))
                word = minimizing_word(law, order, types, selected, choices)
                assert direct_loss(law.clauses, word) == least
                tested += 1
            sample = model.draw(rng)
            assert len(sample) == 11*n+1 and direct_loss(law.clauses, sample) >= least
            if n <= 28:
                low, high = model.partition_interval(F(1, 100))
                assert 0 < low <= high <= F(101, 100)*low
            results.append((n, len(selected), negative, least, tested))
    assert intermediate and far_changes
    return results, intermediate, far_changes


if __name__ == "__main__":
    print("Literal frustrated and consistent original assignments", check_literal())
    print("Full record words, conditional radius mixtures and pinned exact intervals", check_histories())
    print("Rational bridge contractions at lengths one through twelve", check_bridges())
    print("Dense protected state sums, printed clauses and sampled native loss", dense_preference_control())
    print("Triangle count, separated defects, NO switch, minimum and verified tied records", growing_controls())
