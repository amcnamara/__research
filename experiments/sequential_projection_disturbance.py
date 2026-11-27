"""Exact qubit controls for commutator bounds using orthogonal projections."""

from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import prod


def dot(left, right):
    return sum(a * b for a, b in zip(left, right))


def assert_two_roots_bound(error_squared, left, right):
    # error <= sqrt(left) + sqrt(right); avoid irrational arithmetic.
    excess = error_squared - left - right
    assert excess <= 0 or excess**2 <= 4 * left * right


def check_orders():
    axes = ((1, 0, 0), (F(3, 5), F(4, 5), 0), (0, 1, 0),
            (F(-4, 5), 0, F(3, 5)), (0, F(5, 13), F(12, 13)))
    orders = pair_checks = split_checks = 0
    for order in permutations(axes):
        neighbors = [dot(a, b) for a, b in zip(order, order[1:])]
        pairs = list(combinations(range(len(order)), 2))
        moments = {pair: F(0) for pair in pairs}
        total = F(0)
        for word in product((-1, 1), repeat=len(order)):
            # A measured qubit is in the eigenstate for its previous outcome.
            probability = F(1, 2) * prod((1 + u * v * d) * F(1, 2)
                                         for u, v, d in zip(word, word[1:], neighbors))
            total += probability
            for i, j in pairs:
                moments[i, j] += probability * word[i] * word[j]
        assert total == 1
        for i, j in pairs:
            correlation = moments[i, j]
            assert correlation == prod(neighbors[i:j])
            squared_error = (correlation - dot(order[i], order[j]))**2
            for c in range(i, j):
                left = sum(1 - dot(order[i], order[k])**2 for k in range(i + 1, c + 1))
                right = sum(1 - dot(order[j], order[k])**2 for k in range(c + 1, j))
                assert_two_roots_bound(squared_error, left, right)
                split_checks += 1
            pair_checks += 1
        orders += 1
    return orders, pair_checks, split_checks


def check_spacers():
    tested = 0
    for tangent in (F(1, 4), F(1, 8), F(1, 16)):
        cosine = (1 - tangent**2) / (1 + tangent**2)
        sine = 2 * tangent / (1 + tangent**2)
        for count in range(1, 13):
            vector = (F(0), F(1))
            for k in range(count):
                axis = ((-1)**k * sine, cosine)
                projection = dot(vector, axis)
                vector = tuple(projection * coordinate for coordinate in axis)
            survival = cosine**2 * (cosine**2 - sine**2)**(count - 1)
            assert vector[1] == survival
            assert (1 - survival)**2 <= count * sine**2
            tested += 1
    # The old and new bounds separate even before considering their limits.
    length = 16
    tangent = F(1, length**3)
    sine = 2 * tangent / (1 + tangent**2)
    assert length**4 * sine / 8 > 1
    assert length**2 * sine / 8 < F(1, 32)
    return tested


def check_uniform_order():
    # Sites 0,1 are opposite Z axes. Site 3 is tilted with sine 4/5.
    # Sites 2,4,5 are scalars. Repeat a native triple to check multiplicity.
    triples = ((0, 1, 2), (0, 1, 2), (3, 4, 5))
    costs = {(0, 3): F(64, 25), (1, 3): F(64, 25)}

    def squared(j, k):
        return costs.get(tuple(sorted((j, k))), 0)

    sites = range(6)
    predicted = sum(squared(j, k) for triple in triples for j in triple for k in sites) / 3
    exact_costs = {}
    for order in permutations(sites):
        position = {v: i for i, v in enumerate(order)}
        cost = 0
        for triple in triples:
            for u, v in combinations(triple, 2):
                first, last = sorted((position[u], position[v]))
                cost += sum(squared(k, order[last]) for k in order[first + 1:last])
        exact_costs[order] = cost
    assert sum(exact_costs.values()) / len(exact_costs) == predicted
    prefix = ()
    for i in sites:
        costs_by_next = {v: [cost for order, cost in exact_costs.items() if order[:i + 1] == (*prefix, v)]
                         for v in sites if v not in prefix}
        best = min(costs_by_next, key=lambda v: F(sum(costs_by_next[v]), len(costs_by_next[v])))
        prefix += (best,)
    assert exact_costs[prefix] <= predicted
    print(f"{len(exact_costs)} permutations verify the order-average identity and greedy choice")


if __name__ == "__main__":
    orders, pairs, splits = check_orders()
    print(f"{orders} orders, {pairs} exact pair moments and {splits} interval splits passed")
    print(f"{check_spacers()} alternating spacer calculations and the rational separation passed")
    check_uniform_order()
