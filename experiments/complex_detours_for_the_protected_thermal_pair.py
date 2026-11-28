"""Exact high-temperature jet and hyperbolic disk controls for the marked pair."""

from fractions import Fraction as Q
from itertools import combinations, product
from math import factorial


def jet(edges, order):
    """Normalized exponential energy moment coefficients on the incidence set."""
    vertices = sorted({v for u, w, _ in edges for v in (u, w)})
    result = [Q(0) for _ in range(order + 1)]
    for signs in product((-1, 1), repeat=len(vertices)):
        word = dict(zip(vertices, signs))
        energy = sum(j * word[u] * word[v] for u, v, j in edges)
        for k in range(order + 1):
            result[k] += Q(energy**k, factorial(k) * 2**len(vertices))
    return result


def logjet(p):
    result = [Q(0)]
    for k in range(1, len(p)):
        result.append(p[k] - sum((i * result[i] * p[k-i] for i in range(1, k)), Q(0)) / k)
    return result


def connected(edges):
    reached = {edges[0][0]}
    for _ in edges:
        for u, v, _ in edges:
            if u in reached or v in reached:
                reached.update((u, v))
    return all(u in reached and v in reached for u, v, _ in edges)


def connected_log(edges, order):
    total = [Q(0)] * (order + 1)
    for size in range(1, min(order, len(edges)) + 1):
        for support in combinations(edges, size):
            if connected(support):
                for k in range(size + 1):
                    for subset in combinations(support, k):
                        term = logjet(jet(subset, order))
                        for i, a in enumerate(term):
                            total[i] += (-1)**(size-k) * a
    assert total == logjet(jet(edges, order))
    return total


def expjet(p):
    result = [Q(1)]
    for k in range(1, len(p)):
        result.append(sum(i * p[i] * result[k-i] for i in range(1, k+1)) / k)
    return result


def trial_jets():
    calls = 0
    for strengths in product((-1, 2), repeat=3):
        graph = [(0, 1, strengths[0]), (1, 2, strengths[1]),
                 (2, 3, strengths[2]), (1, 3, -1), (4, 4, 2)]
        original = connected_log(graph, 4)
        for s, t in combinations(range(4), 2):
            collapsed = [(s if a == t else a, s if b == t else b, j)
                         for a, b, j in graph]
            identified = connected_log(collapsed, 4)
            relative = expjet([a-b for a, b in zip(identified, original)])
            numerator = [0] * 5
            for values in product((-1, 1), repeat=5):
                if values[s] == values[t]:
                    energy = sum(j * values[a] * values[b] for a, b, j in graph)
                    for k in range(5):
                        numerator[k] += Q(energy**k, 32*factorial(k))
            denominator = jet(graph, 4)
            assert all(sum(denominator[i]*relative[k-i]/2 for i in range(k+1))
                       == numerator[k] for k in range(5))
            calls += 1
    return calls


def inverse_step(a, r, val):
    return (a + r * val) / (1 + a * r * val)


def trial_disks():
    controls = 0
    for r in (Q(1, 2), Q(4, 5), Q(19, 20)):
        for jet_length in (1, 2, 3, 4):
            for parameters in product((Q(-3, 5), Q(0), Q(1, 4)), repeat=jet_length):
                left, right = Q(-1), Q(1)
                for a in reversed(parameters):
                    left = inverse_step(a, r, left)
                    right = inverse_step(a, r, right)
                diameter = (right-left)/(1-left*right)
                s = r**jet_length
                assert diameter <= 2*s/(1+s*s)
                if all(a == 0 for a in parameters):
                    assert diameter == 2*s/(1+s*s)
                controls += 1
    return controls


if __name__ == "__main__":
    print("Exact contracted and connected-support probability jets:", trial_jets())
    print("Exact Schur variability disks:", trial_disks())
