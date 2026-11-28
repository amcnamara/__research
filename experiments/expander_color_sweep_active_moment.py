"""Compare one color sweep with the exact active Gibbs law on a single expander."""

from collections import Counter
from fractions import Fraction

from sampler_local_views import greedy_colors, mgg_edges, sweep_probability


def neighbors_of(n, edges):
    neighbors = [[] for _ in range(n)]
    for u, v in edges:
        neighbors[u].append(v)
        neighbors[v].append(u)
    return neighbors


def bit_probability(degree, ones, t):
    return t ** (degree - ones) / (t ** ones + t ** (degree - ones))


def test_conditional_table(side, t):
    n = side ** 2
    edges = mgg_edges(side)
    neighbors = neighbors_of(n, edges)
    colors = greedy_colors(neighbors, range(n))
    first = [v for v in range(n) if colors[v] == 0]
    assert len(first) * 9 >= n
    assert all(first_vertex not in neighbors[other]
               for first_vertex in first for other in first)
    first_odds = [bit_probability(len(neighbors[v]), 0, t) for v in first]
    eta = t ** 14 * (1 - t ** 2) / 8
    table = Counter()
    edge_weights = [t.numerator ** j * t.denominator ** (len(edges) - j)
                    for j in range(len(edges) + 1)]
    for x in range(1 << n):
        walls = sum(((x >> u) ^ (x >> v)) & 1 for u, v in edges)
        label = sum(((x >> v) & 1) << j for j, v in enumerate(first))
        table[label] += edge_weights[walls]
    total = sum(table.values())

    proposal = {}
    margins = []
    for label in table:
        plus = minus = Fraction(1)
        for j, p in enumerate(first_odds):
            one = (label >> j) & 1
            plus *= p if one else 1 - p
            minus *= 1 - p if one else p
            conditional = Fraction(table[label], table[label] + table[label ^ (1 << j)])
            assert conditional >= p + eta
            margins.append(conditional - p)
        proposal[label] = (plus + minus) / 2
    assert sum(proposal.values()) == 1
    projected = sum(Fraction(mass, total) ** 2 / proposal[label] for label, mass in table.items())

    if side == 3:
        order = sorted(range(n), key=colors.get)
        observed = Counter()
        full = 0
        for x in range(1 << n):
            q = (sweep_probability(x, 0, neighbors, order, t)
                 + sweep_probability(x, (1 << n) - 1, neighbors, order, t)) / 2
            observed[sum(((x >> v) & 1) << j for j, v in enumerate(first))] += q
            walls = sum(((x >> u) ^ (x >> v)) & 1 for u, v in edges)
            full += Fraction(edge_weights[walls], total) ** 2 / q
        assert observed == proposal
        assert full >= projected > 1
        print(f"Side three full active moment {float(full):.9f}.")
    return len(first), len(margins), min(margins), projected


def one_edge_control(t):
    # Fairly choosing between 00 and 11 makes the first spin exactly uniform here.
    neighbors = [[1], [0]]
    for x in range(4):
        q = (sweep_probability(x, 0, neighbors, [0, 1], t)
             + sweep_probability(x, 3, neighbors, [0, 1], t)) / 2
        walls = int(x in (1, 2))
        assert q == t ** walls / (2 * (1 + t))


def main():
    t = Fraction(1, 2)
    one_edge_control(t)
    for side in (3, 4):
        size, count, gap, moment = test_conditional_table(side, t)
        print(f"Side {side}, first class {size}, {count} exact conditional checks, "
              f"smallest excess {float(gap):.9f}, projected C {float(moment):.9f}.")
    for ratio in (Fraction(1, 2 ** 95), Fraction(1, 2), Fraction(9, 10)):
        eta = ratio ** 14 * (1 - ratio ** 2) / 8
        least_bit = bit_probability(8, 0, ratio)
        for degree in range(1, 9):
            gain = bit_probability(degree, 1, ratio) - bit_probability(degree, 0, ratio)
            assert least_bit * gain >= eta > 0
    print("One-edge fair-phase sweep is exact. All 24 finite-energy inequalities passed.")


if __name__ == "__main__":
    main()
