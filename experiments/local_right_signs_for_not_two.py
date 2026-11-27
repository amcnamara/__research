"""Exact controls for the signed right-neighbor sampler and best native responses."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from math import comb, prod


def spins(n):
    return product((-1, 1), repeat=n)


def beta(degree):
    return F(sum(comb(degree, j) * abs(2 * j - degree)
                 for j in range(degree + 1)), degree * 2 ** degree)


def raw_count(edges, word, a):
    return sum((a[i] * t, word[j] * g, word[k] * h).count(-1) == 2
               for i, t, j, k, g, h in edges)


def convolve_absolute(color, tilt, correlations):
    mass = {0: F(1)}
    for edge, t in color:
        q = tilt[edge] * correlations[edge]
        next_mass = defaultdict(F)
        for k, p in mass.items():
            next_mass[k] += p * (1 + q) / 4
            next_mass[k + t] += p * (1 + q) / 4
            next_mass[k - t] += p * (1 - q) / 2
        mass = next_mass
    return sum(abs(k) * p for k, p in mass.items())


def sampler_law(neighbors, signed):
    n = len(neighbors)
    law = Counter()
    words = list(spins(n))
    for seeds in words:
        choices = []
        for j in range(n):
            field = sum(signed[e] * seeds[k] for e, k in neighbors[j])
            weights = []
            for bit in (-1, 1):
                majority = int(field == 0) + 2 * int(bit * field > 0)
                weights.append(2 * int(bit == seeds[j]) + majority)
            choices.append(weights)
        for word in words:
            weight = prod(row[int(bit > 0)] for row, bit in zip(choices, word))
            law[word] += weight
    total = 8 ** n
    assert sum(law.values()) == total
    return law, total


def check_raw():
    # The outer edges of a five-edge path share a color. Their distance
    # three separates their one-round neighborhoods. Other colors are single.
    edges = ((0, 1, 0, 1, -1, -1), (1, 1, 1, 2, 1, -1),
             (2, -1, 2, 3, -1, 1), (3, 1, 3, 4, -1, -1),
             (0, -1, 4, 5, 1, -1))
    m = len(edges)
    colors = defaultdict(list)
    neighbors = [[] for _ in range(6)]
    for idx, (i, t, j, k, _, _) in enumerate(edges):
        colors[i].append((idx, t))
        neighbors[j].append((idx, k))
        neighbors[k].append((idx, j))
    correlations = [(beta(len(neighbors[j])) + beta(len(neighbors[k]))) / 4
                    for _, _, j, k, _, _ in edges]
    # Raw predicate, optimized left cost and optimized gate count independently.
    lefts, rights = list(spins(len(colors))), list(spins(len(neighbors)))
    losses = {w: {a: raw_count(edges, w, a) for a in lefts} for w in rights}
    gates = {w: min(sum(t * a[i] == -1 and g * h * w[j] * w[k] == -1
                        for i, t, j, k, g, h in edges) for a in lefts) for w in rights}
    all_gains, by_choice = [], {}
    for tilt in spins(m):
        signed = [z * g * h for z, (_, _, _, _, g, h) in zip(tilt, edges)]
        law, total = sampler_law(neighbors, signed)
        q = [z * c for z, c in zip(tilt, correlations)]
        for value, (_, _, j, k, g, h) in zip(q, edges):
            assert F(sum(n * g * h * w[j] * w[k] for w, n in law.items()), total) == value
        direct = F(sum(n * min(losses[w].values()) for w, n in law.items()), 3 * m * total)
        gains = [sum(q[e] for e, _ in colors[i]) + 4 * convolve_absolute(colors[i], tilt, correlations)
                 for i in range(len(colors))]
        assert direct == (3 - sum(gains) / m) / 24
        all_gains.append(gains)
        by_choice[tilt] = direct
        for a in lefts:
            lhs = F(sum(n * losses[w][a] for w, n in law.items()), 3 * m * total)
            rhs = sum(3 - z + t * a[i] * (-1 + 3 * z)
                      for z, (i, t, _, _, _, _) in zip(q, edges)) / (24 * m)
            assert lhs == rhs
        if all(z == 1 for z in tilt):
            tilted_gate = F(sum(n * gates[w] for w, n in law.items()), total * m)
            fair_gate = F(sum(gates.values()), len(rights) * m)
            assert tilted_gate <= (1 - min(correlations)) * fair_gate
    by_color = sum(max(row[i] for row in all_gains) for i in range(len(colors)))
    best = min(by_choice.values())
    fair = F(sum(min(v.values()) for v in losses.values()), 3 * m * len(rights))
    assert best == (3 - by_color / m) / 24
    assert sum(by_choice.values()) / len(by_choice) == fair
    assert best < fair
    return len(by_choice), len(by_choice) * len(lefts), fair, best


def double_rooted_tree(d, r, salt):
    # Include every vertex at distance <=r from either end of edge (0,1).
    graph = [[(1, -1)], [(0, -1)]]
    frontier = [(0, 1), (1, 0)]
    for _ in range(r):
        added = []
        for v, parent in frontier:
            assert len(graph[v]) == 1 and graph[v][0][0] == parent
            for child in range(d - 1):
                j = len(graph)
                sign = -1 if (13 * v + 7 * j + child + salt) % 5 < 2 else 1
                graph.append([(v, sign)])
                graph[v].append((j, sign))
                added.append((j, v))
        frontier = added
    return graph


def signed_ball(graph, origin, coefficients):
    out = {origin: coefficients[0]}
    boundary = [(origin, -1, 1)]
    for c in coefficients[1:]:
        next_layer = []
        for v, parent, polarity in boundary:
            for w, s in graph[v]:
                if w != parent:
                    out[w] = c * polarity * s
                    next_layer.append((w, v, polarity * s))
        boundary = next_layer
    return out


def check_wave():
    n = 0
    for d, r, salt in product(range(2, 7), range(2, 5), range(3)):
        graph = double_rooted_tree(d, r, salt)
        for seed in range(4):
            coeff = [((seed + 1) * (j + 2) % 7) - 2 for j in range(r + 1)]
            left = signed_ball(graph, 0, coeff)
            right = signed_ball(graph, 1, coeff)
            var = coeff[0] ** 2 + sum(d * (d - 1) ** (k - 1) * coeff[k] ** 2
                                      for k in range(1, r + 1))
            assert var == sum(t * t for t in left.values()) == sum(t * t for t in right.values())
            cov = -sum(t * right.get(v, 0) for v, t in left.items())
            assert cov == 2 * sum((d - 1) ** k * coeff[k] * coeff[k + 1] for k in range(r))
            n += 1
    return n


def check_cutoff():
    # The two opposite poles on a fair pair of clauses have statistic Z-Z'.
    # Each of the two Z variables has counts 1,1,2 on 0,+1,-1.
    m = 1024
    step = ((-2, 2), (-1, 3), (0, 6), (1, 3), (2, 2))
    mass = {0: 1}
    for _ in range(m // 2):
        new = defaultdict(int)
        for z, count in mass.items():
            for delta, copies in step:
                new[z + delta] += count * copies
        mass = new
    total = 16 ** (m // 2)
    assert sum(mass.values()) == total
    fair = F(1, 8) - F(sum(abs(z) * n for z, n in mass.items()), 6 * m * total)
    correlated = (1 - beta(1) / 2) / 8
    assert fair > F(1, 8) - F(1, 128) > correlated == F(1, 16)
    return fair, correlated


if __name__ == "__main__":
    tilts, fixed, fair, best = check_raw()
    shells = check_wave()
    cutoff_fair, cutoff_signed = check_cutoff()
    print(f"{tilts} signed native tilt laws, {fixed} fixed-left raw identities, "
          f"{shells} signed tree shell controls")
    print(f"optimized left raw loss: fair {fair}, best correlated {best}")
    print(f"1,024-block cutoff 0.117188: fair {float(cutoff_fair):.6f}, "
          f"signed fixed-left {float(cutoff_signed):.6f}")
