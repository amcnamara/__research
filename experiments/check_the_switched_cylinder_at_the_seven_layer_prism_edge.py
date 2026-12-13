"""Check the path repair on the cylinder and the reverse bound by empty layers.

The two-phase example here is a rational synthetic terminal law. The separate
K5,5 test counts true unit graphs with no phase hypothesis.
"""

from collections import Counter, defaultdict, deque
from fractions import Fraction as F
from itertools import product

import networkx as nx


def cylinder_edges(length, width):
    # Endpoints, seam bit, then dual endpoints for each edge, including parallel dual edges.
    def face(i, j):
        if j < 0:
            return "top"
        if j == width - 1:
            return "bottom"
        return (i % length, j)

    for i, j in product(range(length), range(width)):
        v = i + j * length
        yield v, (i + 1) % length + j * length, int(i == length - 1), face(i, j-1), face(i, j)
        if j + 1 < width:
            yield v, v + length, 0, face(i-1, j), face(i, j)


def path_and_swaps(rows, bits):
    dual = defaultdict(list)
    for key, (i, j, p, a, b) in enumerate(rows):
        if bits[i] ^ bits[j] ^ p:
            dual[a].append((b, key))
            dual[b].append((a, key))
    assert {v for v in dual if len(dual[v]) % 2} == {"top", "bottom"}
    parent = {"top": None}
    queue = deque(["top"])
    while queue:
        v = queue.popleft()
        for u, key in dual[v]:
            if u not in parent:
                parent[u] = (v, key)
                queue.append(u)
    path = set()
    v = "bottom"
    while v != "top":
        v, key = parent[v]
        path.add(key)
    # Recover and verify an actual permutation on all lanes after toggling just the path.
    neighbors = defaultdict(list)
    for key, (i, j, p, _, _) in enumerate(rows):
        for a, b in ((i, j), (j, i)):
            neighbors[a].append((b, p ^ int(key in path)))
    swaps = {0: 0}
    queue.append(0)
    while queue:
        a = queue.popleft()
        for b, p in neighbors[a]:
            if b not in swaps:
                swaps[b] = p ^ swaps[a]
                queue.append(b)
            assert swaps[a] ^ swaps[b] == p
    assert len(swaps) == len(bits)
    return path, swaps


def penalties(a, b, p):
    return (a[0] ^ b[p]) + (a[1] ^ b[1-p])


def check_paths():
    costs = [Counter(), Counter()]
    n_paths = n_pairs = 0
    for length, width in ((4, 1), (4, 2), (4, 3), (5, 3)):
        n = length * width
        rows = list(cylinder_edges(length, width))
        for bits in product(range(2), repeat=n):
            path, swaps = path_and_swaps(rows, bits)
            assert len(path) >= width
            n_paths += 1
            if (length, width) != (4, 2):
                continue
            incident = {u for key in path for u in rows[key][:2]}
            for defects in product(range(2), repeat=n):
                phases = [(b, b ^ 1 ^ d) for b, d in zip(bits, defects)]
                after = [a[::-1] if swaps[i] else a for i, a in enumerate(phases)]
                old = sum(penalties(phases[i], phases[j], p) for i, j, p, _, _ in rows)
                new = sum(penalties(after[i], after[j], 0) for i, j, *_ in rows)
                effective = sum(not any(defects[v] for v in rows[key][:2]) for key in path)
                assert old - new == 2 * effective
                assert effective >= len(path) - 4 * sum(defects[v] for v in incident)
                for seam, loss in ((1, old), (0, sum(
                        penalties(phases[i], phases[j], 0) for i, j, *_ in rows))):
                    costs[seam][sum(defects), loss, sum(map(sum, phases))] += 1
                n_pairs += 1
    print("dual paths and exact gauge checks", n_paths, n_pairs)
    # Product probabilities 1/5, 1/2. Bias phases by 20:21 on EACH copy.
    # The bias at each joint atom is between 1-1/40 and 1+1/40.
    q, r = F(1, 5), F(1, 2)
    rho = (1-q*q)*(1-r*r)/(1-q*r)**2
    k, rung = 20, 2200
    ratio = F(41, 39)**2
    a = 4 * ratio**4 * rho**(2*k)
    assert a <= F(1, 12)
    assert ratio**2 * rho**rung * (1-r)**(-16*k) <= rho**(8*k)
    # Clear all denominators. There are 8 rungs, 12 primal edges and 16 copies.
    largest = 8 * rung + 24 * k
    def mass(table):
        return sum(multiplicity * 21**ones * 20**(16-ones)
                   * rho.numerator**(bad*rung + loss*k)
                   * rho.denominator**(largest - bad*rung - loss*k)
                   for (bad, loss, ones), multiplicity in table.items())
    plain, twisted = map(mass, costs)
    assert 0 < F(twisted, plain) <= 4*(3*a)**2/(3*(1-3*a)) < 1
    print("synthetic budgets", k, rung, "ratio and envelope",
          float(F(twisted, plain)), float(4*(3*a)**2/(3*(1-3*a))))


def check_shells():
    # A suffix after any deletion order is an induced subgraph. Check all graphs
    # through six vertices, including disconnected suffixes and surviving isolates.
    cases = 0
    for graph in nx.graph_atlas_g():
        n = len(graph)
        if n > 6 or n == 0:
            continue
        independent = [set(u for u in graph if mask >> u & 1) for mask in range(1 << n)
                       if all(not (mask >> i & mask >> j & 1) for i, j in graph.edges)]
        for v in graph:
            distances = nx.single_source_shortest_path_length(graph, v)
            sizes = Counter(distances.values())
            vacancy = F(sum(v not in s for s in independent), len(independent))
            bound = F(1)
            for radius in range(n+1):
                if radius:
                    bound *= 1 - F(1, 2**sizes[radius])
                ball = {w for w in distances if distances[w] <= radius}
                allowed = [s for s in independent if s <= ball]
                local = F(sum(v not in s for s in allowed), len(allowed))
                assert local >= F(1, 2) and abs(local - vacancy) <= bound
                cases += 1
    print("exact deleted-graph vacancy tests", cases)


if __name__ == "__main__":
    check_paths()
    check_shells()
