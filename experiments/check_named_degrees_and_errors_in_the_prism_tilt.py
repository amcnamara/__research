"""Independently count the actual tilted joins and challenge signed count subtraction."""

from fractions import Fraction as F
from itertools import product
from math import prod

import networkx as nx

from no_leaves_in_the_fixed_density_prism_front import core_pair, cells, regular_split, dummy, chain
from connected_unit_counts_from_a_prism_edge_with_equal_neighborhoods import marker


def payload():
    g = nx.Graph()
    g.add_nodes_from((91, 17, 54, 1001, 20, 57, 4))
    g.add_edges_from((x, y) for x in g for y in g if x < y and (x, y) != (20, 54))
    assert len(g) == 7 and g.number_of_edges() == 20
    return g


def own(g, root, k, h):
    # Number paths by the labels retained in both tilts.
    G = nx.Graph([(0, 1), (0, 2), (1, 3), (2, 4), (3, 5)])
    nx.add_cycle(G, [22, 23, 24, 25])
    G.add_edge(4, 22)
    x, y = [6, 14], [26, 30]
    p, q = (x, y) if k == 0 else (y, x)
    nx.add_path(G, [22] + p + q)
    for j in range(2):
        l = {v: i + x[j] + 1 for i, v in enumerate(g)}
        G.add_edges_from((l[u], l[v]) for u, v in g.edges)
        G.add_edge(p[j], l[root])
        t = y[j] + 1
        nx.add_cycle(G, [t, t + 1, t + 2])
        G.add_edge(t, q[j])
        s = 34 + j * 3
        nx.add_cycle(G, [s, s + 1, s + 2])
        G.add_edges_from(((s, y[j]), (s + 1, y[j])))
    tail = q[-1]
    for i in range(3):
        t = 40 + i * 8
        G.add_edge(tail, t)
        high = i < h
        G.add_edges_from((t, t + j) for j in ([3, 4, 5, 6, 7] if high else [1, 3, 4, 5, 7]))
        G.add_edges_from((t + 1, t + j) for j in range(2, 8 if high else 7))
        if not high:
            G.add_edge(t + 6, t + 7)
        tail = t + 2
    G.add_edge(tail, 64)
    G.add_edges_from((64 + i, 70 + j) for i, j in product(range(6), repeat=2) if i + j)
    return G


def tilts():
    g = payload()
    deg = None
    for k in (0, 1):
        base, last = core_pair(g, 54, 2, k, lambda: marker(1, 1))
        all_counts = []
        for h in range(4):
            x = cells(base, last, 3, 1, h)
            assert nx.utils.graphs_equal(x, own(g, 54, k, h))
            total = count(x)
            assert total == recurrence(g, 54, k, h)
            if h:
                assert F(6, 5) <= F(total, all_counts[-1]) <= F(3, 2)
            all_counts.append(total)
            y = x.subgraph(range(6, 76))
            assert len(y) == 70 and y.number_of_edges() == 140 and nx.is_connected(y)
            this = tuple(y.degree(i) for i in range(6, 76))
            assert min(this) == 2 and max(this) == 6
            if deg is not None:
                assert this == deg
            # Bypassing the four-cycle restores a label mismatch in the exterior.
            bare = y.subgraph(set(y) - set(range(22, 26)))
            if k == 0:
                assert (bare.degree(6), bare.degree(26)) == (2, 5)
            else:
                assert (bare.degree(6), bare.degree(26)) == (3, 4)
            deg = this
        print("tilt", k, "tail", last, "joined totals", all_counts)


def cut_graph():
    graph = nx.Graph([(0, 1)])
    for i in range(5):
        g = payload()
        v = {t: 10000 * i + 20 + t for t in g}
        graph.add_edges_from((v[x], v[y]) for x, y in g.edges)
        graph.add_edges_from([(0, v[20]), (1, v[54])])
    assert set(dict(graph.degree()).values()) == {6}
    return graph


def count(g):
    """Eliminate a vertex of least current degree. Each table is a small truth table."""
    adj = {i: set(g[i]) for i in g}
    terms = [((i, j), (1, 1, 1, 0)) for i, j in g.edges]
    out = 1
    while adj:
        v = min(adj, key=lambda w: len(adj[w]))
        neighbors = tuple(adj.pop(v))
        work = [(vs, t) for vs, t in terms if v in vs]
        terms = [(vs, t) for vs, t in terms if v not in vs]
        for u in neighbors:
            adj[u].remove(v)
            adj[u].update(set(neighbors) - {u})
        tbl = []
        for bits in range(1 << len(neighbors)):
            b = {u: (bits >> i) & 1 for i, u in enumerate(neighbors)}
            z = 0
            for pin in (0, 1):
                b[v] = pin
                z += prod(t[sum(b[x] << k for k, x in enumerate(vs))] for vs, t in work)
            tbl.append(z)
        if neighbors:
            terms.append((neighbors, tbl))
        else:
            out *= tbl[0]
    return out


def recurrence(g, root, k, h):
    # Enumerate isolated blocks and endpoint spins independently of the bridge products.
    bare, tap = marker(1, 1)
    X = count(bare)
    Y = count(bare.subgraph(set(bare) - {tap}))
    cycle = nx.cycle_graph(4)
    assert count(cycle) == 7 and count(cycle.subgraph([1, 2, 3])) == 5
    Z = count(g)
    W = count(g.subgraph(set(g) - {root}))
    assert (Z, W) == (9, 7)
    l, r = 5 * X, 2 * Y
    u, v = X - Y, Y
    for i in range(2):
        l, r = (l + r) * Z * 4**k, l * W * 2**k
        if i == 0:
            u, v = (u + v) * Z * 2**k, v * W
        else:
            u, v = (u + v) * Z * 2**k, u * W
    A = u + v
    c, d = 4 * 4**(1 - k), 3 * 2**(1 - k)
    assert dummy(2, k) == c * c + 2 * c * d
    for _ in range(2):
        l, r = (l + r) * c, l * d
    tail = chain(3, 1, h)
    normalization = 7 * dummy(2, k) * sum(tail[:2]) * 2**(2 * k) * A
    l, r = l * tail[0] + r * tail[2], l * tail[1] + r * tail[3]
    assert F(45, 112) <= F(l + r, normalization) <= F(10, 7)
    return l + r


def obstruction():
    G = nx.Graph([(0, 1)])
    for i in range(5):
        v = 2 + i
        a = 7 + 8 * i
        U = range(a, a + 4)
        V = range(a + 4, a + 8)
        G.add_edges_from([(0, v), (1, v), (a, a + 1), (a + 2, a + 3)])
        nx.add_cycle(G, V)
        G.add_edges_from(product(U, V))
        G.add_edges_from((v, u) for u in U)
    return G


def condition(g):
    assert nx.is_connected(g) and all(d == 6 for _, d in g.degree())
    masks = {}

    def Z(*omit):
        key = frozenset(omit)
        if key not in masks:
            masks[key] = count(g.subgraph(set(g) - key))
        return masks[key]
    total = Z()
    vals = []
    limit = (1 + F(32, 33)**4)**5
    for u, v in g.edges:
        a, b, z = Z(u), Z(v), Z(u, v)
        assert a + b - z == total
        assert z <= min(a - z, b - z) * limit
        vals.append(F(a + b + z, total))
    assert sum(vals) / len(vals) <= F(5, 2)
    assert limit < 24 and max(vals) < F(37, 13) < F(49, 17)
    print("order, Z, max condition", len(g), total, max(vals))
    return total, max(vals), Z(0, 1)


def hostile(g):
    total, price, z = condition(g)
    assert (total, z) == (22**5 + 2 * 15**5, 22**5) and price == 1 + F(2 * z, total) > F(5, 2)
    rho = F(10001, 10000)
    assert rho - 1 < F(5120, 36 * 940000)
    terms = 22**5 + 15**5
    u = terms * rho
    v = terms / rho
    assert 2 * v - z * rho**5 > 1
    # Each of 7 component estimates may be perturbed independently.
    observed = []
    previous = {}
    for mask in range(128):
        raw = []

        def perturb(H, root):
            assert H.degree(root) <= 5 and min(dict(H.degree()).values()) >= 4
            key = frozenset(H)
            if key not in previous:
                previous[key] = count(H)
            t = previous[key]
            s = rho if (mask >> len(raw)) & 1 else 1 / rho
            raw.append((len(H), t))
            return t * s
        result = regular_split(g, perturb)
        assert raw == [(46, terms)] * 2 + [(9, 22)] * 5
        observed.append(result)
    assert min(observed) == 2 * v - z * rho**5 and max(observed) == 2 * u - z / rho**5
    assert max(observed) / total <= rho**15 and total / min(observed) <= rho**15
    print("hostile errors, minimum/maximum ratio", min(observed) / total, max(observed) / total)


def schedule():
    # Fixed edge per component. Check the 3t log budget with rational inequalities.
    t = F(1, 70)
    assert F(37, 13) + t / (1 - t) <= 3 - F(9, 2) * t
    assert F(3 * 5120, 36 * 10000) < F(1, 20)
    for g in (nx.complete_graph(7), cut_graph()):
        n = 0

        def cb(H, v):
            nonlocal n
            n += 1
            assert H.degree(v) <= 5 and min(dict(H.degree()).values()) >= 4
            return count(H)
        assert regular_split(g, cb) == condition(g)[0]
        assert n == (3 if len(g) == 7 else 7)
    # Low-degree leaves make the published endpoint-only bound sharp.
    leaves = nx.Graph([(0, 1)] + [(i % 2, i) for i in range(2, 12)])
    z = count(leaves.subgraph(range(2, 12)))
    assert F(2 * z, count(leaves)) + 1 == F(49, 17)
    hostile(obstruction())


if __name__ == '__main__':
    tilts()
    schedule()
