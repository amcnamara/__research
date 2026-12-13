"""Signed disjoint prism measurements giving an ideal law and a second calibrated shore."""

import networkx as nx

from two_unmeasured_sat_names_in_a_parsimonious_prism import GuardedPrism


def opposing(weights, relations, calibration, *, side=None):
    """The ordered pairs in relations point from lower to upper."""
    n = len(weights)
    degrees = [max(int(e > 0), -e) for e in weights]
    dag = nx.DiGraph()
    dag.add_nodes_from(range(n))
    for u, v in relations:
        degrees[u] += 1
        degrees[v] += 1
        dag.add_edge(u, v)
    if not n or calibration < 1 or len(dag) != n or not nx.is_directed_acyclic_graph(dag):
        raise ValueError("expected a nonempty order and positive calibration")
    lengths = [max(1, d-2) for d in degrees]
    lengths[0] += max(0, calibration-sum(lengths))
    sources = sum(lengths)
    used = sources+sum(map(abs, weights))+len(relations)+1
    minimum = max(4, 2*((used+5)//6))
    side = minimum if side is None else side
    if side < minimum or side % 2:
        raise ValueError("insufficient even prism side")
    prism = nx.circular_ladder_graph(side)
    edges = list(prism.edges())
    color = nx.bipartite.color(prism)

    def port(j, reverse=False):
        return len(prism)+12*j+5*(1 ^ color[edges[j][0]] ^ int(reverse))

    checks, pools = [], []
    j = 0
    for h in lengths:
        pool = []
        for i in range(h):
            p = port(j)
            checks.append((p+6, port(j, True)+6, 0))
            row = [(p+2, 0), (p+3, 1), (p+4, 1)]
            if i:
                x, sign = pool.pop()
                y, other = row.pop()
                checks.append((x, y, sign ^ other))
            pool.extend(row)
            j += 1
        pools.append(pool)
    assert j == sources
    for i in range(calibration, sources):
        checks.append((port(i-1, True)+3, port(i, True)+4, 0))

    def lock(edge):
        q = port(edge, True)
        checks.append((q+5, q+6, 0))
        return port(edge)

    def join(token, target, sign):
        v, polarity = token
        checks.append((v, target, polarity ^ sign))

    for u, v in relations:
        p = lock(j)
        join(pools[v].pop(), p+5, 0)
        join(pools[u].pop(), p+3, 1)
        j += 1
    for i, e in enumerate(weights):
        if e > 0:
            token = pools[i].pop()
            for _ in range(e):
                p = lock(j)
                join(token, p+3, 1)  # A = 1-x gives two choices at x = 1.
                token = p+4, 1
                j += 1
        else:
            for _ in range(-e):
                p = lock(j)
                join(pools[i].pop(), p+5, 0)  # B = x gives two choices at x = 0.
                j += 1
    # One opposite factor three, so the relative scalar is not a power of two.
    checks.append((port(j)+5, port(j)+6, 0))
    assert j+1 == used
    assert 2*len(checks) == len({v for a, b, _ in checks for v in (a, b)})
    return GuardedPrism(None, prism, tuple(checks), (), sources, 3*side-used, (0, 1 ^ color[0]))


def split_order(relation, n, height, calibration, *, covers_only=False):
    """Replace every old site by a pair with a costly split and both zero-cost endpoints."""
    arcs = [(2*i, 2*i+1) for i in range(n)]
    for u, v in relation:
        if covers_only:
            arcs.append((2*u+1, 2*v))
        else:
            arcs.extend((2*u+i, 2*v+j) for i in range(2) for j in range(2))
    return opposing([-height, height]*n, arcs, height*n+calibration)
