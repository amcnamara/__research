"""Lift an explicit flow after smoothing the residual wires at k <= 8."""
import networkx as nx

from four_edge_cuts_at_the_coupled_coloring_marker import closed_coloring


def network(pairs, nodes=()):
    g = nx.MultiGraph()
    g.add_nodes_from(nodes)
    g.add_edges_from(list(pairs.values()))
    return g


def connected(pairs, nodes):
    g = network(pairs, nodes)
    return nx.is_connected(g) and next(nx.bridges(g), None) is None


def small_core(pairs):
    """Keys are distinct integers, also on parallel edges and arising loops."""
    work = dict(pairs)
    serial = max(work) + 1
    saved = []
    result = {}
    while True:
        for e, (x, y) in list(work.items()):
            if x == y:
                result[e] = 3
                del work[e]
        g = network(work)
        v = next((v for v, d in g.degree() if d % 2 == 0), None)
        if v is None:
            assert all(d == 3 for _, d in g.degree()) and len(g) <= 8
            final = closed_coloring(list(work.values()))
            assert final is not None
            result.update(zip(work, final, strict=True))
            break
        ends = {e: y if x == v else x for e, (x, y) in work.items() if v == x or v == y}
        assert len(ends) in (2, 4)
        first, *tail = ends
        successes = 0
        accepted = None
        for second in tail:
            rest = tuple(k for k in tail if k != second)
            links = [(first, second)]
            if rest:
                links.append(rest)
            candidate = {e: p for e, p in work.items() if e not in ends}
            for j, (x, y) in enumerate(links):
                candidate[serial + j] = (ends[x], ends[y])
            if connected(candidate, set(g) - {v}):
                successes += 1
                if accepted is None:
                    accepted = candidate, links
        assert successes >= len(ends) // 2
        work, links = accepted
        saved.extend((serial + j, x, y) for j, (x, y) in enumerate(links))
        serial += len(links)
    for e, x, y in reversed(saved):
        result[x] = result[y] = result[e]
    return {e: result[e] for e in pairs}


def eight_flow(wires):
    """Unpinned wire-ID to endpoints map. A bridge certifies no flow."""
    names = list(wires)
    pairs = {j: tuple(wires[e]) for j, e in enumerate(names)}
    g = network(pairs)
    if any(d > 4 for _, d in g.degree()):
        raise ValueError("maximum degree four")
    if next(nx.bridges(g), None) is not None:
        return None
    output = {}
    for nodes in nx.connected_components(g):
        local = {e: (u, v) for e, (u, v) in pairs.items() if u in nodes}
        odd = sum(g.degree(v) % 2 for v in nodes)
        if odd > 8:
            raise ValueError("need a general linkage test")
        if odd:
            output.update(small_core(local))
        else:
            output.update(dict.fromkeys(local, 3))
    balances = dict.fromkeys(g, 0)
    for j, (x, y) in pairs.items():
        assert output[j] in (1, 2, 3)
        balances[x] ^= output[j]
        balances[y] ^= output[j]
    assert not any(balances.values())
    return {e: output[j] for j, e in enumerate(names)}
