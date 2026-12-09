"""Acquire planar deletions across vertex and edge clique separators in the measured net graph."""

import networkx as nx

from sweeping_planar_orders_for_two_native_sat_words import ordered_numbered_file


def edge_name(u, v):
    return (u, v) if u < v else (v, u)


def clique_omissions(graph):
    """Keep every gluing edge and return literal edges whose deletion makes the whole graph planar."""
    pending = [(set(part), set()) for part in nx.biconnected_components(graph) if len(part)>2]
    omitted = set()
    while pending:
        names, protected = pending.pop()
        host = graph.subgraph(names)
        if nx.check_planarity(host)[0]:
            continue
        for u, v in sorted(edge_name(a,b) for a,b in host.edges):
            parts = list(nx.connected_components(host.subgraph(names-{u,v})))
            if len(parts) > 1:
                for part in parts:
                    child = part | {u,v}
                    keep = {e for e in protected if e[0] in child and e[1] in child}
                    pending.append((child, keep | {(u,v)}))
                break
        else:
            options = sorted((data['weight'],edge_name(u,v)) for u,v,data in host.edges(data=True)
                             if edge_name(u,v) not in protected)
            kept = nx.Graph()
            kept.add_edges_from(protected)
            if not nx.check_planarity(kept)[0]:
                raise ValueError("nonplanar protected gluing edges")
            discarded = set()
            greedy_cost = 0
            for weight, (u,v) in sorted(options, key=lambda z: (-z[0],z[1])):
                kept.add_edge(u,v)
                if not nx.check_planarity(kept)[0]:
                    kept.remove_edge(u,v)
                    discarded.add((u,v))
                    greedy_cost += weight
            trial = host.copy()
            for weight, (u,v) in options:
                if weight >= greedy_cost:
                    break
                trial.remove_edge(u,v)
                if nx.check_planarity(trial)[0]:
                    discarded = {(u,v)}
                    break
                trial.add_edge(u,v)
            omitted.update(discarded)
    trial = graph.copy()
    trial.remove_edges_from(omitted)
    if not nx.check_planarity(trial)[0]:
        raise ArithmeticError("clique-sum repairs did not planarize the measured graph")
    return omitted


def split_numbered_file(path, side=6, *, incumbent=None):
    """Retain the better two native scores from the original and clique-separator entries."""
    if incumbent is None:
        incumbent = ordered_numbered_file(path,side)
    try:
        candidate = ordered_numbered_file(path,side,planarizer=clique_omissions)
    except ValueError as error:
        if 'nonplanar' not in str(error) and 'no tested pivot word' not in str(error):
            raise
        return incumbent
    def price(record):
        values = [loss for _,loss in record[2]]
        return max(values),sum(values)
    return min((incumbent,candidate), key=price)
