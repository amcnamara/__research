"""Read a cubic matching graph and its disjoint conflict pairs from compulsory nominations."""

from collections import defaultdict
from itertools import combinations, product

import networkx as nx

from alternating_cycle_distance_for_dense_gibbs_checks import complete_matching
from choosing_pivot_polarities_before_exterior_pairs import named_two_sat
from graphic_row_syndromes_on_signed_pivot_clauses import indices
from marked_cographic_syndromes_on_antipodal_horn_regions import priced_nomination_word
from physical_gibbs_comparisons_on_signed_matching_sources import MatchingGraph


def received_matching_graph(price):
    if price.baseline_total:
        return None
    rows = defaultdict(list)
    for v, col in price.columns.items():
        for j in indices(col):
            rows[j].append(v)
    if not rows or price.syndrome != (1 << len(rows))-1 or any(len(row) != 3 for row in rows.values()):
        return None
    ends = defaultdict(list)
    conflicts = {}
    used = set()
    for j,row in rows.items():
        leaves = [v for v in row if price.columns[v].bit_count() == 1]
        if not leaves:
            for v in row:
                ends[v].append(j)
            continue
        if len(leaves) != 1:
            return None
        a,b = (v for v in row if v != leaves[0])
        if a in used or b in used:
            return None
        conflicts[leaves[0]] = a,b
        used.update((a,b))
    graph = nx.Graph()
    for v,sites in ends.items():
        if len(sites) != 2 or graph.has_edge(*sites):
            return None
        graph.add_edge(*sites, name=v)
    if not used <= ends.keys() or any(d != 3 for _,d in graph.degree()):
        return None
    return graph, conflicts


def matching_queries(graph):
    vertices = {v:i for i,v in enumerate(sorted(graph))}
    labels = []
    endpoints = []
    incident = [0]*len(vertices)
    for name,u,v in sorted((v,a,b) for a,b,v in graph.edges.data("name")):
        a,b = sorted((vertices[u],vertices[v]))
        bit = 1 << len(labels)
        labels.append(name)
        endpoints.append((a,b))
        incident[a] |= bit
        incident[b] |= bit
    numbered = MatchingGraph(tuple(endpoints), tuple(incident), 0, ())
    mask = {v:1 << i for i,v in enumerate(labels)}
    def solve(pins):
        required = sum(mask[v] for v,b in pins.items() if b)
        forbidden = sum(mask[v] for v,b in pins.items() if not b)
        selected = complete_matching(numbered, required, forbidden)
        return None if selected is None else {labels[i] for i in indices(selected)}
    return solve


def allowed_components(graph, *, cubic=True):
    # In a cubic graph every bridge cuts off an odd number of vertices.
    bridges = list(nx.bridges(graph)) if cubic else []
    covered = {v for e in bridges for v in e}
    if len(covered) != 2*len(bridges):
        return None
    forced = {graph[a][b]["name"] for a,b in bridges}
    remaining = graph.subgraph(graph.nodes-covered)
    allowed = nx.Graph()
    allowed.add_nodes_from(remaining)
    for vertices in nx.connected_components(remaining):
        part = remaining.subgraph(vertices)
        match = matching_queries(part)
        first = match({})
        if first is None:
            return None
        for a,b,v in part.edges.data("name"):
            if v in first or match({v:1}) is not None:
                allowed.add_edge(a,b,name=v)
    return forced, [allowed.subgraph(s).copy() for s in nx.connected_components(allowed)]


def joint_conflict_exclusions(graph, pairs, match):
    """Exclude each edge with no completion avoiding some set of at most two conflicts."""
    def complete(edge, constraints):
        for omissions in product(*constraints):
            if edge not in omissions:
                pins = dict.fromkeys(omissions,0)
                pins[edge] = 1
                witness = match(pins)
                if witness is not None:
                    return witness
        return None

    rejected = set()
    for edge in (name for _,_,name in graph.edges.data("name")):
        first = match({edge:1})
        if first is None:
            rejected.add(edge)
            continue
        # A blocking family hits the first witness. If it contains pair p,
        # its other pair must hit any one witness that avoids p.
        for p in pairs:
            if not all(v in first for v in p):
                continue
            second = complete(edge,[p])
            if second is None or any(all(v in second for v in q) and complete(edge,[p,q]) is None for q in pairs):
                rejected.add(edge)
                break
    return rejected


def remove_implied_conflicts(graph, conflicts, *, joint=False):
    """Forbid a conflicted edge when selecting it would require its partner."""
    remaining = graph.copy()
    rounds = []
    while True:
        match = matching_queries(remaining)
        if match({}) is None:
            return None
        ends = {v:(a,b) for a,b,v in remaining.edges.data("name")}
        pairs = [(a,b) for a,b in conflicts.values() if a in ends and b in ends]
        if joint:
            rejected = joint_conflict_exclusions(remaining,pairs,match)
        else:
            rejected = set()
            for a,b in pairs:
                if match({a:1,b:0}) is None:
                    rejected.add(a)
                if match({a:0,b:1}) is None:
                    rejected.add(b)
        if not rejected:
            return remaining, rounds
        rounds.append(sorted(rejected))
        remaining.remove_edges_from(ends[v] for v in rejected)


def projected_matching_word(price, *, record=None, condition_pairs=False, joint=False):
    received = received_matching_graph(price)
    if received is None:
        return None
    graph, conflicts = received
    rounds = []
    if condition_pairs or joint:
        conditioned = remove_implied_conflicts(graph, conflicts, joint=joint)
        if conditioned is None:
            return None
        graph, rounds = conditioned
    decomposition = allowed_components(graph, cubic=not rounds)
    if decomposition is None:
        return None
    forced, parts = decomposition
    exposed = {v for pair in conflicts.values() for v in pair}
    forbidden = [(-a,-b) for a,b in conflicts.values()]
    queries = []
    movable = set()
    for part in parts:
        labels = sorted(v for _,_,v in part.edges.data("name") if v in exposed)
        match = matching_queries(part)
        queries.append((labels,match))
        movable.update(labels)
        for size in (1,2):
            for scope in combinations(labels,size):
                for bits in product((0,1), repeat=size):
                    if match(dict(zip(scope,bits))) is None:
                        rule = tuple(-v if b else v for v,b in zip(scope,bits))
                        forbidden.append(rule if size == 2 else rule*2)
    for v in exposed-movable:
        lit = v if v in forced else -v
        forbidden.append((lit,lit))
    boundary = named_two_sat(exposed, forbidden)
    if record is not None:
        record.update(vertices=len(graph), pairs=len(conflicts), bridges=len(forced),
                      components=len(parts), exposed=[len(s) for s,_ in queries], clauses=len(forbidden))
        if condition_pairs or joint:
            record["excluded_by_round"] = rounds
    if boundary is None:
        return None
    selected = set(forced)
    for labels,match in queries:
        choices = {v:boundary[v] for v in labels}
        extend = match(choices)
        if extend is None:
            if record is not None:
                record["infeasible_projection"] = choices
            return None
        selected.update(extend)
    for slack,(a,b) in conflicts.items():
        if a in selected and b in selected:
            raise ArithmeticError("the returned matching uses conflicting edges")
        if a not in selected and b not in selected:
            selected.add(slack)
    total = sum(price.weights[v] for v in selected)
    if total != price.request_total:
        raise ArithmeticError("the matching did not supply exactly one nomination per request")
    return {v:b ^ (v in selected) for v,b in price.baseline.items()}, 0, total


def projected_nomination_word(tables, *, rows=None, record=None, condition_pairs=False, joint=False):
    return priced_nomination_word(tables, rows, lambda p:
                                  projected_matching_word(p, record=record, condition_pairs=condition_pairs, joint=joint))
