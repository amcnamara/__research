"""Choose a received matching color and repair its complete raw evaluation at the actual scopes."""

from collections import Counter, defaultdict
import networkx as nx

from identifying_left_queries_from_opposite_folded_banks import NativeQueryBanks
from independent_separating_parities_for_two_scope_sat import read_scopes
from marked_cographic_syndromes_on_antipodal_horn_regions import priced_nomination_word
from one_positive_seed_in_the_signed_sat_ring import read_split
from pair_projections_of_matchings_on_signed_horn_requests import matching_queries, received_matching_graph
from reading_variable_consistency_rings_from_signed_sat_clauses import read_ring
from recovering_original_clauses_from_repeated_query_evaluations import marked_relations, recover_original
from selecting_two_matchings_from_the_signed_sat_ring import product_choices_from_corners
from ternary_edge_factors_from_signed_sat_clauses import signed_tables


def cheapest_matching_color(price, record=None):
    received = received_matching_graph(price)
    if received is None:
        return None
    graph,conflicts = received
    if not nx.is_bipartite(graph):
        return None
    graph = graph.copy()
    colors = []
    costs = []
    for _ in range(3):
        matching = matching_queries(graph)({})
        if matching is None:
            raise ArithmeticError("a regular bipartite residual has no perfect matching")
        colors.append(matching)
        costs.append(sum(price.weights[y] for y,(a,b) in conflicts.items() if a in matching and b in matching))
        graph.remove_edges_from([(u,v) for u,v,e in graph.edges.data("name") if e in matching])
    assert not graph.number_of_edges()
    best = min(range(3),key=lambda i:(costs[i],sorted(colors[i])))
    selected = set(colors[best])
    for slack,(a,b) in conflicts.items():
        if (a in selected) == (b in selected):
            selected.add(slack)
    weight = sum(price.weights[v] for v in selected)
    assert weight == price.request_total+2*costs[best]
    if record is not None:
        record.update(costs=tuple(costs),selected=best,pairs=len(conflicts),vertices=len(graph),
                      ties=costs.count(costs[best]))
    return {v:b ^ (v in selected) for v,b in price.baseline.items()},costs[best],weight


def received_color_labels(rows, *, record=None):
    return received_matching_labels(rows,cheapest_matching_color,record=record)


def received_matching_labels(rows,solver, *, record=None):
    counts = Counter(rows)
    ring = read_ring(counts)
    work,owner,padding = read_split(ring.old)
    result = priced_nomination_word(signed_tables(work),work,lambda p:solver(p,record))
    if result is None:
        raise ValueError("received nomination system has no recognized bipartite cubic host")
    source,cost,_ = result
    split = {v:source[g] for v,g in owner.items()} | dict.fromkeys(padding,0)
    raw,_ = ring.extend(split,allow_failed=True)
    totals,holes,ends = read_scopes(counts)
    labels = {}
    repaired = set()
    for scope,forbidden in holes.items():
        value = sum(raw[v]<<j for j,v in enumerate(scope))
        if value in forbidden:
            if totals[scope] != 2 or {value,value^7} != set(forbidden):
                raise ArithmeticError("a color defect failed outside an antipodal nomination scope")
            name = min(scope)
            value ^= 1 << scope.index(name)
            assert value not in forbidden and name not in repaired
            repaired.add(name)
        labels[scope] = value
    assert len(repaired) == cost
    if record is not None:
        profile = Counter()
        for v,near in ends.items():
            disagree = sum(totals[s] for s in near if (labels[s] >> s.index(v) & 1) != raw[v])
            profile[disagree] += 1
        assert set(profile) <= {0,2} and profile[2] == cost
        record.update(sites=len(raw),clauses=sum(counts.values()),profile=(profile[0],0,profile[2]))
    return raw,labels


def complete_color_word(printed):
    return complete_matching_word(printed,cheapest_matching_color)


def complete_matching_word(printed,solver):
    source = NativeQueryBanks.read(printed,support_only=True)
    relations,union = marked_relations(source.supports)
    original = recover_original(relations,union)
    corners = {}
    for rows in connected_raw_copies(original.clauses):
        _,local = received_matching_labels(rows,solver)
        corners.update(local)
    exterior = {}
    for chosen,(_,choices) in zip(product_choices_from_corners(corners,original,relations),relations,strict=True):
        exterior.update(choices[chosen])
    return source.lift_with_loss(exterior)


def connected_raw_copies(rows):
    """Separate the tagged copies before choosing the cheapest of their colors."""
    parts = nx.utils.UnionFind()
    for row in rows:
        parts.union(*map(abs,row))
    groups = defaultdict(list)
    for row in rows:
        groups[parts[abs(row[0])]].append(row)
    return groups.values()
