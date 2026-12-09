"""Construct signed compact SAT words from projected pairs and local matching profiles."""

from collections import Counter, defaultdict
from itertools import combinations

import networkx as nx

from affine_component_profiles_for_three_shore_sat_matchings import (
    color_profile, component_edges, profile_table,
)
from rainbow_matchings_in_the_compact_sat_source import RainbowSource, buckets, projection
from three_shore_sat_matching_by_independent_color_parities import covered_shores, parity_basis


def maximum_pair_support(triples, a, b):
    """Return every indexed triple supported on the chosen maximum-weight perfect pairing."""
    by_pair = defaultdict(list)
    graph = nx.Graph()
    for i,row in enumerate(triples):
        key = row[a], ~row[b]
        by_pair[key].append(i)
    for (v,w), edges in by_pair.items():
        graph.add_edge(v,w,weight=len(edges))
    permitted = set()
    for nodes in nx.connected_components(graph):
        part = graph.subgraph(nodes)
        left = {v for v in nodes if v >= 0}
        if 2*len(left) != len(nodes):
            return None
        if len({w for _,_,w in part.edges(data="weight")}) == 1:
            matching = nx.bipartite.maximum_matching(part,top_nodes=left)
            pairs = [(v,matching[v]) for v in left if v in matching]
        else:
            pairs = [tuple(sorted(pair,reverse=True))
                     for pair in nx.max_weight_matching(part,maxcardinality=True)]
        if len(pairs) != len(left):
            return None
        for key in pairs:
            permitted.update(by_pair[key])
    return permitted


def pair_multiplicity_matching(q, triples, a, b):
    """Maximize the number of retained triples at a projected perfect pairing, then lift."""
    permitted = maximum_pair_support(triples,a,b)
    if permitted is None:
        return None
    chosen, _ = projection(triples,permitted,a,3-a-b)
    if chosen is None or len(chosen) != q:
        return None
    if any(len({triples[e][s] for e in chosen}) != q for s in range(3)):
        raise AssertionError("the lifted projected pairing did not cover all three shores")
    return chosen


def compact_multiplicity_word(received):
    model = RainbowSource(received)
    for pair in combinations(range(3),2):
        chosen = pair_multiplicity_matching(model.q,model.triples,*pair)
        if chosen is not None:
            word = model.old_word(chosen)
            if any(not any(word[abs(lit)] == (lit > 0) for lit in row) for row in model.source.rows):
                raise AssertionError("the lifted matching failed a received signed clause")
            return pair, chosen, word
    return (), None, None


def small_table(triples, part, a, b):
    """Backtrack only when the component shore size itself is affordable."""
    options = list(buckets(triples,part,a).values())
    table = {}
    def visit(i,used,choice,profile):
        if i == len(options):
            table.setdefault(profile, frozenset(choice))
            return
        for e in sorted(options[i]):
            v = triples[e][b]
            if v not in used:
                visit(i+1,used|{v},choice+[e],profile ^ (1 << triples[e][3-a-b]))
    visit(0,set(),[],0)
    return table


def tables_for_projection(q, triples, a, b, *, cap=None):
    if cap is None:
        cap = 2*q.bit_length()
    matching, allowed = projection(triples,range(len(triples)),a,b)
    if matching is None or len(matching) != q or len(allowed) != len(triples):
        raise ValueError("expected a cubic projection with all edges allowed")
    parts = component_edges(triples,allowed,a,b)
    bases = [parity_basis(triples,part,a,b)[0] for part in parts]
    if any(len(basis)>cap and len(part)//3>cap for part,basis in zip(parts,bases,strict=True)):
        return None
    result = []
    for part,basis in zip(parts,bases,strict=True):
        if len(part)//3 <= cap:
            table = small_table(triples,part,a,b)
        else:
            table, _ = profile_table(triples,part,a,b,basis)
        result.append((part,table))
    return result


def nearest_matching(q, triples, a, b, *, cap=None):
    tables = tables_for_projection(q,triples,a,b,cap=cap)
    if tables is None:
        return None
    total, matching = 0, set()
    third = 3-a-b
    for part, table in tables:
        target = color_profile(triples,part,third)
        distance, nearest = min(((p^target).bit_count(),p) for p in table)
        total += distance
        matching.update(table[nearest])
    counts = Counter(triples[e][third] for e in matching)
    empty = q-len(counts)
    if len(matching) != q or empty > total:
        raise AssertionError("local parity prices did not cover the actual holes")
    return matching, total, empty


def optimal_subset_for_labels(model, matching):
    """Minimize the compact common-label cost over subsets of a fixed projected matching."""
    repaired = model.trim_full_colors(matching)
    return repaired, model.label_price(repaired)


def compact_profile_word(received, *, cap=None):
    model = RainbowSource(received)
    if not covered_shores(model.q,model.triples) or len(model.triples) != 3*model.q:
        raise ValueError("expected cubic matching triples")
    best = None
    for a,b in combinations(range(3),2):
        result = nearest_matching(model.q,model.triples,a,b,cap=cap)
        if result is None:
            continue
        matching, distance, holes = result
        chosen, price = optimal_subset_for_labels(model,matching)
        if best is None or price < best[0]:
            best = price, (a,b), distance, holes, chosen
        if price == 0:
            break
    if best is None:
        return None, None
    return best, model.old_word(best[-1],pay=False)
