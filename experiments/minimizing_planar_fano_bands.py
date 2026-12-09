"""Decode printed Fano rows by deleting one low-range BFS level of sharing tables per period."""

import argparse
import json
from collections import Counter, defaultdict
from dataclasses import dataclass
from itertools import product
from pathlib import Path

import networkx as nx
from networkx.algorithms.planar_drawing import triangulate_embedding

from four_class_fano_cells import sharing_components, table_for
from high_load_fano_ports import PrintedSharing
from shared_fano_nae_exteriors import fails


@dataclass
class Factor:
    sites: tuple
    costs: dict

    def value(self, word):
        return self.costs[tuple(word[v] for v in self.sites)]

    def oscillation(self):
        return max(self.costs.values()) - min(self.costs.values())


def layered_bags(graph, root, *, vertex_cost=None):
    """Each face bag contains the three paths in an original shortest-path tree."""
    ok, embedding = nx.check_planarity(graph)
    if not ok:
        raise ValueError("The retained class/component incidence graph is nonplanar")
    parent = {root: None}
    if vertex_cost is None:
        depth = {root: 0}
        for v, w in nx.bfs_edges(graph, root):
            parent[w] = v
            depth[w] = depth[v]+1
    else:
        if any(vertex_cost[v] <= 0 for v in graph):
            raise ValueError("weighted root paths require positive vertex lengths")
        distance = nx.single_source_dijkstra_path_length(graph,root,weight=lambda u,v,data:vertex_cost[v])
        depth = {v:d+vertex_cost[root] for v,d in distance.items()}
        for v in graph:
            if v != root:
                parent[v] = min(u for u in graph[v] if depth[u]+vertex_cost[v]==depth[v])
    if len(graph) <= 2:
        return depth, [set(graph)], [0]
    tri, _ = triangulate_embedding(embedding)
    visited, face_at, bags = set(), {}, []
    for a, b in tri.edges():
        if (a, b) in visited:
            continue
        face = tri.traverse_face(a, b, visited)
        assert len(face) == 3
        bag = set()
        for v, w in zip(face, face[1:]+face[:1]):
            face_at[v, w] = len(bags)
            while v is not None and v not in bag:
                bag.add(v)
                v = parent[v]
        bags.append(bag)
    dual = nx.Graph()
    dual.add_nodes_from(range(len(bags)))
    for a, b in tri.edges():
        if a < b and parent[a] != b and parent[b] != a:
            dual.add_edge(face_at[a, b], face_at[b, a])
    assert nx.is_tree(dual)
    return depth, bags, list(nx.bfs_tree(dual, 0))


def eliminate(factors, order):
    """Minimize the factor sum along the supplied order and retain a backtrace."""
    factors = list(factors)
    trace = []
    peak = 0
    for v in order:
        local = [f for f in factors if v in f.sites]
        factors = [f for f in factors if v not in f.sites]
        scope = tuple(sorted({u for f in local for u in f.sites if u != v}))
        peak = max(peak, 1+len(scope))
        costs, choices = {}, {}
        for values in product((0, 1), repeat=len(scope)):
            word = dict(zip(scope, values))
            options = []
            for bit in (0, 1):
                word[v] = bit
                options.append(sum(f.value(word) for f in local))
            choices[values] = int(options[1] < options[0])
            costs[values] = options[choices[values]]
        factors.append(Factor(scope, costs))
        trace.append((v, scope, choices))
    word = {}
    for v, scope, choices in reversed(trace):
        word[v] = choices[tuple(word[u] for u in scope)]
    return sum(f.costs[()] for f in factors), word, peak


def band_minimum(tables, period):
    if period < 1:
        raise ValueError("The band period must be positive")
    graph = nx.Graph()
    for hub, f in tables.items():
        graph.add_edges_from((hub, v) for v in f.sites)
    word = {}
    removed, lower, peak = [], 0, 0
    for vertices in nx.connected_components(graph):
        root = min(v for v in vertices if v >= 0)
        depth, bags, face_order = layered_bags(graph.subgraph(vertices), root)
        colors = {h: ((depth[h]-1)//2) % period for h in vertices if h < 0}
        weights = Counter()
        for h, color in colors.items():
            weights[color] += tables[h].oscillation()
        offset = min(range(min(period, len(vertices)+1)), key=lambda c: (weights[c], c))
        cut = {h for h, c in colors.items() if c == offset}
        removed.extend(cut)
        lower += sum(min(tables[h].costs.values()) for h in cut)
        strips = defaultdict(set)
        for v in vertices-cut:
            strips[(depth[v]-(2*offset+1))//(2*period)].add(v)
        for strip in strips.values():
            # The first bag containing a site is its highest bag in the dual tree.
            # Reversing this order implements variable elimination within the bags.
            highest = {}
            for i in face_order:
                bag = bags[i] & strip
                lifted = {v for v in bag if v >= 0}
                for h in bag:
                    if h < 0:
                        lifted.update(tables[h].sites)
                for v in sorted(lifted):
                    highest.setdefault(v, i)
            retained = [tables[h] for h in strip if h < 0]
            score, bits, width = eliminate(retained, reversed(highest))
            assert set(bits) == {v for v in strip if v >= 0}
            lower += score
            peak = max(peak, width)
            word.update(bits)
    omitted_range = sum(tables[h].oscillation() for h in removed)
    loss = sum(f.value(word) for f in tables.values())
    total_range = sum(f.oscillation() for f in tables.values())
    assert lower <= loss <= lower+omitted_range and period*omitted_range <= total_range
    return word, {"retained_lower_bound": lower, "omitted_range": omitted_range,
                  "total_range": total_range, "scored_loss": loss, "peak_variables": peak,
                  "removed_components": len(removed)}


def solve(rows, period, max_arity=4):
    if max_arity < 1:
        raise ValueError("The arity cap must be positive")
    model = PrintedSharing(rows)
    factors, large_budget = {}, 0
    for i, joins in enumerate(sharing_components(model)):
        sites = tuple(sorted({v for j in joins for v in (j.u, j.v)}))
        if len(sites) > max_arity:
            large_budget += len({p for j in joins for p in (j.left, j.right)})
            continue
        costs = {tuple(int(s < 0) for s in signs): v
                 for signs, v in table_for(joins, sites).items()}
        factors[-1-i] = Factor(sites, costs)
    core, report = band_minimum(factors, period)
    word, loss = model.complete(core)
    assert sum(fails(row, word) for row in rows) == loss
    assert report["scored_loss"] <= loss <= report["scored_loss"]+large_budget
    report.update(word=word, native_loss=loss, large_component_budget=large_budget,
                  coherent_additive_bound=report["omitted_range"]+large_budget)
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rows", type=Path, required=True, help="JSON list of signed native triples")
    parser.add_argument("--period", type=int, required=True)
    parser.add_argument("--max-arity", type=int, default=4)
    args = parser.parse_args()
    print(json.dumps(solve(json.loads(args.rows.read_text()), args.period, args.max_arity)))
