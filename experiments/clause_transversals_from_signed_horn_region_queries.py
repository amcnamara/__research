"""Rank and reconstruct disjoint clause nominations using independence tests on actual Horn tables."""

from collections import Counter, defaultdict, deque
from functools import cache

import networkx as nx

from fork_trees_for_signed_horn_matching_regions import EXACT_ONE
from pinning_sparse_exceptions_in_signed_ternary_edge_constraints import is_exchange
from projecting_signed_horn_regions_to_matching_constraints import HornRegion
from ternary_edge_factors_from_signed_sat_clauses import cube_frame


def maximum_transversal(colors, independent, weights=None):
    """Greedily add colors by saved cost using shortest matroid exchanges."""
    selected = {}
    paths = []
    if not independent(frozenset()):
        raise ValueError("the empty nomination pattern is infeasible")
    if weights is None:
        weights = [1]*len(colors)
    if len(weights) != len(colors) or any(w <= 0 for w in weights):
        raise ValueError("each nomination must have a positive missing-clause cost")
    for root in sorted(range(len(colors)), key=weights.__getitem__, reverse=True):
        initial = frozenset(selected.values())
        parent = {root: None}
        todo = deque([root])
        end = None
        while todo and end is None:
            i = todo.popleft()
            for e in colors[i]:
                if e in initial:
                    continue
                enlarged = initial | {e}
                if independent(enlarged):
                    end = (i, e)
                    break
                for j, previous in selected.items():
                    if j not in parent and independent(enlarged-{previous}):
                        parent[j] = (i, e)
                        todo.append(j)
        if end is None:
            continue
        proposed = dict(selected)
        chain = []
        while end is not None:
            i, e = end
            proposed[i] = e
            chain.append(e)
            end = parent[i]
        if not independent(frozenset(proposed.values())):
            continue
        if len(proposed) != len(selected)+1:
            raise ArithmeticError("the shortest path did not introduce exactly one new color")
        selected = proposed
        paths.append(tuple(reversed(chain)))
    return selected, paths


class NominationRegions:
    def __init__(self, tables, *, rows=None):
        self.tables = tables
        self.colors = []
        self.center = {}
        self.weights = []
        multiplicities = None if rows is None else Counter(tuple(sorted(r, key=abs)) for r in rows)
        inside = {}
        for scope, mask in sorted(tables.items()):
            if not mask:
                raise ValueError("an empty local table is infeasible")
            if not is_exchange(mask):
                inside[scope] = mask
                continue
            shifts = [g for g in range(8) if cube_frame(EXACT_ONE, g) == mask]
            if len(shifts) != 1 or self.center.keys() & set(scope):
                raise ValueError("the outside tables must be disjoint signed exact-one clauses")
            self.center.update({v: shifts[0] >> j & 1 for j, v in enumerate(scope)})
            self.colors.append(scope)
            excluded = tuple(-v if self.center[v] else v for v in sorted(scope))
            self.weights.append(1 if multiplicities is None else multiplicities[excluded])
        uses = defaultdict(list)
        graph = nx.Graph()
        graph.add_nodes_from(inside)
        for s in tables:
            for v in s:
                uses[v].append(s)
        if any(len(near) > 2 for near in uses.values()):
            raise ValueError("each work site may belong to at most two different tables")
        for near in uses.values():
            if len(near) == 2 and all(s in inside for s in near):
                graph.add_edge(*near)
        self.regions = []
        for part in nx.connected_components(graph):
            region = HornRegion({s: inside[s] for s in sorted(part)})
            ports = sorted(self.center.keys() & region.index.keys())
            self.regions.append((ports, region))

    def pins(self, ports, chosen):
        return {v: self.center[v] ^ (v in chosen) for v in ports}

    def independent(self, chosen):
        chosen = frozenset(chosen)
        if not chosen <= self.center.keys():
            raise ValueError("an independence query selected an unknown nomination site")
        return all(region.bits(self.pins(ports, chosen)) is not None for ports, region in self.regions)

    def fit(self):
        query = cache(self.independent)
        selected, paths = maximum_transversal(self.colors, query, self.weights)
        chosen = frozenset(selected.values())
        word = self.pins(self.center, chosen)
        for ports, region in self.regions:
            inside = region.solve(self.pins(ports, chosen))
            if inside is None:
                raise ArithmeticError("the chosen exact port pattern lost its interior word")
            word.update(inside)
        missing = sum(w for i, w in enumerate(self.weights) if i not in selected)
        failed = sum(not (m >> sum(word[v] << j for j, v in enumerate(s)) & 1) for s, m in self.tables.items())
        if failed != len(self.colors)-len(selected):
            raise ArithmeticError("the full work-table loss differs from the number of missing colors")
        return word, missing, paths, query.cache_info().misses
