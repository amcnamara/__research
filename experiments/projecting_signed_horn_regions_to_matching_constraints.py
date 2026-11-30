"""Eliminate signed Horn regions with matching constraints on their visible sites."""

from collections import defaultdict
from functools import cache
from itertools import combinations, product

import networkx as nx

from joint_projection_clause_forest import binary_word, horn_word, minimal_clauses
from pinning_sparse_exceptions_in_signed_ternary_edge_constraints import is_exchange
from ternary_edge_factors_from_signed_sat_clauses import table_word


@cache
def prime_rows(mask):
    allowed = [tuple(x >> j & 1 for j in range(3)) for x in range(8) if mask >> x & 1]
    return minimal_clauses((1, 2, 3), allowed)


class HornRegion:
    def __init__(self, tables, forced=()):
        self.sites = sorted({v for s in tables for v in s})
        self.index = {v: j+1 for j, v in enumerate(self.sites)}
        rows = []
        for scope, mask in tables.items():
            for pattern in prime_rows(mask):
                rows.append(tuple(self.index[scope[abs(lit)-1]]*(1 if lit > 0 else -1) for lit in pattern))
        rows.extend((self.index[v],) for v in forced)
        pairs = [p for row in rows for p in combinations(row, 2)]
        self.gauge = binary_word(len(self.sites), pairs)
        if self.gauge is None:
            raise ValueError("the region has no common semantic Horn renaming")
        self.rows = [tuple(-lit if self.gauge[abs(lit)-1] else lit for lit in row) for row in rows]
        self.binary = all(len(row) <= 2 for row in self.rows)

    def bits(self, pins):
        units = [(self.index[v] if bit ^ self.gauge[self.index[v]-1] else -self.index[v],)
                 for v, bit in pins.items()]
        return horn_word(len(self.sites), self.rows+units)

    def solve(self, pins):
        bits = self.bits(pins)
        if bits is None:
            return None
        return {v: bits[j] ^ self.gauge[j] for j, v in enumerate(self.sites)}


def one_ball(region, ports, sample):
    """Infer the center from one star of the cube, then exclude every two-deviation extension."""
    word = {v: sample[v] for v in ports}
    neighbors = [v for v in ports if region.bits(word | {v: 1-word[v]}) is not None]
    if len(neighbors) == len(ports):
        center = word
    elif len(neighbors) == 1:
        flip, = neighbors
        center = word | {flip: 1-word[flip]}
        if any(region.bits(center | {v: 1-center[v]}) is None for v in ports):
            raise ValueError("a boundary singleton is missing")
    else:
        raise ValueError("the feasible boundary is not a full radius-one ball")
    for a, b in combinations(ports, 2):
        if region.bits({a: 1-center[a], b: 1-center[b]}) is not None:
            raise ValueError("two proposed matching deviations coexist")
    return [center]


def binary_cliques(region, ports):
    """Project a binary relation exactly by its unary and pair supports."""
    graph = nx.Graph()
    graph.add_nodes_from(ports)
    center = {}
    for a, b in combinations(ports, 2):
        for av, bv in product(range(2), repeat=2):
            if region.bits({a: av, b: bv}) is not None:
                continue
            for v, bit in ((a, av), (b, bv)):
                if center.setdefault(v, 1-bit) != 1-bit:
                    raise ValueError("forbidden pairs require opposite port gauges")
            graph.add_edge(a, b)
    cliques = []
    for group in nx.connected_components(graph):
        if sum(graph.degree(v) for v in group) != len(group)*(len(group)-1):
            raise ValueError("the boundary conflict graph has an induced three-vertex path")
        cliques.append({v: center.get(v, 0) for v in sorted(group)})
    return cliques


class ReducedTables:
    def __init__(self, ordinary, variables):
        self.tables = dict(ordinary)
        self.last = max(variables)

    def fresh(self):
        self.last += 1
        return self.last

    def small(self, ports, mask):
        if not ports:
            return
        # Separate copies keep distinct effective relations on identical port sets distinct.
        local = []
        for v in ports:
            h, dummy = self.fresh(), self.fresh()
            self.tables[(v, h, dummy)] = 153   # First and second bits equal.
            local.append(h)
        width = len(local)
        local.extend(self.fresh() for _ in range(3-width))
        lifted = sum(1 << x for x in range(8) if mask >> (x % (1 << width)) & 1)
        if not is_exchange(lifted):
            raise ValueError("the small projected relation fails symmetric exchange")
        self.tables[tuple(local)] = lifted

    def capacity_one(self, center):
        # State after equals state before plus the current Boolean deviation, with capacity one.
        before = self.fresh()
        for i, (v, bit) in enumerate(sorted(center.items())):
            after = self.fresh()
            self.tables[(before, v, after)] = sum(1 << x for x in range(8)
                if (i or not (x & 1)) and (x >> 2) == (x & 1)+(((x >> 1) & 1) ^ bit))
            before = after


def regional_edge_word(tables, forced=()):
    """On the recognized family return a full exact word, or None when infeasible."""
    ends = defaultdict(list)
    for s in tables:
        for v in s:
            ends[v].append(s)
    if any(len(near) > 2 for near in ends.values()):
        raise ValueError("the region construction requires at most two scopes per site")
    if not tables or 0 in tables.values():
        return {} if not tables else None
    forced = set(forced)
    if not forced <= ends.keys():
        raise ValueError("a mandatory pin has no incident scope")
    bad = {s for s, mask in tables.items() if not is_exchange(mask)}
    graph = nx.Graph()
    graph.add_nodes_from(sorted(bad))
    for near in ends.values():
        if len(near) == 2 and all(s in bad for s in near):
            graph.add_edge(*near)
    ordinary = {s: mask for s, mask in tables.items() if s not in bad}
    for s in ordinary:
        high = sum(1 << i for i, v in enumerate(s) if v in forced)
        ordinary[s] &= sum(1 << x for x in range(8) if x & high == high)
    reduced = ReducedTables(ordinary, ends)
    restore = []
    for group in nx.connected_components(graph):
        sites = {v for s in group for v in s}
        ports = sorted(v for v in sites if any(s not in group for s in ends[v]))
        region = HornRegion({s: tables[s] for s in sorted(group)}, forced & sites)
        sample = region.solve({})
        if sample is None:
            return None
        moving = []
        for v in ports:
            if region.bits({v: 1-sample[v]}) is None:
                reduced.small([v], 1 << sample[v])
            else:
                moving.append(v)
        if len(moving) <= 3:
            mask = sum(1 << x for x in range(1 << len(moving))
                       if region.bits({v: x >> j & 1 for j, v in enumerate(moving)}) is not None)
            reduced.small(moving, mask)
        else:
            groups = binary_cliques(region, moving) if region.binary else one_ball(region, moving, sample)
            for center in groups:
                reduced.capacity_one(center)
        restore.append((ports, region))
    exterior = table_word(reduced.tables)
    if exterior is None:
        return None
    word = {v: exterior[v] for v in ends if v in exterior}
    for ports, region in restore:
        inside = region.solve({v: exterior[v] for v in ports})
        if inside is None:
            raise ArithmeticError("a selected matching boundary did not extend to its Horn region")
        word.update(inside)
    if any(not (mask >> sum(word[v] << j for j, v in enumerate(s)) & 1) for s, mask in tables.items()):
        raise ArithmeticError("the restored region word violates a signed work table")
    return word
