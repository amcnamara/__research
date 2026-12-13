"""Find partial token lists, align them on overlaps and verify two capacities.

The input is a table dictionary in the original numbered coordinates and
one positive label per putative site. Neither signs nor tokens are passed.
"""
from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction

from numbered_token_components_across_distinct_demand_sites import (
    EmptyTable, implications_and_sums, literals, reachable, reduce_tables, scopes,
)


@dataclass(frozen=True)
class Bound:
    support: tuple
    rows: tuple
    length: int

    @property
    def bounds(self):
        return len(self.rows[1]), len(self.support)-len(self.rows[0])

    def directions(self, sign):
        cols = [[] for _ in self.support]
        for token in self.rows[sign]:
            for i, u in token:
                cols[i].append(u)
        for (site, want), group in zip(self.support, cols):
            vector = {site: 1} if want == sign else {-1: 1, site: -1}
            for u in group:
                vector[u] = -1
            yield vector

    @property
    def errors(self):
        return tuple(Fraction(sum(map(len, self.directions(s))), 2*(self.length+1)**2)
                     for s in (1, 0))


def lists_and_constraints(arcs, active, equations):
    """Recover unpolarized rows from distinct-site conflicts only."""
    adj = defaultdict(set)
    to = defaultdict(set)
    for u, role in active.items():
        for y in reachable(arcs, 2*u+1):
            v = y//2
            if v not in active:
                continue
            if y % 2:
                if active[v] == role:
                    to[u].add(v)
            elif active[v][1] != role[1]:
                adj[u].add(v)
                adj[v].add(u)
    seen, rows = set(), []
    for u in sorted(adj):
        if u in seen:
            continue
        part = reachable(adj, u)
        seen |= part
        blocks = defaultdict(list)
        for v in part:
            blocks[active[v][1]].append(v)
        row = []
        for i, group in sorted(blocks.items()):
            available = set(group)
            for v in group:
                available.intersection_update(to[v])
            if not available:
                return ()
            x = min(available)
            for v in group:
                if x != v and v in to[x]:
                    equations.add({x: 1, v: -1})
            row.append((i, x))
        rows.append(tuple(row))
    return tuple(rows)


def align(n, rows):
    """Each row lists (site number, required bit). Return signed islands."""
    graph = defaultdict(set)
    for row in rows:
        a, b = row[0]
        for i, v in row[1:]:
            graph[a].add((i, b ^ v))
            graph[i].add((a, b ^ v))
    seen, groups = {}, []
    for i in range(n):
        if i in seen:
            continue
        seen[i] = 1
        queue = [i]
        for j in queue:
            for h, d in graph[j]:
                if h not in seen:
                    seen[h] = seen[j] ^ d
                    queue.append(h)
                elif seen[h] != seen[j] ^ d:
                    return ()
        groups.append(tuple((j, seen[j]) for j in sorted(queue)))
    return tuple(groups)


def recover(tables, ids, L, stats=None, *, row_finder=lists_and_constraints):
    ids = tuple(ids)
    n = len(ids)
    if n < 2 or len(set(ids)) != n or min(ids) < 0 or max(ids) >= L:
        return None
    stats = {} if stats is None else stats
    try:
        g, _ = reduce_tables(tables)
        arcs, eq = implications_and_sums(g)
        active = scopes(arcs, g, literals(ids))
        rows = row_finder(arcs, active, eq)
    except EmptyTable:
        return None
    if not rows:
        return None
    signs = align(n, [tuple((i, active[u][0]) for i, u in row) for row in rows])
    stats.update(rows=len(rows), islands=tuple(map(len, signs)),
                 widths=tuple(sorted(set(map(len, rows)))))
    if len(signs) != 1:
        return None
    polarity = dict(signs[0])
    support = tuple((x, polarity[i]) for i, x in enumerate(ids))
    taken = set(ids)
    by_side = [[], []]
    columns = defaultdict(list)
    for row in rows:
        if not eq.unit(u for i, u in row):
            stats['failure'] = 'unit total'
            return None
        i, u = row[0]
        sign = int(active[u][0] == polarity[i])
        for j, v in row:
            if v in taken or not 0 <= v < L or active[v] != (polarity[j] ^ (1-sign), j):
                return None
            taken.add(v)
            columns[sign, j].append(v)
        by_side[sign].append(row)
    if not all(by_side) or len(rows) > n:
        return None
    for group in columns.values():
        for r, v in enumerate(group):
            out = reachable(arcs, 2*v+1)
            if any(2*w not in out for w in group[r+1:]):
                stats['failure'] = 'column exclusion'
                return None
    answer = Bound(support, tuple(map(tuple, by_side)), L)
    return answer if max(answer.errors) < 1 else None
