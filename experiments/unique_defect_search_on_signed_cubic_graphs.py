"""Optimal success for locating a uniform unique parity defect with a hard read budget."""

from functools import cache


def incident_rows(vertices, edges):
    rows = [[] for _ in range(vertices)]
    for i, (u, v) in enumerate(edges):
        rows[u].append(i)
        rows[v].append(i)
    return tuple(tuple(row) for row in rows)


def components(vertices, edges, available):
    groups = []
    unvisited = set(vertices)
    neighbors = {u: [] for u in vertices}
    for i, (u, v) in enumerate(edges):
        if available >> i & 1:
            neighbors[u].append(v)
            neighbors[v].append(u)
    while unvisited:
        start = unvisited.pop()
        stack = [start]
        found = [start]
        while stack:
            u = stack.pop()
            for v in neighbors[u]:
                if v in unvisited:
                    unvisited.remove(v)
                    stack.append(v)
                    found.append(v)
        groups.append(tuple(sorted(found)))
    return tuple(sorted(groups))


def optimal_numerators(vertices, edges, budgets):
    """The returned integers divide by the original vertex count to give success."""
    @cache
    def best(active, free, remaining):
        if remaining == 0 or len(active) == 1:
            return 1
        maximum = 1
        for i in range(len(edges)):
            if not (free >> i & 1):
                continue
            after = free ^ (1 << i)
            parts = components(active, edges, after)
            score = 0
            for part in parts:
                subedges = sum(1 << j for j, (u, v) in enumerate(edges)
                               if after >> j & 1 and u in part and v in part)
                score += best(part, subedges, remaining-1)
            maximum = max(maximum, score)
            if maximum == len(active):
                break
        return maximum
    initial = tuple(range(vertices))
    all_edges = (1 << len(edges))-1
    return tuple(best(initial, all_edges, d) for d in budgets)


def charged_clauses(rows, charges):
    clauses = []
    for vertex, row in enumerate(rows):
        if len(row) != 3:
            raise ValueError("the clause printer expects three distinct incident edges")
        charge = charges >> vertex & 1
        for pattern in range(8):
            if pattern.bit_count() % 2 != charge:
                clauses.append(tuple(-(i+1) if pattern >> j & 1 else i+1 for j,i in enumerate(row)))
    return clauses
