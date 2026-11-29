"""Coordinate-line certificates from square corners in the simple anonymous reference graph."""

from collections import defaultdict
from itertools import combinations
from math import gcd, isqrt

from individualizing_prime_side_reference_hubs import name_intersections, order_seed_line, peeling_indices, rooted_line


def corner_stars(graph, vertex):
    adjacent = graph[vertex]
    if len(adjacent)!=8:
        return []
    corners = {u:set() for u in adjacent}
    for u,w in combinations(adjacent,2):
        if (graph[u] & graph[w])-{vertex}:
            corners[u].add(w)
            corners[w].add(u)
    parts = []
    todo = adjacent.copy()
    while todo:
        first = todo.pop()
        stack, part = [first], {first}
        while stack:
            fresh = corners[stack.pop()] & todo
            todo -= fresh
            part.update(fresh)
            stack.extend(fresh)
        parts.append(part)
    return parts if len(parts)==2 else []


def two_neighbor_closure(graph, initial):
    reached = set(initial)
    pending = list(initial)
    counts = defaultdict(int)
    while pending:
        for v in graph[pending.pop()]:
            if v in reached:
                continue
            counts[v] += 1
            if counts[v]==2:
                reached.add(v)
                pending.append(v)
    return frozenset(reached)


def corner_components(graph):
    index = {v:i for i,v in enumerate(graph)}
    def edge(u,v):
        return (u,v) if index[u]<index[v] else (v,u)
    edges = {edge(u,v) for u,part in graph.items() for v in part}
    parents = {e:e for e in edges}
    def root(e):
        while e!=parents[e]:
            parents[e] = parents[parents[e]]
            e = parents[e]
        return e
    good = set()
    for v in graph:
        parts = corner_stars(graph,v)
        if parts:
            good.add(v)
        for part in parts:
            first = edge(v,next(iter(part)))
            for w in part:
                parents[root(edge(v,w))] = root(first)
    points = defaultdict(set)
    for e in edges:
        points[root(e)].update(e)
    return list(points.values()),good


class CornerRelation:
    def __init__(self, graph):
        components,self.good = corner_components(graph)
        self.parts = {two_neighbor_closure(graph,c) for c in components}
        self.at = defaultdict(list)
        for part in self.parts:
            for u in part:
                self.at[u].append(part)

    def __getitem__(self, u):
        result = {u}
        for part in self.at[u]:
            result.update(part)
        return result


def name_with_corner_relation(graph, relation, missing_levels, seed, axis_edges, exceptions, *, compact_names=False):
    """Use side-dependent missing levels and the actual supplied graph vertices as parameters."""
    q = isqrt(len(graph))
    regular,peel,extra = peeling_indices(q,missing_levels)
    if len(graph)!=q*q or q<17 or len(regular)<2 or len(exceptions)!=len(extra):
        raise ValueError("the supplied covered levels or parameters do not fit this reference")
    axes = []
    for i in (0,1):
        first,second = seed[2*i:2*i+2]
        points = rooted_line(graph,first,axis_edges[i])
        axes.append(order_seed_line(graph,relation,first,second,q,steps=(2,3),line=points))
    h,v = axes
    if set(h)&set(v)!={h[1]} or v[1]!=h[1]:
        raise ValueError("the oriented axes must meet at index one")
    return name_intersections(graph,relation,h,v,regular,peel,1,exceptions,len(missing_levels),
                              compact_names=compact_names)


def twice_solutions(q, value):
    d = gcd(2,q)
    if value%d:
        return ()
    period = q//d
    first = (value//d)*pow(2//d,-1,period)%period
    return tuple(first+i*period for i in range(d))


def levels_with_step(q, step):
    return {t for signed in (step,-step) for bit in (0,1)
            for t in twice_solutions(q,signed-bit)}


def steps(q, t):
    return {s%q for s in (2*t,-2*t,2*t+1,-2*t-1)}-{0}


def low_degree_levels(q):
    candidates = {t for s in ({0,q//2} if q%2==0 else {0}) for t in levels_with_step(q,s)}
    candidates.update(t for a in twice_solutions(q,-1) for t in twice_solutions(q,a))
    return {t for t in candidates if len(steps(q,t))<4}


def defective_positions(q, t):
    """Numbered proof-side inventory of all unusable stars in a degree-four horizontal line."""
    if len(steps(q,t))!=4:
        raise ValueError("the line itself must have four distinct neighbors")
    bad = low_degree_levels(q)
    for h in steps(q,t):
        for other in levels_with_step(q,h)-{t}:
            v = (other-t)%q
            for x in levels_with_step(q,v):
                if v in steps(q,(x+h)%q):
                    bad.add(x)
    return bad
