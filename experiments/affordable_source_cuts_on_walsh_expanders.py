"""Signed five-row sources, transversal minors, and a cold count on the explicit family."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product

import networkx as nx

from budgeted_cuts_on_euler_clause_orders import certified_visits
from planar_counts_at_five_row_junctions import native_weights


PER_EDGE = 2048


def edges_of(graph):
    if graph.is_multigraph():
        raise ValueError("use a simple base expander")
    certified_visits(graph)
    return tuple(sorted(tuple(sorted(edge)) for edge in graph.edges()))


def edge_clauses(n, edge, u, v, frustrated):
    for left, right, pick in product(range(32), range(32), range(2)):
        i, a = divmod(left, 2)
        j, b = divmod(right, 2)
        frame = (b, pick, a ^ (int(frustrated)*((i & j).bit_count() % 2)))
        sites = (32*u+left+1, 32*v+right+1, 32*n+2*edge+pick+1)
        yield tuple(-site if flip else site for site, flip in zip(sites, frame))


def source_rows(graph, frustrated):
    edges = edges_of(graph)
    return tuple(row for e, (u, v) in enumerate(edges)
                 for row in edge_clauses(len(graph), e, u, v, frustrated))


def bent_bit(i):
    return ((i & (i >> 1)) & 5).bit_count() % 2


def extremal_word(n, edge_count, frustrated):
    core = [a ^ (int(frustrated)*bent_bit(i))
            for _ in range(n) for i in range(16) for a in range(2)]
    return tuple(core + [c ^ 1 for _ in range(edge_count) for c in range(2)])


def negative_rectangle(clauses):
    """Classify a member of the displayed family after site relabeling, gauging and row shuffles."""
    degrees = Counter(abs(v) for row in clauses for v in row)
    port = max(degrees, key=degrees.get)
    if degrees[port] != 1024:
        raise ValueError("an edge port must belong to 1024 source clauses")
    slice_graph = nx.Graph()
    for row in clauses:
        if not any(abs(v) == port for v in row):
            continue
        other = [abs(v) for v in row if abs(v) != port]
        slice_graph.add_edge(*other, phase=(-1)**sum(v < 0 for v in row))
    left, right = nx.bipartite.sets(slice_graph)
    if len(left) != 32 or len(right) != 32 or slice_graph.number_of_edges() != 1024:
        raise ValueError("the port slice must be a complete 32-by-32 table")
    a, b = min(left), min(right)
    return any(slice_graph[i][j]["phase"]*slice_graph[a][j]["phase"]
               *slice_graph[i][b]["phase"]*slice_graph[a][b]["phase"] < 0
               for i in left for j in right)


def representatives(edges, deleted):
    """Find one surviving subdivision of the base with at most |deleted|/2048 absent edges."""
    deleted = set(deleted)
    if any(type(i) is not int or i < 0 or i >= len(edges)*PER_EDGE for i in deleted):
        raise ValueError("invalid source clause index in the supplied cut")
    absent = [set() for _ in edges]
    for i in deleted:
        e, local = divmod(i, PER_EDGE)
        a, rest = divmod(local, 64)
        b, c = divmod(rest, 2)
        absent[e].add((a, b, c))
    incident = defaultdict(list)
    for e, (u, v) in enumerate(edges):
        incident[u].append((e, 0, v))
        incident[v].append((e, 1, u))
    core = {}
    for u in sorted(incident):
        # Conditional expected erased-edge counts in units of 1/64, leaving each tail coin fair.
        price = [0]*32
        for e, slot, v in incident[u]:
            for a, b, _ in absent[e]:
                choice, other = (a, b) if slot == 0 else (b, a)
                if v not in core:
                    price[choice] += 1
                elif other == core[v]:
                    price[choice] += 32
        core[u] = min(range(32), key=price.__getitem__)
    kept = {}
    for e, (u, v) in enumerate(edges):
        a, b = core[u], core[v]
        for c in (0, 1):
            if (a, b, c) not in absent[e]:
                kept[e] = e*PER_EDGE + 64*a + 2*b + c
                break
    assert (len(edges)-len(kept))*PER_EDGE <= len(deleted)
    return core, kept


def certified_log_from_minimum(s, q, minimum, decorated=False):
    """For the two promised frames, bound the native log using the priced extremal source."""
    if s % 4 or not 0 <= minimum <= s//4:
        raise ValueError("the word must have a valid source truth profile")
    h, den = native_weights(decorated)
    counts = (minimum, 3*s//4-3*minimum, 3*minimum, s//4-minimum)
    lower = F(s+1)
    for w, count in zip(h, counts):
        value = F(w, den)**256
        log_floor = value.numerator.bit_length()-value.denominator.bit_length()
        if value < F(2)**log_floor:
            log_floor -= 1
        lower += F(count*log_floor, 256)
    return lower, lower+q+F(s, 256)
