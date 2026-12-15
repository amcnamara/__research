"""Exploit bounded numbers of missing matching trits between horizontal bridges."""

from itertools import product

import networkx as nx
from reading_separate_ternary_choices_across_multiple_strips import reset
from reading_two_sections_of_one_ternary_strip_together import packet
from retaining_a_matching_of_requested_ternary_colours import (
    pairs,
    step,
    trits,
)
from retaining_a_matching_of_requested_ternary_colours import read as acquire


def structure(Q, s, known, cuts):
    # The long pair entering column j is edge j of the ring.
    # An unknown matching wire also gives one edge. Preserve multiplicities.
    L = len(Q)
    graph = nx.MultiGraph()
    graph.add_nodes_from(range(L))
    for j, e in enumerate(Q):
        if j not in cuts:
            graph.add_edge((j - 1) % L, j)
        if e not in known:
            graph.add_edge(j, (j + s) % L)
    bridges = {frozenset(a) for a in nx.bridges(graph)}
    B = [
        j for j in range(L) if j not in cuts and frozenset(((j - 1) % L, j)) in bridges
    ]
    for j in B:
        graph.remove_edge((j - 1) % L, j)
    components = list(nx.connected_components(graph))
    at = {j: k for k, V in enumerate(components) for j in V}
    adj = [{} for _ in components]
    for j in B:
        a, b = at[(j - 1) % L], at[j]
        assert a != b and b not in adj[a]
        adj[a][b] = adj[b][a] = j
    segments = [[] for _ in components]
    ends = sorted(set(cuts) | set(B))
    for h, j in enumerate(ends):
        end = ends[h + 1] if h + 1 < len(ends) else L + ends[0]
        segments[at[j]].append([t % L for t in range(j, end)])
    return B, adj, segments


def trial(U, k, d, P, given, fixed, log, cap):
    cols, Q, s = P
    n, L = len(U), len(Q)
    W = [(U[x][1], U[(x + k) % n][1]) for x in cols]

    def row(j, A):
        i = cols[j]
        p = Q[j - s]
        return (
            d[U[i - k - 1][1]],
            d[U[i - 1][1]],
            d[U[i][0]],
            (A[p] + d[p]) % 3,
            A[Q[j]],
        )

    cuts = {}
    ops = [
        row(j, given) if Q[j] in given and Q[j - s] in given else None for j in range(L)
    ]
    for j in range(L):
        group = tuple(ops[(j + t) % L] for t in range(4))
        if None in group:
            continue
        R = reset(group)
        if not R:
            return False
        if len(R) == 1:
            a, b = next(iter(R))
            for h, v in ((j, a), ((j + 4) % L, b)):
                if cuts.setdefault(h, (v,)) != (v,):
                    return False
    if not cuts:
        return
    B, adj, V = structure(Q, s, given, cuts)
    holes = [[Q[j] for arc in C for j in arc if Q[j] not in given] for C in V]
    width = max(map(len, holes))
    log.append(("bridges", L, len(cuts), len(B), len(V), sum(map(len, holes)), width))
    if width > cap:
        return

    def place(arc, Qfixed, domains):
        live = domains[arc[0]]
        back = []
        for j in arc:
            a, b = W[j]
            T = step(*row(j, Qfixed))
            parents = {}
            for r in live:
                for (x, y), v in T[r]:
                    if (a in fixed and fixed[a] != x) or (b in fixed and fixed[b] != y):
                        continue
                    parents.setdefault((x, y), (r, v))
            if not parents:
                return
            back.append(parents)
            live = parents
        end = (arc[-1] + 1) % L
        p = next((v for v in domains[end] if v in live), None)
        if p is None:
            return
        y = {}
        boundary = {end: p}
        for j, T in zip(reversed(arc), reversed(back)):
            a, b = W[j]
            y[a], y[b] = p
            p, y[U[cols[j]][0]] = T[p]
        boundary[arc[0]] = p
        return y, boundary

    # A subtree reports feasible ordered pairs on the horizontal bridge to its parent.
    seen = set()
    solution = given.copy()
    for root in range(len(V)):
        if root in seen:
            continue
        order = [root]
        parent = {root: None}
        for i in order:
            seen.add(i)
            for t in adj[i]:
                if t != parent[i]:
                    parent[t] = i
                    order.append(t)
        records = {}
        for i in reversed(order):
            upward = adj[i].get(parent[i])
            domains = {
                e: tuple(records[t]) for t, e in adj[i].items() if t != parent[i]
            }
            for arc in V[i]:
                for j in (arc[0], (arc[-1] + 1) % L):
                    if j in cuts:
                        domains[j] = cuts[j]
            R = {}
            for state in pairs if upward is not None else (None,):
                if upward is not None:
                    domains[upward] = (state,)
                for word in product(trits, repeat=len(holes[i])):
                    own = dict(zip(holes[i], word))
                    for arc in V[i]:
                        for j in arc:
                            for a in (Q[j], Q[j - s]):
                                if a in given:
                                    own[a] = given[a]
                    meet = {}
                    for arc in V[i]:
                        r = place(arc, own, domains)
                        if r is None:
                            break
                        y, boundary = r
                        own.update(y)
                        meet.update(boundary)
                    else:
                        R[state] = own, meet
                        break
            if not R:
                return False
            records[i] = R
        chosen = {root: None}
        for i in order:
            own, meet = records[i][chosen[i]]
            solution.update(own)
            for t, e in adj[i].items():
                if t != parent[i]:
                    chosen[t] = meet[e]
    assert len(solution) == 2 * n and all(solution[k] == v for k, v in fixed.items())
    return solution


def solve(U, k, d, g, h, S, fixed, log, cap=5):
    short = {a for a, _b in U}
    A = {e: y for e, y in fixed.items() if e in short}
    P = packet(U, k, g, h, A)
    if P is None:
        return
    lost = False
    for r in trits:
        t = (-S - r) % 3
        if A.get(g, r) != r or A.get(h, t) != t:
            continue
        answer = trial(U, k, d, P, A | {g: r, h: t}, fixed, log, cap)
        if answer is None:
            lost = True
        elif answer:
            return answer
    return None if lost else False


def read(C, J, log=None, cap=5):
    return acquire(C, J, log, cap, backend=solve)
