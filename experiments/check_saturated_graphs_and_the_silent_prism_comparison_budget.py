"""Literal slot checks, true subset counts and hostile comparison histories."""
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations, permutations, product
from math import prod
from types import SimpleNamespace

import networkx as nx

from charging_a_uniform_independent_set_count_to_one_silent_prism_rotation import (
    Probe, odds_tree, partition as prior,
)
from independent_sets_on_paired_rotation_contacts import PairedRotations
from named_prism_samples_from_two_nominated_rotations import capped_silent_probability
from outdegree_two_conflicts_on_reciprocal_prism_cells import (
    compile_contacts, contacts, exchange, orientation,
)
from probing_only_proper_induced_graphs_at_the_silent_prism_rotation import (
    BIAS, CENTER, QuarterProbe, boost, mark_pair, open_neighborhoods,
    partition_from_roots, threshold_count, threshold_tree,
)


def signed_sources():
    g = nx.DiGraph([(i, (i+j) % 5) for i in range(5) for j in (1, 2)])
    h = g.copy()
    h.remove_edge(0, 1)
    h.add_edges_from([(0, 5), (5, 1), (5, 2)])
    return g, h


@cache
def literal(names, edges):
    return tuple(frozenset(s) for k in range(len(names)+1)
                 for s in combinations(names, k)
                 if all(i not in s or j not in s for i, j in edges))


def words(g):
    return literal(tuple(sorted(g)), tuple(sorted(tuple(sorted(e)) for e in g.edges)))


def marginal(g, v):
    sets = words(g)
    return F(sum(v in w for w in sets), len(sets))


def openings(g):
    """Start from each directed simple cycle and also its reverse orientation."""
    queries = 0
    cases = set()
    for k in range(3, len(g)+1):
        for path in permutations(g, k):
            tour = list(zip(path, path[1:]+path[:1]))
            if not all(g.has_edge(*e) for e in tour):
                continue
            for cycle in (tour, [(b, a) for a, b in reversed(tour)]):
                h = g.copy()
                h.remove_edges_from(tour)
                h.add_edges_from(cycle[1:])
                u, v = cycle[0]
                r = h.copy()
                r.remove_edges_from(cycle[1:])
                r.add_edges_from((b, a) for a, b in cycle[1:])
                for opened, root in ((h, u), (r, v)):
                    assert all(d == 2-(i == root) for i, d in opened.out_degree)
                assert words(h) == words(r)
                a, b = marginal(h, u), marginal(r, v)
                joint = F(sum({u, v} <= w for w in words(h)), len(words(h)))
                r.remove_node(u)
                assert r.out_degree(v) <= 1
                c = marginal(r, v)
                assert b-(1-a)*c == joint == 1-F(len(words(g)), len(words(h)))
                assert 0 <= joint <= F(1, 4)
                # A second calculation using occupation conditional on u.
                den = len(words(r))
                r.remove_nodes_from(set(h.predecessors(u)) | set(h.successors(u)))
                assert v in r and r.out_degree(v) <= 1
                d = marginal(r, v)
                assert a*d == joint
                assert 1+a*(1-d)/(1-a) == F(len(words(g)), den)
                queries += 1
                cases.add((a, b, c, d, joint))
    return queries, len(cases)


def exact_schedule(g, detail=False):
    """Check all actual induced arcs, including a path ending at a prior deletion."""
    remaining = g.copy()
    factors, seen = [], set()
    for a, queries in open_neighborhoods(g):
        n = len(words(remaining))
        remaining.remove_node(a)
        vacancies = []
        for sub, root in queries:
            assert a not in sub and root not in seen and root in sub
            assert sub.out_degree(root) <= 1 and len(sub) < len(g)
            assert all(d <= 2 for _, d in sub.out_degree)
            assert set(sub) == nx.node_connected_component(remaining.to_undirected(), root)
            assert set(map(frozenset, sub.edges)) == set(map(frozenset, g.subgraph(sub).edges))
            z = len(words(remaining))
            remaining.remove_node(root)
            v = F(len(words(remaining)), z)
            assert 1-marginal(sub, root) == v
            vacancies.append(v)
            if detail:
                print('Anchor, neighbor, vacancy, reversed arcs', a, root, v,
                      sorted(set(sub.edges) - set(g.edges)))
            seen.add(root)
        factor = 1 + 1/prod(vacancies, start=F(1))
        assert n == len(words(remaining))*factor
        factors.append(factor)
    assert not remaining and len(seen) == len(g)-len(factors)
    assert prod(factors) == partition_from_roots(g, marginal) == len(words(g))


def adverse(g, epsilon):
    """Propagate ALL consistent comparison answers, including inside the gray band."""
    tau = epsilon/(8*max(1, len(g)-1))
    counts = Counter()
    bounds = [F(1), F(1)]
    for _, neighbors in open_neighborhoods(g):
        low_vac = high_vac = F(1)
        for sub, root in neighbors:
            p = marginal(sub, root)
            states = [(F(0), F(1, 2))]
            while states[0][1]-states[0][0] > tau:
                nxt = []
                for a, b in states:
                    z = (a+b)/2
                    counts[abs(p-z) < tau] += 1
                    if p < z+tau:
                        nxt.append((a, z))
                    if p > z-tau:
                        nxt.append((z, b))
                states = nxt
            all_p = [(a+b)/2 for a, b in states]
            assert all(abs(s-p) <= 3*tau/2 for s in all_p)
            low_vac *= 1-max(all_p)
            high_vac *= 1-min(all_p)
        bounds[0] *= 1+1/high_vac
        bounds[1] *= 1+1/low_vac
    target = len(words(g))
    assert (1-epsilon)*target <= bounds[0] <= bounds[1] <= (1+epsilon)*target
    for alt in (False, True):
        def compare(probe):
            p = marginal(probe.graph, probe.root)
            return p > probe.pivot if abs(p-probe.pivot) >= probe.slack else alt
        assert threshold_count(g, epsilon, compare) in bounds
        assert abs(prior(g, epsilon, F(1, 36), compare, 4)-target) <= epsilon*target
    return counts


def endpoint_controls():
    # A spare slot touches a self-forced dummy. Count every independent set
    # and each polarity directly after recovering the exchanged triples.
    checks = 0
    for leaves in range(1, 6):
        g = nx.DiGraph([(i, 0) for i in range(1, leaves+1)])
        for joined in (False, True):
            h = g.copy()
            if joined:
                h.add_edge(0, -1)
                h.add_edges_from((i, -1) for i in range(1, leaves+1))
            link = (0, -1) if joined else (1, 0)
            wire, arcs = contacts(h, link)
            triples = exchange(wire, [(1, 1, 2)]*len(arcs))
            dummy = next(v for _, v in arcs if v not in h)
            for u, v in ((0, -1), (0, dummy), (dummy, dummy)) if joined else (
                    (0, dummy), (dummy, dummy)):
                idx = arcs.index((u, v))
                c = PairedRotations(triples, 9*idx)
                assert not c.arity
                live = len(set((u, v)) & set(h))
                sets = words(c.graph)
                expected = F(sum(c.marked(w) for w in sets), len(sets))
                assert expected == F(sum({u, v}.isdisjoint(w) for w in words(h)), len(sets))
                cap = leaves if live == 2 else leaves+int(joined)
                for flip in (0, 1):
                    m = SimpleNamespace(triples=triples, marker=9*idx, inverted=flip,
                                        law=SimpleNamespace(q=F(1, 1 << 100)),
                                        fiber=SimpleNamespace(logical_count=1))
                    ans = capped_silent_probability(m, cap)
                    assert abs((1-ans if flip else ans)-expected) <= F(2**cap-1, 3*(2**cap+2))
                    checks += 1
    print('Pinned and common-neighbor controls', checks)


def tree_ratio(tree):
    """Delete successive leaves. Unnormalized (vacant, occupied) counts."""
    g = tree.to_undirected()
    assert nx.is_tree(g)
    w = {v: (1, 1) for v in g}
    for v in reversed(list(nx.dfs_preorder_nodes(g, 0))):
        if v:
            u, = g[v]
            a, b = w[u]
            c, d = w[v]
            w[u] = a*(c+d), b*c
            g.remove_node(v)
    return F(w[0][1], w[0][0])


def slope(x):
    odds = BIAS*(1-x)**73
    return odds/(1+odds)


def evaluate_bound():
    tau = F(1, 640)
    for z in range(513):
        target = 1/(23*(1-F(z, 1024)))
        assert abs(tree_ratio(threshold_tree(F(z, 1024), tau))-target) <= tau/256
    assert tree_ratio(odds_tree(BIAS)) == BIAS and slope(CENTER) == CENTER
    lo, hi = CENTER-F(1, 10000), CENTER+F(1, 10000)
    assert 73*BIAS*(1-hi)**72 > 3*(1+BIAS*(1-lo)**73)**2
    grid = 10**8
    for _ in range(8):
        lo, hi = F(-(-grid*slope(hi)//1), grid), F(grid*slope(lo)//1, grid)
    assert lo <= F(1, 10**7) and hi >= F(49, 100)
    for x, direction in ((lo, 1), (hi, -1)):
        t = (1+(1-x)**12)**4
        silent = t/(t+2)
        assert direction*(silent-F(11, 18)) > F(1, 4)+F(1, 1000)+F(1, 50)
    print('Terminal bounds', lo, hi)


def check_contacts(g, edge):
    assert nx.is_weakly_connected(g)
    assert all(d <= 2 for _, d in g.out_degree)
    wires, arcs = contacts(g, edge)
    triples = exchange(wires, [(1, 1, 2)]*len(arcs))
    c = PairedRotations(triples, 0)
    mapping = {}
    for (a, b), (x, y) in zip(arcs, c.arcs, strict=True):
        for k, j in ((a, x), (b, y)):
            if k in g:
                assert mapping.setdefault(k, j) == j
            else:
                assert j in c.loops
    assert len(set(mapping.values())) == len(g) == len(c.graph)
    assert set(map(frozenset, c.graph.edges)) == {
        frozenset((mapping[a], mapping[b])) for a, b in g.edges}
    assert not c.arity and len(arcs) == 2*len(g)+2
    for w in (set(), {mapping[edge[0]]}):
        assert c.read(c.lift(w)) == w and c.marked(w) == int(not w)
    print('Materialized graph, edges, cells, literal triples',
          len(g), len(g.edges), len(arcs), len(triples))


def sizes(example):
    g, v = next(open_neighborhoods(example))[1][0]
    q = QuarterProbe(g, v, F(1, 4), F(1, 640))
    old = Probe(g, v, q.pivot, q.slack, F(1, 36), 4)
    assert q.size() == 30759540605131596612010 and q.depth() == 10
    print('Unexpanded vertices, prior and shorter probe', old.size(), q.size())
    for probe in (old, q):
        try:
            probe.expand(cap=10**6)
        except ValueError:
            pass
        else:
            raise AssertionError('diagnostic cap ignored')
    layer = boost(q.initial())
    assert len(layer) == 5431
    check_contacts(layer, next(iter(layer.edges)))
    for k in (0, 24):
        pair = mark_pair(odds_tree(F(1, 2**k)))
        check_contacts(pair, (0, 1))
        assert pair.degree(0) == pair.degree(1) == 5
        rest = pair.to_undirected()
        rest.remove_edge(0, 1)
        left = rest.subgraph(nx.node_connected_component(rest, 0))
        assert tree_ratio(left) == 1/(1+(1-F(1, 1+2**k))**12)**4
        if not k:
            _, machine = compile_contacts(pair, (0, 1))
            assert machine.program.inverted and machine.program.advances(3)


def main():
    five, six = signed_sources()
    assert (openings(five), openings(six)) == ((90, 1), (138, 8))
    exact_schedule(six, True)
    # A spare slot in a different component cannot justify an attachment.
    two = nx.disjoint_union(five, six)
    two.add_edge(11, 0)
    two.add_edge(11, 5)
    cases = 0
    for graph in nx.graph_atlas_g():
        if len(graph) > 6:
            continue
        try:
            g = orientation(graph)
        except ValueError:
            continue
        exact_schedule(g)
        cases += 1
    total = Counter()
    for g in (five, six, two, orientation(nx.complete_bipartite_graph(3, 6)),
              orientation(nx.octahedral_graph())):
        exact_schedule(g)
        total.update(adverse(g, F(1, 16)))
    assert total[True] > 0 and total[False] > 0
    print('Atlas, adversarial exterior and interior pivots', cases, total)
    endpoint_controls()
    evaluate_bound()
    sizes(six)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions for the exact checks.')
    main()
