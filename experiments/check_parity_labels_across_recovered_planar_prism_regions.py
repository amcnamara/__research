"""Literal planarity and independent ranks in concatenated ladder and grid experiments."""

from collections import Counter
from functools import reduce
from operator import xor
from random import Random
from types import SimpleNamespace

import networkx as nx

from check_long_reused_checks_on_planar_prism_matching_grids import copies
from check_recovered_prism_matchings_with_a_third_port_use import packet, rejected
from joining_planar_prism_matching_regions_at_recovered_edge_cuts import (
    Join, JoinedShore, masks, small_cuts, touched,
)
from planar_matchings_with_parities_on_reused_prism_ports import PlaneShore, SignedPlane, edge
from signed_prism_ports_as_general_perfect_matchings import GeneralShore


def series(n, k, r, signs):
    """One connected graph with a separate matching sector per spliced grid."""
    _, sub, chosen, _, _, _ = copies(k, r)
    size = len(sub)
    whole = nx.Graph()
    primary = {}
    for j in range(n):
        a = j*size
        whole.add_edges_from((a+u, a+v) for u, v in sub.edges)
        for u, v in chosen:
            primary[a+u] = a+v
            primary[a+v] = a+u
        if j:
            p, q = a-size+4, a+3
            whole.remove_edges_from([(p, p+r), (q, q+r)])
            whole.add_edges_from([(p,q), (p+r,q+r)])
    assert nx.is_connected(whole) and nx.check_planarity(whole)[0]
    prism, old, checks, _, _ = packet(1, whole, primary)
    coloring = nx.bipartite.color(prism)
    law = SimpleNamespace(n=len(prism), ends=list(prism.edges()))
    rows = [(0, (1 << u) ^ (1 << v), b) for u, v, b in checks]
    marked = []
    for j in range(n-1):
        sites = []
        for end in (0, 1):
            for i in range(end, 2*k*r, 2):
                v = (j+end)*size+i
                for shore in (0, 1):
                    start = law.n+12*v+(0 if coloring[law.ends[v][0]] ^ shore else 5)
                    sites.append(start+4)
        if not j:
            sites.append(next(v for v in prism if not (old >> v & 1)))
        assert not set(marked).intersection(sites)
        marked.extend(sites)
        rows.append((0, sum(1 << x for x in sites), signs >> j & 1))
    assert len(marked) == len(set(marked))
    return law, old, rows


def boundary_counts(join, stage):
    """Count complete matched words according to their cut state at a chosen stage."""
    reverse = {join.last: 1}
    for j in range(len(join.traces)-1, stage-1, -1):
        prev = Counter()
        for state, mass in reverse.items():
            for old, _, _, count, _ in join.traces[j][state]:
                prev[old] += mass*count
        reverse = prev
    grouped = Counter()
    for state, mass in reverse.items():
        grouped[state[0]] += mass*join.counts[stage][state]
    assert sum(grouped.values()) == join.count
    return grouped


def direct_boundary(plane, join):
    stage = min(range(1, len(join.path)-1),
                key=lambda i: abs(len(plane.graph)-2*len(join.path[i][0])))
    boundary = join.path[stage][1]
    assert len(boundary) == 2
    direct = Counter()
    for used in masks(boundary):
        remain = plane.graph.copy()
        remain.remove_edges_from(boundary)
        remain.remove_nodes_from(touched(used))
        goal = plane.target ^ reduce(xor, (plane.labels[e] for e in used), 0)
        conditioned = SignedPlane(remain, plane.labels, goal, plane.rank)
        direct[used] = conditioned.count(remain, goal)
    assert direct == boundary_counts(join, stage)
    return sorted(direct.values())


def paired_grids(n, k, r, signs, *, direct=True):
    law, old, rows = series(n, k, r, signs)
    reports = []
    for shore, side in enumerate((old, old ^ ((1 << law.n)-1))):
        recovered = JoinedShore(law, side, rows, limit=1)
        join = recovered.join
        assert recovered.rank == n-1
        assert len(join.regions) >= n
        assert max(region.info.rank for region in join.regions) <= 1
        assert max(p[3] for p in join.path) <= 1
        assert max(join.retained) <= 8
        assert join.count == direct_ladders(n, k, r, signs, shore)
        if n == 14:
            assert "rank" in rejected(lambda: PlaneShore(law, side, rows))
        assert "two nonunary" in rejected(lambda: GeneralShore(law, side, rows))
        if n > 2:
            assert "rank" in rejected(lambda: PlaneShore(law, side, rows, limit=1))
        detail = None
        if direct:
            global_shore = PlaneShore(law, side, rows, limit=n-1)
            assert global_shore.mass() == recovered.mass()
            detail = direct_boundary(global_shore.signed, join)
        reports.append((len(join.regions), max(join.retained), join.count, recovered.constant, detail))
    print("regional counts", n, k, r, signs, reports)


def direct_ladders(n, k, r, signs, shore):
    """Independent transfer on real rung statuses, using the original graph only in this test."""
    graph = nx.circular_ladder_graph(r)

    def visit(free):
        if not free:
            yield frozenset()
            return
        a = min(free)
        for b in free.intersection(graph[a]):
            for z in visit(free-{a, b}):
                yield z | {edge(a, b)}

    bare = Counter()
    marked = {(a, a+1) for a in range(0, 2*r, 2)}
    opt = []
    for matching in visit(set(graph)):
        bit = len(matching & marked) % 2
        bare[bit] += 1
        opt.append((bit, matching))
    table = {(0, None): 1, (1, None): 1}
    for j in range(n):
        state = Counter()
        for (needed, left), howmany in table.items():
            for right in ((0, 1) if j < n-1 else (None,)):
                tagged = Counter()
                for bit, matching in opt:
                    if left is not None and left != int((3, 3+r) in matching):
                        continue
                    if right is not None and right != int((4, 4+r) in matching):
                        continue
                    tagged[bit] += 1 + int(not shore and j == 0 and (0, 1) not in matching)
                for _ in range(k-1):
                    tagged = {b: tagged[b]*bare[0] + tagged[b^1]*bare[1] for b in (0, 1)}
                changed = needed ^ ((signs >> j) & 1) ^ (shore if not j else 0)
                state[changed, right] += howmany * tagged[needed]
        table = state
    return sum(table.values()) << (n*(2*k*k+1-k))


def small_oracle():
    """Every two-edge split, tag spectrum and unranking on all connected even atlas graphs to six."""
    graphs = instances = words = zero = bypass = 0
    rng = Random(7123)
    for g in nx.graph_atlas_g():
        if not g or len(g) % 2 or len(g) > 6 or not nx.is_connected(g) or not nx.check_planarity(g)[0]:
            continue
        cuts = {}
        for mask in range(1 << len(g)):
            side = frozenset(x for x in g if mask >> x & 1)
            delta = frozenset(edge(u,v) for u,v in g.edges if (u in side) != (v in side))
            if len(delta) <= 2:
                cuts[side] = delta
        assert cuts == small_cuts(g)
        labels = {edge(u,v): rng.randrange(8) for u,v in g.edges}
        for target in range(8):
            joined = Join(g, labels, target, 3)
            signed = SignedPlane(g, labels, target, 3)
            assert signed.count(g, target) == joined.count
            got = {frozenset(joined.unrank(i).items()) for i in range(joined.count)}
            want = {frozenset(signed.unrank(i).items()) for i in range(joined.count)}
            assert len(got) == joined.count and got == want
            words += len(got)
            zero += not joined.count
            bypass += sum(bool(a[1] & b[1]) for a, b in zip(joined.path, joined.path[1:]))
            instances += 1
        graphs += 1
    assert bypass
    print("connected graphs, label targets, words, empty sectors, unchanged crossing edges",
          graphs, instances, words, zero, bypass)


if __name__ == "__main__":
    small_oracle()
    for scheme in ((2, 2, 6, 0), (2, 2, 6, 1), (3, 2, 6, 1), (2, 2, 22, 0)):
        paired_grids(*scheme)
    paired_grids(5, 2, 10, 2, direct=False)
    paired_grids(14, 2, 6, 3, direct=False)
