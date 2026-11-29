"""Verify plane charge corrections, exact pin extensions, local controls and native words."""

from collections import Counter
from itertools import combinations, product
from math import comb
from random import Random

import networkx as nx

from check_regular_completions_on_half_clique_permissions import literal_colorings, perfect_matchings
from check_two_unresolved_edges_in_regular_half_clique_completions import complete_native_word
from prescribed_edges_in_plane_cubic_even_factors import (
    PlanePins, edge, fold_triangles, prism_necklace, separated_prisms,
)
from regular_completions_on_half_clique_permissions import factor_cycles, normalized


def bridge_control():
    g = nx.disjoint_union(nx.complete_graph(4), nx.complete_graph(4))
    for i in (0,4):
        c = 8 + i//4
        g.remove_edge(i,i+1)
        g.add_edges_from(((i,c),(i+1,c)))
    g.add_edge(8,9)
    return g


def validate(g,pins,factor,half):
    assert set(pins) <= factor and len(half)*2 == len(g)
    assert all((a in half) != (b in half) for a,b in factor)
    assert all(len(r)%2 == 0 for r in factor_cycles(len(g),factor))


def exact_cases():
    rng = Random(8092)
    tested = residuals = cuts = bipartite = 0
    for g0 in (nx.complete_graph(4),nx.circular_ladder_graph(3), nx.cubical_graph(),
               nx.circular_ladder_graph(5),nx.truncated_tetrahedron_graph(),bridge_control()):
        g = nx.convert_node_labels_to_integers(g0)
        solver = PlanePins(g)
        es = sorted(solver.dual)
        matchings = tuple(perfect_matchings(g,set(g)))
        legal = [frozenset(es)-M for M in matchings]
        good = []
        for factor in legal:
            expected = all(len(r)%2 == 0 for r in factor_cycles(len(g),factor))
            correction = solver.charge_certificate(factor)
            assert (correction is not None) == expected
            if expected:
                good.append(factor)
                assert not correction & factor
                for face in solver.faces:
                    parity = sum(edge(a,b) in correction for a,b in zip(face,face[1:]+face[:1])) % 2
                    assert parity == len(face)%2
                    residuals += 1
            cuts += 1
        pins_list = ([frozenset(e for i,e in enumerate(es) if mask>>i&1) for mask in range(1 << len(es))]
                     if len(g) <= 8 else [frozenset(e for e in es if rng.randrange(4)==0) for _ in range(48)])
        for pins in pins_list:
            want = any(pins <= f for f in good)
            result = solver.solve(pins)
            other = solver.vertex_solve(pins)
            assert bool(result) == bool(other) == want
            if want:
                validate(g,pins,*result[1:])
                validate(g,pins,*other)
            if nx.is_bipartite(g):
                assert want == any(pins <= f for f in legal)
                bipartite += 1
            tested += 1
    return tested,cuts,residuals,bipartite


def prism_automorphisms():
    return [{v:(d*(v%3)+j)%3+3*((v//3)^b) for v in range(6)}
            for d,j,b in product((-1,1),range(3),range(2))]


def lift_autos(graph, autos):
    positions = {(v,w):3*v+i for v in graph for i,w in enumerate(sorted(graph[v]))}
    return [{p:positions[f[v],f[w]] for (v,w),p in positions.items()} for f in autos]


def separated():
    raw = nx.circular_ladder_graph(3)
    colors = list(literal_colorings(raw))
    assert len(colors) == 6
    views = distances = native = 0
    autos = prism_automorphisms()
    for d in range(5):
        g,ref,yes,no = separated_prisms(d)
        egs = normalized(g.edges)
        assert len(g) == 6*3**d and set(ref).isdisjoint(yes|no) and nx.check_planarity(g)[0]
        assert all(len(r) == 3**(d+1) for r in factor_cycles(len(g),egs-ref))
        for pins,want in ((yes,True),(no,False)):
            if d:
                assert len({v for e in pins for v in e}) == 2*len(pins)
            core,result = fold_triangles(g,pins)
            assert core == 4 and bool(result) == want
            if result:
                validate(g,pins,*result[1:])
                if d in (0,1):
                    word,rows = complete_native_word(len(g), result[2],result[1])
                    assert len(word) > len(g)
                    native += rows
        lg = nx.line_graph(g)
        distance = lambda a,b:nx.shortest_path_length(lg,a if a in lg else a[::-1],b if b in lg else b[::-1])
        for pins in (yes,no):
            for a,b in combinations(pins,2):
                assert distance(a,b) >= 2**d
                distances += 1
        r = (2**d-3)//2
        if r >= 0:
            removed = []
            for pins in (yes,no):
                roots = set()
                for e in pins:
                    near = {v for u in e for v in nx.single_source_shortest_path_length(g,u,cutoff=r)}
                    assert not near & roots
                    roots |= near
                removed.append(roots)
            for a,b in zip(sorted(yes),sorted(no)):
                f = next(f for f in autos if edge(f[a[0]],f[a[1]]) == b)
                assert normalized((f[u],f[v]) for u,v in ref) == ref
                for root in {v for u in a for v in nx.single_source_shortest_path_length(g,u,cutoff=r)}:
                    ball = set(nx.single_source_shortest_path_length(g,root,cutoff=r))
                    orig = {e for e in yes if set(e) <= ball}
                    image = {f[v] for v in ball}
                    assert normalized((f[u],f[v]) for u,v in orig) == {e for e in no if set(e) <= image}
                    views += 1
            orbit = {v:min(f[v] for f in autos) for v in g}
            assert Counter(orbit[v] for v in removed[0]) == Counter(orbit[v] for v in removed[1])
        autos = lift_autos(g,autos)
    return distances,views,native


def necklaces():
    words = matched = odd = 0
    for k in range(2,11):
        g,pins,ref = prism_necklace(k)
        assert nx.check_planarity(g)[0] and not list(nx.bridges(g))
        assert len({v for e in pins for v in e}) == 2*len(pins) and pins.isdisjoint(ref)
        h = g.copy()
        h.remove_edges_from(pins)
        hist = Counter()
        for matching in perfect_matchings(h,set(h)):
            factor = normalized(g.edges)-matching
            count = sum((6*j,6*j+3) in matching for j in range(k))
            # A vertical edge at site zero occurs only in the all-vertical local choice.
            lengths = sorted(map(len,factor_cycles(len(g),factor)))
            assert lengths == sorted([3]*count + [6*k-3*count])
            hist[count] += 1
            matched += len(matching)
            odd += sum(l%2 for l in lengths)
        assert hist == {b:comb(k,b) for b in range(k+1)}
        words += sum(hist.values())
    return words,matched,odd


if __name__ == "__main__":
    print("pin decisions, legal factors, dual charges, bipartite cases",exact_cases())
    print("separated-edge distances, rooted reference views, original native rows",separated())
    print("legal necklace factors, matching edges, odd cycles",necklaces())
