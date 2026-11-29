"""Independently enumerate starting classes, project individual switches, and print full witnesses."""

from collections import Counter
from itertools import combinations, permutations, product
from random import Random

import networkx as nx

from check_regular_completions_on_half_clique_permissions import literal_colorings
from kempe_reachability_on_pinned_dodecahedron_chains import (
    CELL, EDGES, IN_PORTS, LEFT, PINS, DodecaChain, circuits, class_counts, local_words, transfers)
from packed_words_on_fixed_half_clique_permissions import packed_native_word
from prescribed_edges_in_plane_cubic_even_factors import edge
from regular_completions_on_half_clique_permissions import (
    color_from_half_set, factor_cycles, half_set_from_color, normalized)


PERMS = tuple(permutations(range(3)))
PAIRS = tuple(combinations(range(3),2))


def one_piece():
    all_words = list(literal_colorings(CELL))
    canon = [w for w in all_words if tuple(w[edge(LEFT,v)] for v in IN_PORTS) == (0,1,2)]
    assert len(all_words) == 60 and len(canon) == 10
    assert {tuple(w[e] for e in EDGES) for w in canon} == {tuple(w[e] for e in EDGES) for w in local_words()}
    switches = 0
    for w in all_words:
        for a,b in PAIRS:
            supports = circuits(CELL,w,(a,b))
            assert len(supports) == 1 and len(supports[0]) == 20
            switched = {e:(a+b-c if e in supports[0] else c) for e,c in w.items()}
            assert switched == {e:(a+b-c if c in (a,b) else c) for e,c in w.items()}
            assert switched in all_words
            switches += 1
    hist = Counter()
    for p in combinations(EDGES,3):
        if len({v for e in p for v in e}) == 6:
            hist[sum(len({w[e] for e in p}) < 3 for w in canon)] += 1
    assert hist == {6:380,8:1740,10:420}
    assert Counter(len({w[e] for e in PINS}) for w in canon) == {1:3,2:5,3:2}
    assert sum(all(w[e] != 2 for e in PINS) for w in all_words) == 22
    assert transfers() == ([[6,2,2],[2,4,4],[2,4,4]],[[2,2,1],[0,1,3],[0,0,2]],
                           [[1,0,0],[0,0,0],[2,0,0]])
    return dict(labeled=len(all_words),switches=switches,disjoint_triples=sum(hist.values()),reachable=hist)


def individual_cut_switches():
    left = right = nx.cubical_graph()
    ports = tuple(sorted(left[0]))
    ids = {(i,v):7*i+v-1 for i in (0,1) for v in left if v}
    graph = nx.Graph()
    parts = []
    for i,piece in enumerate((left,right)):
        part = {edge(a,b):edge(ids[i,a],ids[i,b]) for a,b in piece.edges if a and b}
        graph.add_edges_from(part.values())
        for v in ports:
            part[0,v] = edge(ids[0,v],ids[1,v])
        graph.add_edges_from(part[0,v] for v in ports)
        parts.append(part)
    unchanged = Counter()
    states = 0
    for w in literal_colorings(graph):
        states += 1
        for a,b in PAIRS:
            for support in circuits(graph,w,(a,b)):
                switched = {e:(a+b-c if e in support else c) for e,c in w.items()}
                moved = []
                for piece,part in zip((left,right),parts,strict=True):
                    raw = {e:w[f] for e,f in part.items()}
                    changed = frozenset(e for e,f in part.items() if switched[f] != raw[e])
                    assert not changed or changed in circuits(piece,raw,(a,b))
                    moved.append(bool(changed))
                unchanged[tuple(moved)] += 1
    assert set(unchanged) == {(True,True),(True,False),(False,True)}
    return dict(cube_sum_states=states,projected_switches=dict(unchanged))


def independent_counts():
    result = Counter()
    for count in range(1,4):
        chain = DodecaChain(count)
        patterns = tuple(product((False,True),repeat=count))
        totals = {mark:[0,0] for mark in patterns}
        if count <= 2:
            actual = {tuple(w[e] for e in sorted(w)) for w in literal_colorings(chain.graph)}
            assert len(actual) == 6*10**count
        for keys in product(range(10),repeat=count):
            w = chain.lift(keys)
            assert chain.read(w) == (keys,(0,1,2))
            assert all(len(circuits(chain.graph,w,ab)) == 1 for ab in PAIRS)
            masks = [{w[part[e]] for e in PINS} for part in chain.parts]
            for marked in patterns:
                used = set().union(*(m for m,p in zip(masks,marked,strict=True) if p))
                totals[marked][0] += int(len(used) < 3)
                totals[marked][1] += sum(2 not in {perm[a] for a in used} for perm in PERMS)
                result["pin-pattern and class comparisons"] += 1
            recovered = chain.reachable_word(w)
            assert bool(recovered) == (len(set().union(*masks)) < 3)
            if recovered:
                assert all(recovered[e] != 2 for e in chain.pins)
                assert chain.read(recovered)[0] == keys
            if count <= 2:
                for perm in PERMS:
                    named = chain.lift(keys,perm)
                    assert chain.read(named) == (keys,perm)
                    actual.remove(tuple(named[e] for e in sorted(named)))
                    result["independent full colorings"] += 1
        if count <= 2:
            assert not actual
        for marked,(reach,named) in totals.items():
            assert class_counts(marked) == (reach,named,10**count)
        result["complete normalized starts"] += 10**count
    for count in (*range(1,128),256,1024):
        desired = ((7*count+2) << (count-1))-1
        reach,named,total = class_counts([True]*count)
        assert reach == desired and named == 2*(desired+3) and total == 10**count
        assert class_counts([False]*(count-1)+[True]) == (8*(10**(count-1)),22*(10**(count-1)),total)
        result["closed-form lengths"] += 1
    return dict(result)


def native_completions():
    rng = Random(303319)
    scores = Counter()
    for count in (1,2,5,12):
        chain = DodecaChain(count)
        g = chain.graph
        assert len(g) == 18*count+2 and len(chain.pins) == 3*count
        assert nx.check_planarity(g)[0] and nx.node_connectivity(g) == 3
        assert chain.pins <= chain.reference <= normalized(g.edges)
        rings = factor_cycles(len(g),chain.reference)
        for i in range(count):
            pentagon = {chain.sites[i,v] for v in (0,1,8,9,10)}
            assert any(set(ring) == pentagon for ring in rings)
        start = chain.passing_word()
        factor,half = half_set_from_color(g,start)
        assert chain.pins <= factor and color_from_half_set(g,factor,half) == start
        word,nrows,loss = packed_native_word(len(g),half,factor)
        assert loss == 0 and word.sites > 0
        scores["passing native rows"] += nrows
        odd = [r for r in rings if len(r)%2]
        half = {v for r in rings if len(r)%2 == 0 for v in r[::2]}
        for i,r in enumerate(odd):
            half.update(r[int(i < len(odd)//2)::2])
        assert len(half)*2 == len(g)
        word,nrows,loss = packed_native_word(len(g),half,chain.reference)
        assert loss > 0 and word.sites > 0
        scores["failing legal-reference rows"] += nrows
        forbidden = next(i for i,w in enumerate(local_words()) if {w[e] for e in PINS} == {0,1,2})
        keys = [forbidden]+[rng.randrange(10) for _ in range(count-1)]
        trapped = chain.lift(keys)
        assert chain.reachable_word(trapped) is None
        for ab in PAIRS:
            assert len(circuits(g,trapped,ab)) == 1
        scores["complete words"] += 2
    return dict(scores)


if __name__ == "__main__":
    for test in (one_piece,individual_cut_switches,independent_counts,native_completions):
        print(test.__name__,test(),flush=True)
