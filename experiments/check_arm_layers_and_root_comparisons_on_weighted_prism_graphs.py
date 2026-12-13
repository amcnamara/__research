"""Exact comparisons for positive dyadic flags, mirroring and precision costs."""

from fractions import Fraction as F
from functools import lru_cache
from math import prod
from random import Random
from types import SimpleNamespace

import networkx as nx

from eight_layers_of_weighted_flags_at_the_two_route_prism_marker import estimate_received
from rotations_of_two_routed_colors_at_ranked_prism_joins import RotationFactors,RoutedLatin
from two_arms_before_an_unrestricted_prism_bank import (
    Comparison,arm,contacts,cross,dimensions,gap,guarded_coin,ratio_counts,rotation,shift,
)
from unit_independent_sets_with_a_both_absent_prism_marker import unit_contacts


def count(g,marked=()):
    """Independent check by deletion, including non-tree continuations."""
    @lru_cache(None)
    def ways(allowed):
        if not allowed:
            return 1
        sub = g.subgraph(allowed)
        blocks = tuple(nx.connected_components(sub))
        if len(blocks)>1:
            return prod(ways(frozenset(block)) for block in blocks)
        v = max(allowed,key=sub.degree)
        rem = allowed-{v}
        return ways(rem)+ways(rem-set(g[v]))
    return ways(frozenset(g)-set(marked))


def weighted():
    cases = 0
    rng = Random(117)
    for g in nx.graph_atlas_g():
        if not g.edges:
            continue
        i,j = next(iter(g.edges))
        adj = {v:set(g[v]) for v in g}
        w = {v:F(1,1<<rng.randrange(4)) for v in g}
        ind = [s for s in range(1<<len(g)) if all(not (s>>a & s>>b & 1)
                                                    for a,b in g.edges)]
        def val(s):
            return prod(w[v] for v in g if s>>v&1)
        p = sum(val(s) for s in ind if not ((s>>i | s>>j)&1))/sum(map(val,ind))
        for h in range(3):
            a,b = rotation(w,adj,(i,j),h)
            assert a<=p<=b and b-a<gap(h)
            cases+=1
    print("dyadic graph intervals",cases)


def fixtures():
    matched = 0
    for g,A in ((nx.complete_graph(3),()),(nx.path_graph(4),(0,2)),
                (nx.cycle_graph(4),(0,2)),(nx.cycle_graph(5),()),
                (nx.cycle_graph(6),(0,2,4))):
        for r,t,h,b in ((2,2,0,1),(2,3,1,2),(3,2,0,2),(2,2,0,5)):
            edges = contacts(g,r,t,h,b=b,unwired=A)
            graph = nx.Graph(edges)
            assert nx.is_connected(graph) and nx.is_bipartite(graph)==bool(A)
            assert (len(graph),len(edges))==dimensions(len(g),len(g.edges),r,t,h,b,len(A))
            assert len(graph.edges)==len(edges) and min(dict(graph.degree).values())>=2
            i,j = edges[0]
            dist = nx.multi_source_dijkstra_path_length(graph,[i,j],cutoff=h)
            assert all(graph.degree(v)==b+1 for v in dist)
            x,y = ratio_counts(count(g),len(A),len(g),r,t,h,b=b)
            assert count(graph,[i,j])==x*x and count(graph)==x*(x+2*y)
            prog = unit_contacts(edges)
            fac = RotationFactors(prog.triples,prog.marker)
            assert len(fac.edges)==len(edges) and fac.circuits==len(graph)
            assert set(fac.weights.values())=={(1,1)}
            model = SimpleNamespace(triples=prog.triples,marker=prog.marker,inverted=True,
                                    law=SimpleNamespace(N=64,q=F(1,1<<(10000+12*len(edges)))))
            bounds,coin = guarded_coin(model,h)
            assert bounds.kind=="00"
            assert abs(coin.probability()-F(2*y,x+2*y))<=coin.error<gap(h)/2
            matched+=1
    print("unit graph joins",matched)


def outside():
    """Two old rejection paths on an actual fully branched reduced contact chart."""
    for n in (5,6):
        g = nx.cycle_graph(n)
        A = tuple(range(0,n,2)) if n==6 else ()
        edges = contacts(g,2,7,1,unwired=A)
        prog = unit_contacts(edges)
        rec = SimpleNamespace(triples=prog.triples,marker=prog.marker,inverted=True,
                              law=SimpleNamespace(N=1,q=F(1,1<<(13*len(edges)+100))))
        bounds,c = guarded_coin(rec,1)
        x,y = ratio_counts(count(g),len(A),n,2,7,1)
        assert abs(c.probability()-F(2*y,x+2*y))<=c.error<gap(1)/2
        for fail,reason in [(lambda:guarded_coin(rec,2),"degree above"),
                            (lambda:estimate_received(rec),"more than five"),
                            (lambda:RoutedLatin(prog.triples,prog.marker),"no pendant")]:
            try:
                fail()
            except ValueError as e:
                assert reason in str(e)
            else:
                raise AssertionError("missing rejection")
        print("cap through 1, exterior rejected",n,bounds.cells,float(c.error))


def bands(comp):
    eps,eta = F(1,5),F(1,100)
    total = 0
    for d in range(1,7):
        r,T,m = comp.schedule(d,eps,eta)
        for z in range(1,(1<<d)+1):
            power = z**r
            for mode in (0,1,2):
                path = []
                def answer(j):
                    path.append(j)
                    if (power<<comp.band) <= 1<<j:
                        return False
                    if power >= 1<<(j+comp.band):
                        return True
                    return (mode==1) if mode!=2 else bool(j%2)
                value = comp.search(d,r,answer)
                assert len(path)<=T and abs(value-z)<eps*z
                total+=1
    print("adversarial searches",total,"band, copies, rounds, trials",comp.band,r,T,m)


def final_cap():
    """Alter only the cap in the last controlled layer. The two signs use
    disjoint copies. The upper direction prices every positive weight.
    """
    for cap,bound in ((9,499793720248),(10,500008308749)):
        terminal = cap-1
        diff,_,den = cross(8,terminal=terminal)
        assert bound*den < -2*diff*10**12 < (bound+1)*den
        c = shift(8,terminal=terminal)
        print("last cap",cap,"gap",2*abs(diff)/den,"offset",c)
        g = nx.cycle_graph(6)
        A = (0,2,4)
        for h in range(2):
            edges = contacts(g,2,2,h,unwired=A,terminal=terminal)
            graph = nx.Graph(edges)
            assert nx.is_bipartite(graph)
            x,y = ratio_counts(18,len(A),6,2,2,h,terminal=terminal)
            assert count(graph)==x*(x+2*y)
            assert count(graph,edges[0])==x*x
            prog = unit_contacts(edges)
            rec = SimpleNamespace(triples=prog.triples,marker=prog.marker,inverted=True,
                                  law=SimpleNamespace(N=1,q=F(1,1<<(13*len(edges)+100))))
            try:
                guarded_coin(rec,h,cap-1)
            except ValueError as error:
                assert "degree above" in str(error)
            else:
                raise AssertionError("cap violation missed")
            _,coin = guarded_coin(rec,h,cap)
            assert abs(coin.probability()-F(2*y,x+2*y))<=coin.error<gap(h,terminal=terminal)/2
        if cap==10:
            comp = Comparison(8,F(1,250000),10)
            r,rounds,m = comp.schedule(3,F(1,5),F(1,100))
            assert comp.band==23
            print("ten, band / copies / rounds / trials",comp.band,r,rounds,m)
            center = (18**r).bit_length()-1-3*r
            for j in (center-24,center+24):
                t = c+j
                u,v = ratio_counts(18,3,6,r,t,8,terminal=terminal)
                if j<center:
                    assert 2*v*10**6<102525*(u+2*v)
                else:
                    assert 2*v*10**6>602532*(u+2*v)
                print("ten, compact",t,dimensions(6,6,r,t,8,unwired=3,terminal=terminal),
                      2*v/(u+2*v))


def full_depth():
    for h in (7,8):
        width = gap(h)
        assert (width>F(5002,10000))==(h==7)
        assert (width<F(4961,10000))==(h==8)
        print("depth, gap, offset",h,float(width),shift(h))
    comp = Comparison()
    assert F(1,4)+comp.slack<gap(7)/2
    bands(comp)
    h,r = 7,128
    # Rates from positive integer pairs, evaluated before converting to float.
    for g,A in [(nx.cycle_graph(5),()),(nx.cycle_graph(6),(0,2,4))]:
        n,a = len(g),len(A)
        z = count(g)
        center = (z**r).bit_length()-1-r*a
        for j in (center-20,center,center+20):
            t = shift(h)+j
            u,v = ratio_counts(z,a,n,r,t,h)
            if j<center:
                assert 2*v*10000>6025*(u+2*v)
            elif j>center:
                assert 2*v*10000<1024*(u+2*v)
            print("compact",n,z,a,t,dimensions(n,n,r,t,h,unwired=a),2*v/(u+2*v))


if __name__=="__main__":
    weighted()
    fixtures()
    outside()
    full_depth()
    final_cap()
