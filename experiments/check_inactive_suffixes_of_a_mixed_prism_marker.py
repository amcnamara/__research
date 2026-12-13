"""A second contact may rule out the marked orbit even on inactive suffixes."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random

import networkx as nx

from check_vacancy_ratios_at_four_prism_orbits import (
    ExactPaths,FourContacts,allsets,insist_failure,paths,regular)
from reading_a_path_and_a_closed_orbit_at_the_same_prism_marker import (
    H,K,R,T,WIDTH,MixedTap,Ratios,estimate)


def direct(h,j):
    """Try the four possible activations of each triangle, before quotienting."""
    abc = [0,0,0]
    for choice in product(range(4),repeat=h.n//3):
        active = {3*i+k for i,k in enumerate(choice) if k<3}
        if any(u not in active and v not in active
               for a in active for u,v in [h.pairs[h.sigma[a]]]):
            continue
        labels = h.selection(active)
        k = 0 if j+1 in active else 2 if j+2 in active else 1
        abc[k]+=1
        assert (9*(h.n+j) in labels)==(k==1)
    return tuple(abc)


def probe(h,j,expected):
    a,b,c = expected
    for inv in (0,1):
        k = 9*(h.n+j)+inv
        old = ExactPaths(h.triples,k)
        target = (b,a+c) if inv else (a+c,b)
        assert old.counts==target
        insist_failure("free closed",lambda:FourContacts(h.triples,k))
        s = MixedTap(h.triples,k)
        assert s.x[0]<=F(a,b)<=s.x[1] and s.y[0]<=F(c,b)<=s.y[1]
        assert s.interval[0]<=F(target[1],a+b+c)<=s.interval[1]
    print("A,B,C,blocked inactive keys,interval",expected,
          s.vacant.total()-s.live.total(),*[float(z) for z in s.absence])
    return s


def suffixes():
    for repeat,row in ((False,(3,10,5)),(True,(3,14,3))):
        h = paths(nx.complete_graph(3),((2,),(1,),(0,2,0) if repeat else (0,2)))
        assert direct(h,9)==row
        s = probe(h,9,row)
        assert s.vacant.total()-s.live.total()==4*int(repeat)
    for repeat,row in ((False,(2,7,4)),(True,(2,10,3))):
        h = paths(nx.empty_graph(2),((0,),(1,),(0,1,0) if repeat else (0,1)))
        assert direct(h,9)==row
        probe(h,9,row)
    for n in (2,10,64):
        h = paths(nx.empty_graph(1),((0,),(0,),(0,)*n))
        a,b,c = 2,2*n+1,1
        s = probe(h,9,(a,b,c))
        assert s.live.total()==1 and s.vacant.total()==b
        price = F(b,a+b+c)-F(b,a+2*b)
        print("meetings,wrong inactive normalization error",n,float(price))
        assert n<10 or price>F(39,100)


def atlas():
    rng = Random(262317)
    times = 0
    for g in nx.graph_atlas_g():
        if not 1<=len(g)<=6:
            continue
        G = Ratios({v:set(g[v]) for v in g})
        hist = list(allsets(g))
        for v in g:
            others = rng.sample(sorted(set(g)-{v}),min(len(g)-1,3))
            drop = lambda:frozenset({v}|{u for u in others if rng.randrange(2)})
            A = Counter(drop() for _ in range(rng.randrange(7)))
            B = Counter([frozenset({v})])
            live = B.copy()
            for _ in range(13):
                D = drop()
                B[D]+=1
                if rng.randrange(2):
                    live[D]+=1
            x,y,ans = estimate(G,v,A,B,live)
            a,b = [sum(k*sum(I.isdisjoint(d) for I in hist) for d,k in row.items())
                   for row in (A,B)]
            c = sum(k*sum(v in I and I.isdisjoint(d-{v}) for I in hist)
                    for d,k in live.items())
            assert x[0]<=F(a,b)<=x[1] and y[0]<=F(c,b)<=y[1]
            assert ans[0]<=F(b,a+b+c)<=ans[1] and ans[1]-ans[0]<=WIDTH
            times+=1
    print("direct weighted comparisons",times)


def growing():
    for depth in (2,3):
        graph,roots,r = regular(depth)
        for k in (1,3):
            h = paths(graph,(roots[:3],roots[2:],roots[3:]*k))
            s = MixedTap(h.triples,9*(h.n+18))
            exact = ExactPaths(h.triples,s.marker)
            a,b = exact.counts
            lo,hi = s.interval
            assert lo<=F(b,a+b)<=hi
            assert s.ratios.stats['distance']==3 and len(s.contacts)==4
            print("depth,repeats,labels,range,truth",depth,k,len(h.triples),
                  float(lo),float(hi),float(F(b,a+b)))


def census():
    stats = Counter()
    for perm in ((1,0,2),(1,2,0)):
        h = paths(nx.empty_graph(4),((0,1,2,3),(0,1),(2,3)),perm)
        for j in range(len(h.triples)):
            try:
                s = MixedTap(h.triples,j)
            except ValueError as e:
                assert "expected absence" in str(e)
                continue
            insist_failure("free closed",lambda:FourContacts(h.triples,j))
            a,b = ExactPaths(h.triples,j).counts
            assert s.interval==(F(b,a+b),)*2
            stats[s.data.mark[1]]+=1
    assert stats==Counter({1:96,0:48})
    print("mixed labels by kind",stats)
    h = paths(nx.empty_graph(5),((0,1,2,3,4),(0,1,2),(3,4)))
    insist_failure("at most four",lambda:MixedTap(h.triples,9*(h.n+3)))


if __name__=="__main__":
    assert R<F(7,4) and K<T*T and H>0 and WIDTH/2+F(2,4096)<F(24519,100000)
    print("width,error",WIDTH,float(WIDTH/2+F(2,4096)))
    suffixes()
    atlas()
    census()
    growing()
