"""Five actual contacts, a compatible interval test, and growing legal supports."""
from collections import Counter
from itertools import combinations,product
from random import Random

import networkx as nx

from check_vacancy_ratios_at_four_prism_orbits import (
    ExactPaths,allsets,insist_failure,paths)
from exact_counts_from_competing_prism_path_bounds import orbit_cut
from one_inactive_distribution_at_five_closed_prism_contacts import (
    DELTA,F,FiveContacts,JointRatios,K,MixedTap,R,WIDTH,certificate,enclosure,extreme)
from one_open_triangle_at_the_degree_six_prism_marker import contacts


def fractional():
    # A box satisfying the two scalar bounds. This checks the interval
    # calculation only. No assertion that a graph produces these exact ends.
    k = F(37,5)
    a,b = F(36,1000),F(696,1000)
    assert k<R**4 and b<=K*a+DELTA and 1+b<=R*(1+a)
    corners = []
    for q,x,y in product((a,b),(F(1,5),k/5),(F(2,5),2*k/5)):
        corners.append((1/(x+y),q*y/(x+y)))
    independent = [1/(1+x+y) for x in {t[0] for t in corners}
                   for y in {t[1] for t in corners}]
    same = [1/(1+x+y) for x,y in corners]
    print("separate vs joint diameter",
          float(max(independent)-min(independent)),float(max(same)-min(same)))
    assert max(independent)-min(independent)>F(1,2)>max(same)-min(same)
    rng = Random(45613)
    for n in range(1,9):
        for m in (0,1):
            for _ in range(8):
                rows = [(F(rng.randrange(21),20),F(rng.randrange(1,20),7),
                         F(rng.randrange(20,80),7)) for i in range(n)]
                vals = [1+(m+sum(w*q for w,(q,l,u) in zip(ws,rows)))/sum(ws)
                        for ws in product(*(row[1:] for row in rows))]
                for high in (0,1):
                    assert extreme(m,rows,high)[0]==(max if high else min)(vals)
    print("fractional extremum checks",8*2*8*2)


def roots():
    for graph in (nx.cycle_graph(3),nx.wheel_graph(7)):
        all_ind = list(allsets(graph))
        z = len(all_ind)
        d = sum(0 not in row for row in all_ind)
        g = nx.disjoint_union_all([graph]*5)
        v = [i*len(graph) for i in range(5)]
        for repeat in (False,True):
            h = paths(g,(v,v[:1],v[:1]*4)) if repeat else contacts(graph,0,5,4)
            abc = a,b,c = 5*d**5,(6 if repeat else 1)*d*z**4,(z-d)*z**4
            for inv in (0,1):
                j = 9*(h.n+3)+inv
                insist_failure("at most four",lambda:MixedTap(h.triples,j))
                s = FiveContacts(h.triples,j)
                x,y = s.absence
                assert x<=F(b,a+b+c)<=y and y-x<=WIDTH
                assert s.ratios.stats['distance']==4 and s.active.total()==5
                assert s.live.total()==1 and s.vacant.total()==1+5*repeat
                assert s.interval==(x,y) if not inv else s.interval==(1-y,1-x)
                if len(graph)==3:
                    e = ExactPaths(h.triples,j)
                    assert e.counts==((b,a+c) if inv else (a+c,b))
                    assert sum(r.size for r in e.rows if r.required>>s.orbit&1)==c
            print("n,repeat,A B C,ends,p",len(graph),repeat,abc,
                  float(x),float(y),float(F(b,a+b+c)))
    h = contacts(nx.cycle_graph(3),0,6,4)
    insist_failure("at most five",lambda:FiveContacts(h.triples,9*(h.n+3)))


def atlas():
    rng = Random(45630)
    n = no_active = 0
    for g in nx.graph_atlas_g():
        if not 1<=len(g)<=6:
            continue
        graph = JointRatios({v:set(g[v]) for v in g})
        hist = list(allsets(g))
        for v in g:
            other = rng.sample(sorted(set(g)-{v}),min(4,len(g)-1))
            mask = lambda:frozenset({v}|{u for u in other if rng.randrange(2)})
            a = Counter(mask() for _ in range(rng.randrange(5)))
            b = Counter([frozenset([v])])
            live = b.copy()
            for _ in range(8):
                d = mask()
                b[d] += 1
                if rng.randrange(2):
                    live[d] += 1
            lo,hi = enclosure(graph,v,a,b,live)
            x,y = (sum(k*sum(i.isdisjoint(d) for i in hist)
                       for d,k in row.items()) for row in (a,b))
            z = sum(k*sum(v in i and i.isdisjoint(d-{v}) for i in hist)
                    for d,k in live.items())
            assert lo<=F(y,x+y+z)<=hi and hi-lo<=WIDTH
            n+=1
            no_active+=int(not a)
    print("exact graph comparisons and no active cases",n,no_active)


def strip(n):
    g = nx.Graph()
    for i in range(n):
        g.add_edges_from(combinations(range(6*i,6*i+6),2))
        if i:
            g.add_edge(6*i-5,6*i)
    v = [6*(i*n//5)+2 for i in range(5)]
    def count(delete):
        a,b = 1,0
        for i in range(n):
            a,b = a+(5-int(6*i+2 in delete))*(a+b),a+b
        return a+b
    a,b = 3*count(v),count(v[:1])
    p = F(b,a+count([]))
    h = paths(g,(v,(),()),free_tail=2)
    s = FiveContacts(h.triples,9*(h.n+3))
    touch = [set() for _ in s.orbits]
    for i,j in s.delete:
        touch[j].add(i)
    cut,_ = orbit_cut(s.adj,s.disabled,touch)
    lo,hi = s.absence
    assert cut.bit_count()>=4*n and lo<=p<=hi and hi-lo<=WIDTH
    assert s.ratios.stats['distance']==4
    print("strip,labels,cut,lo,p,hi",n,len(h.triples),cut.bit_count(),
          float(lo),float(p),float(hi),s.ratios.stats)


if __name__=="__main__":
    print("regular ends,error",*map(float,certificate()))
    fractional()
    roots()
    atlas()
    for n in (5,20,80):
        strip(n)
