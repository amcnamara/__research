"""Exact label census, forced contacts and unrestricted deletion controls."""
from collections import Counter
from itertools import combinations
from random import Random

import networkx as nx

from check_the_depth_needed_for_five_mixed_prism_contacts import frame
from check_vacancy_ratios_at_four_prism_orbits import (
    ExactPaths,allsets,insist_failure,paths)
from exact_counts_from_competing_prism_path_bounds import orbit_cut
from two_closed_orbits_beside_four_prism_contacts import (
    ClosedMarker,F,FourContacts,JointRatios,MixedTap,SOLO,WIDTH,
    all_markers,certificate,compare)


def check(h,j,abc):
    for step in (0,1):
        idx = 9*(h.n+j)+step
        m = all_markers(h.triples,idx)
        assert isinstance(m,ClosedMarker)
        a,b = m.ports
        insist_failure("free closed",lambda:FourContacts(h.triples,idx))
        insist_failure("one moving",lambda:MixedTap(h.triples,idx))
        exact = ExactPaths(h.triples,idx)
        x,y = [sum(row.size for row in exact.rows if row.required>>i&1)
               for i in (a,b)]
        p,q = exact.counts
        assert (p if step else q,x,y)==abc and (q if step else p)==x+y
        lo,hi = m.interval
        assert lo<=F(q,p+q)<=hi and hi-lo<=WIDTH
    print("both signs,counts,interval",abc,tuple(map(float,m.absence)))


def settings():
    for extra,second in ((((0,2),(1,2)),(19,10)),(((0,2),(1,3)),(21,11))):
        for ids,abc in [
                (((2,3,4,5),(2,3),(4,5,2)),(31,23,23)),
                (((2,3,4,5),(3,4),(5,4,2)),(29,19,second[0])),
                (((2,3,0,1),(3,1),(0,1,2)),(13,5,2)),
                (((2,3,0),(0,3),(0,3,2)),(13,2,second[1]))]:
            g = nx.Graph([(0,1),*extra])
            g.add_nodes_from(sorted(set(sum(ids,()))))
            check(paths(g,ids),3*(1+len(sum(ids,()))),abc)


def atlas():
    n = Counter()
    rng = Random(194441)
    for g in nx.graph_atlas_g():
        if not 2<=len(g)<=6:
            continue
        r = JointRatios({v:set(g[v]) for v in g})
        hist = list(allsets(g))
        for e in g.edges():
            end = set(e)
            contacts = frozenset(rng.sample(sorted(g),min(4,len(g))))
            keys = Counter([frozenset(),contacts])
            for _ in range(7):
                keys[frozenset(i for i in contacts if rng.randrange(2))]+=1
            lo,hi = compare(r,contacts,e,keys)
            a,b = [sum(m*sum(row.isdisjoint(d|extra) for row in hist)
                       for d,m in keys.items()) for extra in (end,set())]
            assert lo<=F(a,b)<=hi and hi-lo<=WIDTH
            n[len(contacts-end)]+=1
    print("all supplied keys, edges by other contacts",n)


def census():
    for perm in ((1,0,2),(1,2,0)):
        for g,ids,total in [
            (nx.empty_graph(4),((0,1,2,3),(0,1),(2,3)),[294,72,120,0]),
            (nx.Graph([(0,1),(0,2),(1,3)]),((2,3),(1,),(0,2,3)),[279,54,180,27])]:
            h = paths(g,ids,perm)
            count = [0]*4
            for j in range(len(h.triples)):
                m = all_markers(h.triples,j)
                if isinstance(m,ClosedMarker):
                    insist_failure("free closed",lambda:FourContacts(h.triples,j))
                    try:
                        MixedTap(h.triples,j)
                    except ValueError as e:
                        assert "expected absence" in str(e) or "one moving" in str(e)
                    else:
                        raise AssertionError("prior mixed reader reached a closed marker")
                    count[1+len(m.ports)]+=1
                else:
                    count[int(isinstance(m,MixedTap))]+=1
                a,b = ExactPaths(h.triples,j).counts
                l,u = m.interval
                assert l<=F(b,a+b)<=u and (u-l)/2+F(2,4096)<F(2495,10000)
            assert count==total
            print("permutation,labels,paths/mixed/solo/edge",perm,len(h.triples),count)


def disabled():
    g = nx.disjoint_union_all([nx.cycle_graph(3) for _ in range(5)])
    h = frame(g,[0,3,6,9])
    # Test the doubled link position, a disabled/live contact, and a
    # labelled occurrence on the disabled moving orbit itself.
    for j in (3*(1+4+15),3*(1+4+15+1),3*(1+4+15)+1):
        idx = 9*(h.n+j)
        m = all_markers(h.triples,idx)
        assert m.disabled.bit_count()==1
        a,b = ExactPaths(h.triples,idx).counts
        assert m.interval[0]<=F(b,a+b)<=m.interval[1]
        print("link",j,type(m).__name__,len(getattr(m,"ports",())),a,b)
    large = paths(nx.complete_graph(8),((0,),(1,),(2,)))
    insist_failure("degree",lambda:all_markers(large.triples,9*(large.n+12)))
    many = paths(nx.cycle_graph(6),((0,1,2),(3,),(4,)))
    insist_failure("at most four",lambda:all_markers(many.triples,9*(many.n+18)))


def strip(n):
    g = nx.Graph()
    for i in range(n):
        g.add_edges_from(combinations(range(6*i,6*i+6),2))
        if i:
            g.add_edge(6*i-5,6*i)
    # Both measured endpoints have five neighbors other than one another.
    e = 6*(n//2)-5,6*(n//2)
    assert g.has_edge(*e) and all(g.degree(v)==6 for v in e)
    contacts = [6*(i*n//4)+2 for i in range(4)]
    def count(gone):
        a,b = 1,0
        for i in range(n):
            x = sum(6*i+j not in gone for j in range(2,6))
            a,b = (1+x)*(a+b)+a*(6*i not in gone),(a+b)*(6*i+1 not in gone)
        return a+b
    def mass(d):
        return count(d)+3*count(d|set(contacts))
    target = F(mass(set(e)),mass(set()))
    h = paths(g,(contacts,(),()),free_tail=2)
    j = 3*(1+4+list(g.edges()).index(e))
    m = all_markers(h.triples,9*(h.n+j))
    assert isinstance(m,ClosedMarker) and len(m.ports)==2
    assert set(m.ports).isdisjoint(m.contacts)
    touch = [set() for _ in m.orbits]
    for i,v in m.delete:
        touch[v].add(i)
    cut,_ = orbit_cut(m.adj,m.disabled,touch)
    l,u = m.interval
    assert cut.bit_count()>=4*n and l<=target<=u and u-l<=WIDTH
    print("strip,labels,cut,lo,p,hi",n,len(h.triples),cut.bit_count(),
          float(l),float(target),float(u),m.ratios.stats)


if __name__=="__main__":
    certificate()
    print("two and one widths",float(WIDTH),float(SOLO))
    settings()
    disabled()
    for n in (4,16,64):
        strip(n)
    atlas()
    census()
