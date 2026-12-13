"""Independent sums over actual suffixes, enabled independent sets and row masks."""
from collections import Counter,defaultdict
from fractions import Fraction as F
from random import Random

import networkx as nx

from check_the_two_unit_layers_at_five_prism_contacts import (
    ExactPaths,FiveClosed,PathSampler,allsets,direct,grid,insist_failure,
    orbit_cut,paths,strip)
from six_contacts_with_an_untouched_closed_prism_endpoint import (
    Untouched,Unit,WIDTH,compare)
from six_path_contacts_at_two_closed_prism_endpoints import join
from two_closed_endpoints_beside_five_prism_contacts import L,U,R


def old_box():
    # The former test allowed different weights but the same fixed support.
    # Budgeting spread on the occupied alternatives also removes these two
    # corners; other choices still break this simplified test.
    for h,r,low,flag in [
            (5,9015,(F(1,32),F(7,32)),False),
            (6,9244,(F(1,16),F(7,16)),False),
            (5,8800,(L,U),True)]:
        r=F(r,10000)
        gaps=[]
        for keep in (1,min(1,(low[1]/low[0])/(U/L))):
            p=r/(r+R**h*keep*(1-r))
            gaps.append(1/(1+2*L*p+low[0]*(1-p))-1/(1+2*U*r+low[1]*(1-r)))
        assert gaps[0]>F(1,2) and (gaps[1]>F(1,2))==flag
        print("relaxation only, outside contacts and widths",h,*map(float,gaps))


def labels(g,ids,ref,exact):
    assert list(g.edges())[0]==(0,1)
    h=paths(g,ids)
    assert len(set(sum(ids,())))==6
    for sign in [0,1]:
        j=9*(h.n+3*(1+len(sum(ids,()))))+sign
        insist_failure("at most five",lambda: FiveClosed(h.triples,j))
        if max(dict(g.degree()).values())>=6:
            insist_failure("degree-five",lambda: PathSampler(h.triples,j))
        t=Untouched(h.triples,j)
        assert t.keys.total()==1+2*(len(ids[2])+1)
        assert len(t.contacts-set(t.ports))==len(set(sum(ids,()))-{0,1})
        if exact:
            old=ExactPaths(h.triples,j)
            a,b=old.counts
            # Endpoint order in the recovered graph need not be 0,1.
            singles=[sum(row.size for row in old.rows if row.required>>i&1)
                     for i in t.ports]
            assert (a if sign else b)==ref[0] and sorted(singles)==sorted(ref[1:])
            assert a+b==sum(ref)
        if ref:
            x=F(ref[0],sum(ref))
            assert t.absence[0]<=x<=t.absence[1]
            assert t.interval[0]<=(1-x if sign else x)<=t.interval[1]
        assert t.absence[1]-t.absence[0]<=WIDTH
    touch=defaultdict(set)
    for path,v in t.delete:
        touch[v].add(path)
    cut=orbit_cut(t.adj,t.disabled,touch)[0].bit_count()
    return len(h.triples),cut,t


def cases():
    wheel=nx.wheel_graph(8)
    wheel.remove_edge(0,7)
    for g,ids,want in [
            (nx.Graph([(0,1),(0,2),(3,4),(5,6)]),((1,3,5),(2,),(4,5,6)),(56,38,38)),
            (nx.Graph([(0,1),(0,2),(1,3),(4,5),(6,7)]),((2,4,6),(3,),(5,6,7)),(94,56,67)),
            (wheel,((0,3,5),(2,),(4,6,5)),(89,10,38)),
            (wheel,((7,3,5),(2,),(4,6,5)),(75,14,38))]:
        assert direct(g,ids)==want
        m,cut,t=labels(g,ids,want,True)
        assert len(t.keys)==8 and t.keys.total()==9
        print("labels, multiplicities, joint vacancy interval",m,want,*map(float,t.absence))
    for g,ids,msg in [(wheel,((0,3,5),(2,),(4,1,5)),"untouched"),
                       (wheel,((0,3,5),(2,),(4,6,7)),"at most six"),
                       (nx.complete_graph(8),((0,3,5),(2,),(4,6,5)),"degree")]:
        h=paths(g,ids)
        insist_failure(msg,lambda: Untouched(h.triples,9*(h.n+24)))


def placement():
    # The same two signals used when both endpoints were touched. Give
    # endpoint zero no path contact, with five passive centers in its place.
    g=nx.complete_bipartite_graph(2,5)
    for root,D in [(0,33),(2,19)]:
        h=nx.Graph([(0,1)])
        h.add_nodes_from(range(2,7))
        for star in range(7):
            for _ in range(5 if star<2 else 6):
                ids={w:j for j,w in enumerate(g,len(h))}
                h.add_edge(star,ids[root])
                h.add_edges_from((ids[a],ids[b]) for a,b in g.edges())
        t=join(h,range(1,7))
        Z=35
        a=Z**40
        b=Z**10*(Z**6+D**6)**5
        c=Z**5*D**5*(Z**6+D**6)**5
        counts=(a+b,Z**35*D**5+2*c)
        for inv in (0,1):
            j=9*(t.n+3)+1-inv
            m=Untouched(t.triples,j)
            assert m.keys==Counter({frozenset():1,m.contacts:1})
            exact=PathSampler(t.triples,j,epsilon=None)
            assert tuple(s.mass for s in exact.sectors)==counts[::1-2*inv]
            assert m.absence[0]<=F(counts[0],sum(counts))<=m.absence[1]
        print("labels, vacancy signal, absent pair, interval",
              len(t.triples),D,float(F(counts[0],sum(counts))),*map(float,m.absence))


def atlas():
    rng=Random(136807)
    by_size=Counter()
    for g in nx.graph_atlas_g():
        if len(g)<2:
            continue
        rr=Unit({v:set(g[v]) for v in g})
        sets=tuple(allsets(g))
        for i,(v,w) in enumerate(g.edges()):
            ports={v,w}
            front=frozenset(set(g)-({v} if i%2==0 else ports))
            weights=Counter({frozenset():1,front:2})
            for _ in range(6):
                weights[frozenset(j for j in front if rng.randrange(2))]+=1
            l,u=compare(rr,front,(w,v),weights)
            a,b=[sum(n*sum(s.isdisjoint(key|extra) for s in sets)
                     for key,n in weights.items()) for extra in (ports,set())]
            assert l<=F(a,b)<=u and u-l<=WIDTH
            by_size[len(front)]+=1
    print("atlas through seven by support size",sorted(by_size.items()))


def grids():
    for n in (5,6,9,12,20):
        g=nx.Graph([(0,1)])
        g.add_edges_from(grid(n).edges())
        idx=n-1 if n%2==0 else 0
        ids=((idx,n*n-1),(2*n-1,n*n-n),(n*n-n-1,idx,n*n-2))
        ref=None
        if n<=12:
            keys=[set()]+[set(row)|set(ids[2][j:]) for row in ids[:2] for j in range(4)]
            v,i,j,b=[sum(strip(n,key|e) for key in keys)
                     for e in ({0,1},{1},{0},set())]
            assert i+j-v==b
            ref=v,i-v,j-v
        m,cut,t=labels(g,ids,ref,n<=6)
        assert cut>=(n//2)**2
        print("grid, labels, old cut, visits, strip vacancy, interval",n,m,cut,
              t.ratios.stats["visits"],float(F(ref[0],sum(ref))) if ref else None,
              *map(float,t.absence))


if __name__=="__main__":
    old_box()
    cases()
    placement()
    grids()
    atlas()
