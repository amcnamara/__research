"""Repeated legal suffixes, direct ternary counts and all-mask stresses."""
from collections import Counter,defaultdict
from fractions import Fraction as F

import networkx as nx

from check_the_two_unit_layers_at_five_prism_contacts import (
    ExactPaths,PathSampler,allsets,direct,grid,insist_failure,orbit_cut,paths,strip)
from check_two_untouched_targets_at_seven_prism_contacts import masks,brief
from check_six_path_contacts_at_two_closed_prism_endpoints import services
from intersecting_closed_prism_probabilities_at_eight_contacts import Missed,WIDTH,intervals
from keeping_the_paths_away_from_the_prism_marker import ring,signed
from six_contacts_with_an_untouched_closed_prism_endpoint import Unit
from two_untouched_targets_at_seven_prism_contacts import BothFree
from check_the_margin_at_six_prism_contacts_by_direct_elimination import (
    HIGH,LOW,envelope,incidence)

def f(x,k):
    return 1-(1+k*x**8)/(1+2*x**5+k*x**8*(1+2*x))
def line(x):
    return 2*(x-x**5)*x**8,1+2*x**5,(1+2*x)*x**8
def calibrated():
    lo,hi=envelope(LOW,80)[1],envelope(HIGH,80)[0]
    for upper,lower in [(F(63817,10**6),F(733908,10**6)),(lo,hi)]:
        u,v=1/(1+upper),1/(1+lower)
        a,b,c=line(u)
        d,e,g=line(v)
        assert c*e>b*g
        # The derivative ratio decreases, crossing between 1 and 2.
        assert a*(e+g)**2>d*(b+c)**2 and a*(e+2*g)**2<d*(b+2*c)**2
        gap=lambda k:f(u,k)-f(v,k)
        assert gap(1)<gap(2)<F(497,1000)
        # A single linear upper tangent for f(u) and chord lower for f(v).
        x=F(8,5)
        assert all(f(u,x)+(t-x)*a/(b+c*x)**2-f(v,t)<F(498,1000) for t in [1,2])
        print("endpoint XORs, gap",float(f(u,2)),float(f(v,2)),float(gap(2)))

def paired(root):
    g=nx.Graph([(0,1)])
    centers=[]
    for j in range(10):
        r=nx.complete_bipartite_graph(2,5)
        n=len(g)
        g.add_edges_from((n+i,n+k) for i,k in r.edges())
        g.add_edge(j%2,root+n)
        centers.append(root+n)
    h=ring(g,centers[:8],[1])
    a,b=35,33 if root==0 else 19
    truth=Counter()
    for active in [0,1]:
        truth[active,0,0,0,0]=(active+1)*b**(8*active)*a**(10-8*active)
        for t in [0,1]:
            truth[active,0,0,t,1-t]=(active+1)*b**(5+4*active)*a**(5-4*active)
    got,width=incidence(h)
    assert got==truth
    prob=f(F(b,a),2)
    assert F(sum(z for k,z in truth.items() if k[3] or k[4]),truth.total())==prob
    for inv in (0,1):
        mark=9*(h.n+3)+1-inv
        insist_failure("at most seven",lambda: BothFree(h.triples,mark))
        insist_failure("degree-five",lambda: PathSampler(h.triples,mark))
        m=Missed(h.triples,mark)
        assert m.keys=={frozenset():1,m.contacts:2}
        assert all(l<=1-prob<=u for l,u in m.choices)
        split=signed(h,inv)
        p=PathSampler(h.triples,mark,epsilon=None)
        assert p.both.mass==truth.total()
        for row in p.both.rows:
            word=p.lift_if_legal(row,tuple(x for x,y in row.ranges),row.required)
            assert services(split,word,False)[split.program.marker]==row.bit
    print("4+4",len(h.triples),root,width,float(prob),brief(m.choices),flush=True)
    return prob


def runs(g,ids,z,exact):
    h=paths(g,ids)
    assert list(g.edges())[0]==(0,1)
    address=9*(h.n+3*(1+len(sum(ids,()))))
    for bit in [0,1]:
        j=address+bit
        insist_failure("at most seven",lambda: BothFree(h.triples,j))
        p=Missed(h.triples,j)
        assert len(p.contacts)==8 and not set(p.ports)&p.contacts
        assert p.keys.total()==sum(masks(ids).values()) and p.keys.total()>len(p.keys)
        if z:
            q=F(z[0],sum(z))
            assert all(l<=q<=u for l,u in p.choices)
            assert p.interval[0]<=(1-q if bit else q)<=p.interval[1]
        if exact:
            a,b=ExactPaths(h.triples,j).counts
            assert a+b==sum(z) and (a if bit else b)==z[0]
        assert p.absence[1]-p.absence[0]<=WIDTH
    touch=defaultdict(set)
    for path,v in p.delete:
        touch[v].add(path)
    return p,orbit_cut(p.adj,p.disabled,touch)[0].bit_count()


def repeats():
    ids=((2,8,4),(3,6,9),(7,4,5))
    for graph in [nx.cycle_graph(10),nx.Graph([(0,1),(0,2),(1,3),(4,5),(6,7),(7,8),(8,9)])]:
        z=direct(graph,ids)
        p,_=runs(graph,ids,z,True)
        print("repeated",z,p.keys.total(),len(p.keys),brief(p.choices))
    for graph,row,msg in [
            (nx.cycle_graph(10),((0,8,4),(3,6,9),(7,4,5)),"missed"),
            (nx.cycle_graph(11),((2,8,4),(3,6,9),(7,10,5)),"at most eight"),
            (nx.complete_graph(10),ids,"degree")]:
        h=paths(graph,row)
        insist_failure(msg,lambda: Missed(h.triples,9*(h.n+30)))
def all_masks():
    # Arbitrary multiplicities to test the enclosure formula. These controls
    # do not require that the multiplicities come from suffixes.
    seen=Counter()
    for k,g in enumerate(nx.graph_atlas_g()):
        if len(g)!=7 or not g.size():
            continue
        g.add_nodes_from((7,8,9))
        v,w=max(g.edges(),key=lambda e: g.degree(e[0])+g.degree(e[1]))
        g.add_edges_from([(7,8),(8,9),(7,(v+2)%7),(9,(w+1)%7)])
        if max(dict(g.degree()).values())>6:
            continue
        front=frozenset(g)-{v,w}
        rr=Unit({i:set(g[i]) for i in g})
        sets=tuple(allsets(g))
        # Use every mask on the first graph of each endpoint degree pair.
        key=tuple(sorted([g.degree(v),g.degree(w)]))
        if seen[key]:
            continue
        seen[key]+=1
        weights={frozenset(i for j,i in enumerate(sorted(front)) if u>>j&1):1+(17*u+k)%23
                 for u in range(256)}
        a,b=[sum(n*sum(s.isdisjoint(mask|extra) for s in sets)
                 for mask,n in weights.items()) for extra in ({v,w},set())]
        choices=intervals(rr,front,(v,w),weights)
        assert all(l<=F(a,b)<=u for l,u in choices)
    print("all 256 deletions at",len(seen),"degree pairs",sorted(seen))


def grids():
    for n in (5,6,9,12,20):
        g=nx.Graph([(0,1)])
        g.add_edges_from(grid(n).edges())
        ids=((n,n-1,n*n-1),(2,n*n-n,n*n-3),(n*n-n-1,n-1,n*n-2))
        ref=None
        if n<=12:
            v,i,j,b=[sum(c*strip(n,key|e) for key,c in masks(ids).items())
                     for e in ({0,1},{1},{0},set())]
            assert i+j-v==b
            ref=v,i-v,j-v
        t,cut=runs(g,ids,ref,n<=6)
        assert cut>=(n//2)**2
        print("grid, labels, cut, deepest target, visits, true P00, intervals",
              n,len(t.source),cut,t.ratios.stats["deepest"],t.ratios.stats["visits"],
              float(F(ref[0],sum(ref))) if ref else None,brief(t.choices),flush=True)


if __name__=="__main__":
    calibrated()
    assert paired(0)-paired(2)>F(53,100)
    repeats()
    grids()
    all_masks()
