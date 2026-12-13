"""Check the refined bound on untouched neighbors, repeated keys and thick graph grids."""
from collections import Counter,defaultdict
from fractions import Fraction as F

import networkx as nx

from check_the_two_unit_layers_at_five_prism_contacts import (
    ExactPaths,PathSampler,allsets,direct,grid,insist_failure,orbit_cut,paths,strip)
from joint_interval_for_two_untouched_prism_targets import K,VACANCIES,WIDTH,verify
from six_contacts_with_an_untouched_closed_prism_endpoint import (
    HULL,Unit,Untouched,ratio)
from two_untouched_targets_at_seven_prism_contacts import (
    BothFree,bounds,compare,geometric)
from vacancy_intervals_with_an_untouched_prism_endpoint import XC


def former():
    # A relaxation only. Use a pair of rows each assigning the same odds
    # interval to both endpoints. Geometric and unilateral references agree.
    # r is the odds weight of the high-vacancy row in the upper quotient.
    for k1,k2,r in [
            (XC[1],XC[0],F(94,6)),
            (tuple(1/(1+j) for j in HULL[0][::-1]),
             tuple(1/(1+j) for j in HULL[1][::-1]),F(1735,1000))]:
        (p,q),(a,b)=k1,k2
        assert (p,q) not in VACANCIES or (a,b) not in VACANCIES
        # With equal endpoint vacancies x the numerator term is x,
        # the denominator term 2-x. Ratio r applies after (2-q)/(2-b).
        u=r*(2-b)/(2-q)
        top=(q*u+b)/((2-q)*u+2-b)
        bottom=(p*u+K*a)/((2-p)*u+K*(2-a))
        assert top-bottom>F(1,2)
        print("relaxed only, old gap",float(top-bottom))


def prior(g,contacts,keys,v,w):
    # Extend only the contact budget. The old one-reference and the
    # geometric comparison share one interval per endpoint and per key.
    rr=Unit({j:set(g[j]) for j in g})
    rows=[([],[]) for _ in range(3)]
    for f,n in keys.items():
        ll,uu=bounds(rr,contacts,f,w)
        rr0,tt=bounds(rr,contacts,f,v)
        for k in (0,1):
            # Old free slot and other endpoint stopping tests.
            p=rr.probe(v,f|{w},'free')[k]
            q=rr.probe(w,f|{v},'free')[k]
            a=rr.probe(v,f|{w},'other')[1-k]
            b=rr.probe(w,f|{v},'other')[1-k]
            rows[0][k].append((p,1+p*b,n*ll,n*uu))
            rows[1][k].append((q,1+q*a,n*rr0,n*tt))
            # Intersect the two available odds estimates at each end
            # before comparing geometric weights.
            l=(min if k==0 else max)(a,1/p-1)
            u=(min if k==0 else max)(b,1/q-1)
            rows[2][k].append((1,1+l+u,
                               n*geometric(ll/(1+l),rr0/(1+u),False),
                               n*geometric(uu/(1+l),tt/(1+u),True)))
    return tuple((ratio(lo,False),ratio(hi,True)) for lo,hi in rows)


def masks(ids):
    rows=[frozenset()]
    for allowed in ids[:2]:
        rows.extend(frozenset(allowed+ids[2][j:]) for j in range(len(ids[2])+1))
    return Counter(rows)


def brief(out):
    return [(round(float(l),7),round(float(u),7)) for l,u in out]


def labels(g,ids,ref,full):
    h=paths(g,ids)
    assert list(g.edges())[0]==(0,1)
    assert len(set(sum(ids,())))==7
    for sign in [0,1]:
        j=9*(h.n+3*(1+len(sum(ids,()))))+sign
        insist_failure("at most six",lambda: Untouched(h.triples,j))
        if max(dict(g.degree()).values())>=6:
            insist_failure("degree-five",lambda: PathSampler(h.triples,j))
        t=BothFree(h.triples,j)
        assert len(t.keys)==8 and t.keys.total()==9
        assert len(t.contacts)==7 and not set(t.ports)&t.contacts
        if full:
            old=ExactPaths(h.triples,j)
            a,b=old.counts
            singles=[sum(row.size for row in old.rows if row.required>>i&1)
                     for i in t.ports]
            assert (a if sign else b)==ref[0] and sorted(singles)==sorted(ref[1:])
            assert a+b==sum(ref)
        if ref:
            x=F(ref[0],sum(ref))
            assert all(lo<=x<=hi for lo,hi in t.choices)
            assert t.interval[0]<=(1-x if sign else x)<=t.interval[1]
        assert t.absence[1]-t.absence[0]<=WIDTH
    touch=defaultdict(set)
    for path,v in t.delete:
        touch[v].add(path)
    cut=orbit_cut(t.adj,t.disabled,touch)[0].bit_count()
    return len(h.triples),cut,t


def small():
    g=nx.Graph([(0,1),(0,2),(1,3),(4,5),(6,7),(7,8)])
    rim=nx.cycle_graph(9)
    wheel=nx.wheel_graph(9)
    wheel.remove_edges_from([(0,7),(0,8)])
    for graph,ids in [
            (g,((2,4,6),(3,8),(5,6,7))),
            (g,((2,3,4),(5,6),(7,3,8))),
            (rim,((2,8,4),(3,6),(7,4,5))),
            (wheel,((2,8,4),(3,6),(7,4,5)))]:
        z=direct(graph,ids)
        m,_,t=labels(graph,ids,z,True)
        old=prior(graph,frozenset(range(2,9)),masks(ids),0,1)
        assert all(l<=F(z[0],sum(z))<=u for l,u in old)
        print("labels, counts, prior, new with acquired order",m,z,brief(old),brief(t.choices))
    for graph,ids,msg in [
            (rim,((0,8,4),(3,6),(7,4,5)),"untouched"),
            (rim,((0,1,4),(3,6),(7,4,5)),"untouched"),
            (nx.cycle_graph(10),((2,8,4),(3,6),(7,9,5)),"at most seven"),
            (nx.complete_graph(9),((2,8,4),(3,6),(7,4,5)),"degree")]:
        h=paths(graph,ids)
        insist_failure(msg,lambda: BothFree(h.triples,9*(h.n+27)))

def all_masks():
    # Arbitrary multiplicities to test the enclosure formula. These controls
    # do not require that the multiplicities come from suffixes.
    seen=Counter()
    for k,g in enumerate(nx.graph_atlas_g()):
        if len(g)!=7 or not g.size():
            continue
        g.add_nodes_from((7,8))
        v,w=max(g.edges(),key=lambda e: g.degree(e[0])+g.degree(e[1]))
        g.add_edges_from([(7,8),(7,(v+2)%7),(8,(w+1)%7)])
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
                 for u in range(128)}
        a,b=[sum(n*sum(s.isdisjoint(mask|extra) for s in sets)
                 for mask,n in weights.items()) for extra in ({v,w},set())]
        choices=compare(rr,front,(v,w),weights)
        assert all(l<=F(a,b)<=u for l,u in choices)
    print("all 128 deletions at",len(seen),"degree pairs",sorted(seen))


def grids():
    for n in (5,6,9,12,20):
        g=nx.Graph([(0,1)])
        g.add_edges_from(grid(n).edges())
        ids=((n,n-1,n*n-1),(2,n*n-n),(n*n-n-1,n-1,n*n-2))
        ref=None
        if n<=12:
            v,i,j,b=[sum(c*strip(n,key|e) for key,c in masks(ids).items())
                     for e in ({0,1},{1},{0},set())]
            assert i+j-v==b
            ref=v,i-v,j-v
        m,cut,t=labels(g,ids,ref,n<=6)
        assert cut>=(n//2)**2
        print("grid, labels, cut, deepest target, visits, true P00, intervals",
              n,m,cut,t.ratios.stats["deepest"],t.ratios.stats["visits"],
              float(F(ref[0],sum(ref))) if ref else None,brief(t.choices),flush=True)


if __name__=="__main__":
    verify()
    former()
    small()
    grids()
    all_masks()
