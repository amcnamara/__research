"""A connected mixed prism whose full activity-two and clipped ground laws become disjoint in TV."""

from fractions import Fraction as F
from itertools import combinations
from math import comb
from random import Random

import networkx as nx

from check_mixed_private_gates_on_the_numbered_prism import refused,shape
from disjoint_name_pairs_at_the_original_planar_sat_floor import port_layout
from mixed_private_gates_from_received_prism_observations import PrivateGateShore
from perfect_matchings_in_received_exact_one_prism_ports import EmptyShore
from subcritical_draws_on_reversed_prism_activities import BranchShore, Cost
from two_unmeasured_sat_names_in_a_parsimonious_prism import GuardedPrism


def clusters(n):
    if n<5 or n%2==0:
        raise ValueError("odd clique size at least five required")
    edges=[(u,v,int(u<n//2<=v or (u,v)==(0,1))) for u,v in combinations(range(n),2)]
    for u in range(n):
        edges.extend((i,j,1) for i,j in combinations((u,n+3*u,n+3*u+1,n+3*u+2),2))
    m=len(edges)
    degrees=[n+2]*n+[3]*(3*n)
    needed=3+sum(d-1 for d in degrees)+2*m+4*n
    side=2*((needed+5)//6)
    job=GuardedPrism(None,*port_layout(4*n,[((u,0),(v,0)) for u,v,s in edges],side))
    old=list(job.prism.edges())
    color=nx.bipartite.color(job.prism)
    def active(e):
        return len(job.prism)+12*e+5*(1-color[old[e][0]])
    checks=list(job.checks[:-2*m])
    cursor=3+job.source_edges+m
    for k,(_,_,s) in enumerate(edges):
        a,b,x=job.checks[-2*m+2*k]
        c,d,y=job.checks[-2*m+2*k+1]
        right=active(cursor+k)
        checks.extend(((a,b,x),(c,right+6,y),(d,right+5,s)))
    cursor+=m
    last=2
    for u,d in enumerate(degrees):
        last+=d-1
        checks.append((active(last)+2,active(cursor+u)+3,1))
    job.spare=len(old)-needed
    job.probe=active(cursor)+4,1
    job.checks=tuple(checks)
    assert cursor+4*n==needed and len(job.checks)*2==len({v for a,b,_ in job.checks for v in (a,b)})
    return job,m


def counts(n,lam):
    """Exact mass of more than 27n/77 nonempty attached triangles."""
    total=passing=0
    for k in range((n+1)//2+1):
        mult=(comb(n//2,k)+comb((n+1)//2,k)-
              (comb(n//2-2,k-2) if k>=2 else 0)) if k else 1
        common=mult*lam**k*2**comb(n-k,2)*8**k
        total+=common*(64+24*lam)**(n-k)
        for j in range(n-k+1):
            if j*77>27*n:
                passing+=common*comb(n-k,j)*64**(n-k-j)*(24*lam)**j
    return total,F(passing,total)


def run(n):
    job,m=clusters(n)
    l,o,t=shape(job)
    refused("activity exceeds one",PrivateGateShore,l,o,t)
    law=BranchShore(l,o,t)
    try:
        BranchShore(l,o^((1<<l.n)-1),t)
    except EmptyShore:
        pass
    else:
        raise AssertionError("the inactive shore survived")
    assert len(law.trace)==m and len(law.frame)==4*n
    assert law.scalar*law.kernel.scale==job.ground_factor*2**m
    assert all(x==2 for x in law.kernel.active.values())
    assert sum(len(t) for t in law.kernel.pairs.values())==2*m
    observed=nx.Graph()
    for u,adj in law.kernel.pairs.items():
        for v,(a,b,c,d) in adj.items():
            assert (a,b,c)==(2,1,1) and d in (0,1)
            observed.add_edge(u,v,s=1-int(d))
    roots=[v for v in observed if observed.degree(v)==n+2]
    assert len(roots)==n and observed.subgraph(roots).number_of_edges()==comb(n,2)
    assert set(roots)==set(range(n))
    inner=nx.subgraph_view(observed,filter_node=lambda v:v not in roots)
    groups=[tuple(g) for g in nx.connected_components(inner)]
    assert len(groups)==n
    for group in groups:
        assert len(group)==3 and all(observed.degree(v)==3 for v in group)
        assert all(observed[u][v]['s']==1 for u in group for v in observed[u])
        assert len({v for u in group for v in observed[u]}-set(group))==1
    for u,v in combinations(range(n),2):
        assert observed[u][v]['s']==int(u<n//2<=v or (u,v)==(0,1))
    rng=Random(9017+n)
    work=Cost()
    values=law.kernel.draw_exact(rng,work)
    draw=law.restore(values,rng)
    assert all((draw & a).bit_count()%2==b for _,a,b in t)
    raw=[((draw>>v)&1)^sign for v,sign in job.taps]
    flags=sum(any(values[v] for v in group) for group in groups)
    assert raw==[values[k] for k in range(4*n)]
    z,p=counts(n,2)
    _,prior=counts(n,1)
    print("clique, reversed sites, factors, count bits, hit, clipped, gap, one word",
          n,len(values),m,(job.ground_factor*z).bit_length(),float(p),float(prior),
          float(p-prior),flags,work.calls)
    if n>=21:
        assert p-prior>F(1,2)


if __name__=="__main__":
    for size in (5,7,11,15,21):
        run(size)
