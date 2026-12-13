"""Finite paired prices for genuine short arms and a complete regular source."""

from collections import Counter
from fractions import Fraction as F
from functools import cache
from math import ceil

import networkx as nx

from calibrating_a_bipartite_prism_with_only_six_terminal_slots import (
    LEFT,RIGHT,Open,ShortArm,Query,fields,settings,estimate,ratio,restore,cut,gain)
from check_a_both_absent_marker_after_the_exact_prism_pruning_stops import recover
from check_both_boundaries_of_bipartite_prism_chains import inspect
from check_tuning_the_opposite_shores_of_a_regular_bipartite_prism import inside,joined
from check_unit_degree_seven_at_a_both_absent_prism_rotation import certified
from two_bipartite_ports_at_a_seven_regular_prism_rotation import table,parameters
from unit_degree_seven_at_a_both_absent_prism_rotation import center


def setup():
    x,y = F(37265,100000),F(373,1000)
    assert parameters(3)[0]>x and (65+64*y)/(191+127*y)<y
    a,b = 1/(1+y),1/(1+x)
    c,d = 1/(1+b**6),1/(1+a**6)
    assert F(72,100)<a<b<c<d and c/b>F(119,100)
    assert d/a<(1+RIGHT)/(1+LEFT) and d**5<F(1,2)
    assert b**5/(1+RIGHT)<LEFT and c**5/(1+LEFT)>RIGHT
    assert (1+RIGHT)**-5<F(255,1000)<F(512,1000)<(1+LEFT)**-5
    print("R range, S range",*(float(x) for x in (a,b,c,d)),flush=True)
    for length in (3,6,70):
        for tau in (F(1,8),F(1,1000),F(1,1<<36)):
            for i in range(17):
                z = F(16+i,32)
                h = gain(length,z,tau)
                lo,hi = h.bounds()
                g = center(tau/512)/z
                assert g-tau/16<(1+hi)**-5<=(1+lo)**-5<g+tau/16
                assert h.slots()==5*h.order()+1


@cache
def spectrum(o):
    mult = Counter()
    for mask in inside(o.graph):
        k = sum(7-d-int(v==0) for v,d in o.graph.degree if (mask>>v)&1)
        mult[mask&1,k] += 1
    return mult


@cache
def vacancy(o,length):
    # Exact polynomial in the independent wire factor at a cut graph.
    r = fields(length)[0]
    counts = spectrum(o)
    maxpower = max(k for b,k in counts)
    z = [0,0]
    for (b,k),n in counts.items():
        z[b] += n*r.numerator**k*r.denominator**(maxpower-k)
    return F(z[0],sum(z))


def compact():
    # The final deletion can leave a lone open site. Count its mirrored
    # realizations using the full two-by-two matrix at every step.
    o = Open(nx.empty_graph(1))
    L = 3
    w = table(L,external=True)
    small = joined([q**6 for q in w])
    for b in [ShortArm(L,(i,)) for i in range(6)] + [gain(L,F(7,10),F(1,8))]:
        q = Query(o,b,0)
        chains,order,contacts = q.size()
        pairs = q.contacts()
        assert len(pairs)==contacts and max(max(u,v) for u,v in pairs)+1==order
        if len(b.digits)==1:
            f,g,x,y = inspect(*recover(q.program(bool(b.digits[0]&1))))
            assert len(g)==order and len(f.tables)==contacts
        m = w
        for j in reversed(b.digits):
            m = joined([z**j*s**(5-j)*a for z,s,a in zip(w,small,m)])
        total = [s*a**5 for s,a in zip(small,m)]
        p = F(total[0],sum(total[:3]))
        u = vacancy(o,L)
        lo,hi = b.bounds()
        l,r = (1/(1+2*u/(1+x)**5) for x in (lo,hi))
        loss = chains*parameters(L)[1]
        assert l-loss<=p<=r+loss
        print("digits, chains, flags, contacts, coupled, independent",b.digits,
              chains,order,contacts,float(p),float(l),flush=True)


def ratio_checks():
    # Cut through a disconnected pair of seven-regular sources as well.
    for graph in (nx.complete_bipartite_graph(7,7),
                  nx.disjoint_union(nx.complete_bipartite_graph(7,7),nx.complete_bipartite_graph(7,7))):
        n = len(graph)
        length = 3
        r,s,_ = fields(length)
        z = (1+r**7)**n
        current = graph.copy()
        for x,y in graph.edges:
            sources = (cut(current,x,y,False),cut(current,y,x,False),cut(current,x,y,True))
            p,q,w = [restore(vacancy(o,length),r) for o in sources]
            value = ratio(p,q,w,r,s)
            assert F(1,2)<=value<=F(7,5)
            z *= value
            current.remove_edge(x,y)
        assert z==255**(n//14)
        print("order, edge cuts, exact count",n,graph.number_of_edges(),int(z),flush=True)


def synthetic():
    g = nx.complete_bipartite_graph(7,7)
    cfg = settings(14,F(1,20),F(1,100),None)
    tau,depth,cutoff,trials,reserve,length = cfg
    assert depth%2==0
    prices = []
    def ask(job,n):
        chains,order,cells = job.size()
        assert n==trials and job.levels==depth and chains<=reserve
        prices.append((chains,cells))
        u = vacancy(job.source,length)
        x,y = job.arm.bounds()
        lo = certified(u/(1+x)**5,depth)[0]
        hi = certified(u/(1+y)**5,depth)[1]
        assert 0<lo<=hi<1 and hi-lo<F(1,2**64)
        # Move the answer toward the threshold by the whole error budget.
        bias = F(1,4)+chains*F(1,4**length)+F(1,1024)
        return min(n,int(n*(lo+bias))) if lo<cutoff else max(0,ceil(n*(hi-bias)))
    z = estimate(g,F(1,20),F(1,100),ask)
    assert abs(z/255-1)<F(1,20)
    print("fixed errors, jobs, depth, length, largest order in contacts, estimate",
          len(prices),depth,length,max(x[1] for x in prices),float(z),flush=True)


if __name__=="__main__":
    setup()
    compact()
    ratio_checks()
    synthetic()
