"""Compare the core mixture to connected graphs and signed synthetic probes."""
from fractions import Fraction as F
from math import floor,ceil,prod
from itertools import product

import networkx as nx

from check_counting_by_insertion_with_four_steps_between_prism_flags import observed,Comb
from check_one_unattenuated_seven_from_numbered_prism_comparisons import (
    recover,RotationFactors,active_graph,marker_bounds,
)
from check_unit_degree_seven_at_a_both_absent_prism_rotation import exact
from counting_from_one_exception_beside_a_numbered_prism_pair import Probe,Query,Shape,estimate


def prediction(job,*,terminal=None):
    src = job.source
    s = 1<<112
    if terminal is None:
        t = s*src.field.ratio*observed(tuple(src.graph.edges),src.root)
        a,b = floor(t),ceil(t)
        for _ in range(src.amplifier):
            a,b = s**6//(s+b)**5,-(-s**6//(s+a)**5)
    else:
        a,b = floor(s*terminal),ceil(s*terminal)
    # Every row here is for one terminal value, rounded outwards.
    rows,roots = job.shape.plan()
    odds = [(a,b)]
    for half,kids in rows:
        n = s**(len(kids)+1)
        lo = n//((1+half)*prod(s+odds[j][1] for j in kids))
        hi = -(-n//((1+half)*prod(s+odds[j][0] for j in kids)))
        odds.append((lo,hi))
    pairs = [[F(w,s) for w in odds[j]] for j in roots]
    x,y,z = pairs
    q = job.shape.membership
    return q(x[1],y[1],z[0]),q(x[0],y[0],z[1])


def small():
    for shared in (False,True):
        shape = Shape(shared,depth=1,first=1,wide=2,odd=1)
        job = Query(Probe(nx.cycle_graph(4),0,Comb((0,)),0),shape)
        n,m,u,t = job.size()
        cells = job.cells()
        x,y = cells[0]
        z = cells[1][1]
        assert cells[1][0]==x
        g = nx.Graph(e for e in cells if len(e)==2)
        assert len(g)==n and g.number_of_edges()==m and len(cells)==m+u
        g.remove_edges_from(cells[:2+shared])
        for v, in cells[m:]:
            g.add_edge(v,len(g))
        sectors = [exact(g.subgraph(nx.node_connected_component(g,v)),v) for v in (x,y,z)]
        table = [[0,0],[0,0]]
        for i,j,k in product((0,1),repeat=3):
            if i*j or i*k or (shared and j*k):
                continue
            table[k][int(not i and not j)] += sectors[0][i]*sectors[1][j]*sectors[2][k]
        denominator = sum(map(sum,table))
        p = F(table[0][1]+table[1][1],denominator)
        assert (table[1][0]==0)==shared
        assert p==shape.membership(*(F(b,a) for a,b in sectors))
        lo,hi = prediction(job)
        assert lo<=p<=hi
        for inv in (False,True):
            source = job.program(inv)
            assert source.inverted==inv
            triples,mark = recover(source)
            f = RotationFactors(triples,mark)
            w,a = active_graph(f)
            roots,_ = f.tables[f.at]
            z, = [v for v in w if w[v]==1 and len(a[v])>6]
            assert len(a[z])==7+2*shared and len(set(roots)&a[z])==1+shared
            assert n==len(w) and len(f.edges)==m and f.scalar==1
            assert sorted(f.weights.values())==[(1,1)]*(n-u)+[(2,1)]*u
            prior = marker_bounds(triples,mark).refined
            assert prior[0]<=p<=prior[1]
        print("materialized",shared,job.size(),"membership",float(p),"old width",float(prior[1]-prior[0]))


def full():
    for shared in (False,True):
        shape = Shape(shared)
        q = Query(Probe(nx.cycle_graph(4),0,Comb((0,)),0),shape)
        lo,hi = shape.cut()
        assert hi-lo>F(500645 if shared else 500143,10**6)
        print("comparison",shared,float(lo),float(hi),float(hi-lo),"modules",q.size()[3])
        for terminal in (0,F(1,64),F(65,1000),F(73,100),F(7,8),1):
            low,high = prediction(q,terminal=terminal)
            assert low>=hi if terminal<F(1,2) else high<=lo
        for direction in (-1,1):
            prices = []
            def synthetic(job,trials):
                l,h = prediction(job)
                assert h-l<F(1,1<<45)
                bias = F(1,4)+F(1,1<<20)
                prices.append((sum(job.size()[1:3]),trials))
                return (max(0,ceil((h-bias)*trials)) if direction<0
                        else min(trials,floor((l+bias)*trials)))
            z = estimate(nx.complete_graph(7),F(1,10),F(1,50),synthetic,shared=shared)
            assert abs(z-8)<F(4,5)
            m,t = max(prices)
            print("K7",direction,len(prices),float(z),"maximum cell digits",len(str(m)),"trials",t)


if __name__=="__main__":
    small()
    full()
