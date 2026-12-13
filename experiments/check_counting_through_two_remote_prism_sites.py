"""Literal small components and full-size arithmetic with directed rounding."""
from fractions import Fraction as F
from itertools import product
from math import floor,ceil,prod

import networkx as nx

from check_counting_by_insertion_with_four_steps_between_prism_flags import observed,Comb
from check_one_unattenuated_seven_from_numbered_prism_comparisons import (
    recover,RotationFactors,active_graph,marker_bounds,
)
from check_unit_degree_seven_at_a_both_absent_prism_rotation import whole
from two_remote_switches_at_a_numbered_prism_pair import (
    Probe,Query,Arms,Shape,estimate,
)


def prediction(job,*,terminal=None):
    """Outward bounds for a single source. The proof uses inward bounds."""
    src = job.source
    s = 1<<112
    if terminal is None:
        t = s*src.field.ratio*observed(tuple(src.graph.edges),src.root)
        low,high = floor(t),ceil(t)
        for _ in range(src.amplifier):
            low,high = s**6//(s+high)**5,-(-s**6//(s+low)**5)
    else:
        low,high = floor(s*terminal),ceil(s*terminal)
    plan,(v,o) = job.shape.plan()
    odds = [(low,high)]
    for half,kids in plan:
        n = s**(len(kids)+1)//(1+half)
        a = n//prod(s+odds[k][1] for k in kids)
        b = -(-n//prod(s+odds[k][0] for k in kids))
        odds.append((a,b))
    def price(j):
        tab = job.shape.arms.table(F(odds[v][j],s),F(odds[o][j],s))
        return sum(y for x,y in tab)/sum(x+y for x,y in tab)
    a,b = price(0),price(1)
    assert a<=b and b-a<F(1,1<<45)
    return a,b


def small():
    for arms in (Arms(0,2),Arms(1,2),Arms(2,2)):
        shape = Shape(arms,depth=0,first=1,wide=1,odd=1)
        job = Query(Probe(nx.cycle_graph(4),0,Comb((0,)),0),shape)
        n,m,u,t = job.size()
        cells = job.cells()
        g = nx.Graph(cells[:m])
        assert (len(g),g.number_of_edges(),len(cells)-m)==(n,m,u)
        # A private dummy leaf gives the two inactive fillings at a unary.
        for v, in cells[m:]:
            g.add_edge(v,len(g))
        tab = [[0,0] for _ in range(4)]
        for i,j,k,l in product((0,1),repeat=4):
            if i*j:
                continue
            banned = set(range(4))
            for r,b in enumerate((i,j,k,l)):
                if b:
                    banned.update(g[r])
            tab[k+2*l][int(not (i or j))] += whole(g.subgraph(set(g)-banned))
        p = F(sum(r[1] for r in tab),sum(map(sum,tab)))
        assert tab[1]==tab[2] and all(x and y for x,y in tab)
        lo,hi = prediction(job)
        assert lo<=p<=hi
        # Explicitly test the ratio of the joint-sector mass to the
        # naive product even at overlap one.
        r = F(tab[0][1]*tab[3][1],tab[1][1]*tab[2][1])
        assert (r==1)==(arms.overlap==0)
        assert r>=1
        for inv in (False,True):
            source = job.program(inv)
            assert source.inverted==inv
            triples,mark = recover(source)
            f = RotationFactors(triples,mark)
            w,a = active_graph(f)
            roots,_ = f.tables[f.at]
            z,h = [v for v in w if w[v]==1 and len(a[v])>6]
            assert len(a[z])==len(a[h])==7 and len(a[z]&a[h])==arms.overlap
            assert set(roots).isdisjoint(a[z]|a[h])
            assert n==len(w) and len(f.edges)==m and f.scalar==1
            assert sorted(f.weights.values())==[(1,1)]*(n-u)+[(2,1)]*u
            prior = marker_bounds(triples,mark).refined
            assert prior[0]<=p<=prior[1]
        print("materialized",arms.overlap,job.size(),"p",float(p),"joint factor",r,
              "prior width",float(prior[1]-prior[0]))


def full():
    src = Probe(nx.cycle_graph(4),0,Comb((0,)),0)
    for overlap in range(13):
        shape = Shape(Arms(overlap))
        job = Query(src,shape)
        lo,hi = shape.cut()
        assert hi-lo>F(500164,10**6)
        for terminal in (0,F(1,64),F(65,1000),F(73,100),F(7,8),1):
            l,h = prediction(job,terminal=terminal)
            assert l>=hi if terminal<F(1,2) else h<=lo
        if overlap in (0,12):
            print("comparison",overlap,float(lo),float(hi),float(hi-lo),"modules",job.size()[3])
    # Control changes can move the same two calibrated responses
    # below half. This does not imply an upper bound on other circuits.
    for arms in (Arms(0,11),Arms(11,11),Arms(12,adjacent=True),Arms(12,twins=True),
                 Arms(12,twins=True,adjacent=True)):
        job = Query(src,Shape(arms))
        x = prediction(job,terminal=F(65,1000))[1]
        y = prediction(job,terminal=F(73,100))[0]
        print("other",arms,"gap at most",float(x-y))
        assert x-y<F(1,2)
    for overlap in (0,12):
        for direction in (-1,1):
            prices = []
            def synthetic(job,trials):
                l,h = prediction(job)
                bias = F(1,4)+F(1,1<<20)
                prices.append((sum(job.size()[1:3]),trials))
                return (max(0,ceil((h-bias)*trials)) if direction<0
                        else min(trials,floor((l+bias)*trials)))
            z = estimate(nx.complete_graph(7),F(1,10),F(1,50),synthetic,overlap=overlap)
            assert abs(z-8)<F(4,5)
            m,t = max(prices)
            print("K7",overlap,direction,len(prices),float(z),"maximum cell digits",len(str(m)),
                  "trials",t)


if __name__=="__main__":
    small()
    full()
