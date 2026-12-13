"""Independent block counts on reduced connectors and biased arithmetic replays."""
from fractions import Fraction as F
from math import prod,floor,ceil

import networkx as nx

from check_a_both_absent_marker_after_the_exact_prism_pruning_stops import recover
from check_counting_by_insertion_with_four_steps_between_prism_flags import observed
from check_unit_degree_seven_at_a_both_absent_prism_rotation import exact
from degree_six_counts_from_prism_flags_four_steps_apart import Comb,Probe
from one_exposed_seven_reads_six_regular_counts import Attachment,bounds,estimate
from one_unattenuated_seven_at_the_measured_prism_edge import (
    RotationFactors,active_graph,eligible,
)


def interval(job):
    # Do not use the inward calibration routine to evaluate a received probe.
    g = job.source
    q = observed(tuple(g.graph.edges),g.root)
    s = 1<<120
    w = q*g.field.ratio*s
    a,b = floor(w),ceil(w)
    def step(row,half):
        l,h = zip(*row)
        z = s**(len(row)+1)//(1+half)
        return z//prod(s+v for v in h),-(-z//prod(s+v for v in l))
    for _ in range(g.amplifier):
        a,b = s**6//(s+b)**5,-(-s**6//(s+a)**5)
    pair = {5:(a,b),job.b:(a,b)}
    for _ in range(job.h-1):
        pair = {k:step((v,)*k,k!=5) for k,v in pair.items()}
    left,right = job.rows()
    x,y = step([pair[k] for k in left],0),step([pair[k] for k in right],int(not job.both))
    return F(s,s+x[1]+y[1]),F(s,s+x[0]+y[0])


def reduced():
    for k,both in ((12,False),(14,True)):
        j = Attachment(Probe(nx.cycle_graph(4),0,Comb((0,)),0),k,2,2,both)
        cells = j.cells()
        x,y = cells[0]
        g = nx.Graph(e for e in cells if len(e)==2)
        n,m,u,t = j.size()
        # A leaf reproduces both inactive completions of a unary cell.
        for e in cells:
            if len(e)==1:
                g.add_edge(e[0],len(g))
        assert len(g)==n+u and g.number_of_edges()==m+u
        g.remove_edge(x,y)
        odds = []
        for root in (x,y):
            a,b = exact(g.subgraph(nx.node_connected_component(g,root)),root)
            odds.append(F(b,a))
        p = 1/(1+sum(odds))
        l,h = interval(j)
        assert l<=p<=h
        for inv in (0,1):
            data = j.program(inv)
            assert data.inverted==inv
            f = RotationFactors(*recover(data))
            w,a = active_graph(f)
            assert f.scalar==1 and sum(w.values())==n-F(u,2)
            assert len(w)==n and sum(len(row) for row in a.values())==2*m
            assert sorted(f.weights.values())==[(1,1)]*(n-u)+[(2,1)]*u
            ports,_ = f.tables[f.at]
            ports = sorted(ports,key=lambda v:(w[v],len(a[v])),reverse=True)
            assert len(a[ports[0]])==7 and sum(w[v] for v in ports)==F(3+both,2)
            assert all(len(a[v])==k+1 for v in w if w[v]<1)
            assert not eligible(w,a,ports)
        print("reduced",k,both,"vertices,edges,unaries,leaves",j.size(),"membership",float(p))


def series():
    for k,d,both in ((12,10,False),(14,16,True)):
        cut = bounds(k,d,2,both)
        gap = cut[1]-cut[0]
        assert (gap/2-F(1,4)-F(1,1<<20))>F(1,5000)
        assert gap>F(500865 if not both else 500444,10**6)
        print("cap",k+1,cut,"gap",float(gap))
        for direction in (-1,1):
            sizes = []
            def response(job,trials):
                l,h = interval(job)
                assert h-l<F(1,1<<60)
                bias = F(1,4)+F(1,1<<20)
                sizes.append((*job.size()[1:],trials))
                return (max(0,ceil((h-bias)*trials)) if direction<0
                        else min(trials,floor((l+bias)*trials)))
            z = estimate(nx.complete_graph(7),F(1,10),F(1,50),response,both=both)
            assert abs(z-8)<F(4,5)
            print("K7",both,direction,len(sizes),float(z),
                  "max cell digits",len(str(max(m+u for m,u,_,_ in sizes))),
                  "terminal copies, trials",max(sizes)[2:])


if __name__=="__main__":
    reduced()
    series()
