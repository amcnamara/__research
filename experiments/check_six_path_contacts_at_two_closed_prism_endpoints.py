"""Retain both adjacent endpoint contributions, both signs and the exact insertion cost."""
from collections import Counter
from fractions import Fraction as F
from math import ceil
from random import Random

import networkx as nx

from check_arm_layers_and_root_comparisons_on_weighted_prism_graphs import count
from check_one_open_triangle_at_the_degree_six_prism_marker import bounds
from check_the_two_unit_layers_at_five_prism_contacts import direct,paths
from check_vacancy_ratios_at_four_prism_orbits import ExactPaths,insist_failure
from degree_six_counts_from_prism_flags_four_steps_apart import Comb,Probe,probe
from one_fixed_singleton_per_triangle_in_the_measured_prism import bitset
from one_open_triangle_at_the_degree_six_prism_marker import estimate as old,price
from pricing_open_implication_paths_at_a_numbered_prism_marker import PathSampler
from six_path_contacts_at_two_closed_prism_endpoints import (
    CUT,SAFETY,SixClosed,bit,contacts,estimate,join,signed)
from two_closed_endpoints_beside_five_prism_contacts import FiveClosed,L,R,U


def touched():
    wheel=nx.wheel_graph(8)
    wheel.remove_edge(0,7)
    # The two-point relaxation uses h outside contacts. Its lower-bound
    # vector receives a different weight from its upper-bound vector.
    for h,ids,r,low,truth in [
        (4,((0,3,5),(2,),(4,1,5)),8869,(0,0),(100,10,30)),
        (5,((0,3,5),(2,),(4,6,5)),9015,(F(1,32),F(7,32)),(89,10,38)),
        (6,((7,3,5),(2,),(4,6,5)),9244,(F(1,16),F(7,16)),(75,14,38))]:
        r=F(r,10000)
        p=r/(r+R**h*(1-r))
        width=1/(1+2*L*p+low[0]*(1-p))-1/(1+2*U*r+low[1]*(1-r))
        assert width>F(1,2) and (1-p)*r==p*(1-r)*R**h
        assert direct(wheel,ids)==truth
        sys=paths(wheel,ids)
        i=9*(sys.n+3*(1+len(sum(ids,()))))
        for inv in (False,True):
            j=i+int(not inv)
            insist_failure("at most five",lambda: FiveClosed(sys.triples,j))
            s=ExactPaths(sys.triples,j)
            a,b,c=truth
            assert s.counts==((b+c,a) if inv else (a,b+c))
            u,_=s.data.mark
            ends={s.owner[w] for w in s.data.require[u]}
            assert len({k for _,k in s.delete}-ends)==h
        print("outside contacts, relaxed width only, repeated actual",h,float(width),truth)


def services(split,chosen,small):
    # Check the same service word by byte accesses at large indices.
    true={i+1 for i in chosen}
    out=bytearray(1+9*split.program.m)
    for i,row in enumerate(split.rows):
        k,=(j for j,u in enumerate(row) if u in true)
        for t in range(3):
            out[1+9*i+3*((k+t)%3)+t]=1
    for layer in split.program.parts():
        assert all(out[a]+out[b]+out[c]==1 for a,b,c in layer)
    assert {u for u,p in split.occurrences.items() if out[1+3*p[0]]}==true
    if small:
        word=split.lift(bitset(chosen))
        assert split.decode(word)==bitset(chosen)
        assert all(out[i]==(word>>(i-1)&1) for i in range(1,len(out)))
    return out


def check(h,Z=None,D=None):
    branches=Z is not None
    if branches:
        a=Z**34
        b=Z**10*(Z**6+D**6)**4
        c=Z**5*D**5*(Z**6+D**6)**4
        assert F(2*c,a+b+2*c)==bit(F(D,Z))
    else:
        a,b,c=1,9,9
    assert nx.is_connected(nx.Graph([(v,h.n+i) for i,row in enumerate(h.pairs)
                                      for v in row+(h.sources[i],)]))
    for inv in (False,True):
        i=9*(h.n+3)+int(not inv)
        split=signed(h,inv)
        insist_failure("at most five",lambda: FiveClosed(h.triples,i))
        if branches:
            insist_failure("degree-five",lambda: PathSampler(h.triples,i))
        assert split.program.advances(3) and price(h.n//3)['variables']==split.program.m*9
        default=services(split,h.selection(set()),not branches)
        assert default[1:]==bytes([1,0,0,0,1,0,0,0,1])*split.program.m
        s=PathSampler(h.triples,i,epsilon=None)
        assert not s.disabled and len(s.breaks)==1 and len(s.delete)==6
        assert [len(p) for _,p,_ in s.paths]==[8,3,1]
        fixed,kind=s.data.mark
        assert fixed in s.fixed and kind==inv
        ports=[s.owner[x] for x in s.data.require[fixed]]
        assert len(set(ports))==2 and all((0,u) in s.delete for u in ports)
        assert s.adj[ports[0]]>>ports[1]&1
        touched={k for _,k in s.delete}
        if branches:
            assert max(m.bit_count() for m in s.adj)==6
            assert all(s.adj[k].bit_count()==6 for k in touched)
        actual=Counter()
        for row in s.both.rows:
            on=bool(row.active)
            assert row.ranges==((8*on,8*on),(0,0),(0,0))
            assert row.bit^inv==bool(row.required)
            if on:
                assert not row.required
                assert all(not row.free>>u&1 for u in touched)
            assert row.mass==s.residual.partition(row.free)
            actual[on,row.required]+=row.mass
        assert actual=={(True,0):a,(False,0):b,**{(False,1<<k):c for k in ports}}
        for t in (0,1):
            out=services(split,s.draw(Random(1291),bit=t^inv),not branches)
            assert out[split.program.marker]^inv==t
    probability=F(2*c,a+b+2*c)
    print("labels, XOR counts (bits), probability",len(h.triples),
          ((a+b).bit_length(),(2*c).bit_length()),float(probability))
    return probability


def estimator(g):
    seen={}
    schedules=[]
    for alg in (old,estimate):
        tally=Counter()
        rng=Random(711)
        def reply(job,n):
            base=job.base
            new=isinstance(job,SixClosed)
            assert new==(alg is estimate)
            graph=base.graph
            key=len(graph),tuple(sorted(graph.edges())),base.root
            if key not in seen:
                seen[key]=F(count(graph,[base.root]),count(graph))
            lo,hi=bounds(base.field.ratio*seen[key],base.amplifier)
            small=rng.choice((True,False))
            if hi<=F(65,1000):
                small=True
            elif lo>=F(73,100):
                small=False
            else:
                tally['gray']+=1
            tally['screens']+=1
            tally['draws']+=n
            if not new:
                return int(small)*n
            assert job.triangles()==45+34*job.size()[1]
            tally['peak bits']=max(tally['peak bits'],job.inventory()['pivots'].bit_length())
            # Synthetic empirical rates just inside the worst-case margin.
            return int((CUT+SAFETY)*n)+1 if small else ceil((CUT-SAFETY)*n)-1
        schedules.append((alg(g,F(1,5),F(1,10),reply),tally))
    (x,a),(y,b)=schedules
    z=count(g)
    assert x==y and abs(x-z)<F(z,5)
    assert a['gray']==b['gray'] and a['screens']==b['screens']
    assert 2500*a['draws']==b['draws']
    print("vertices, Z, replay, new costs",len(g),z,float(y),b)


def run():
    touched()
    l=bit(F(100,173))
    u=bit(F(200,213))
    t=F(1,4)+F(1,1000000)
    assert l+t<CUT-SAFETY and u-t>CUT+SAFETY
    assert l+F(1,4)+F(1,4096)>u-F(1,4)-F(1,4096)
    print("calibration low, high, gap, shifted bounds",*map(float,(l,u,u-l,l+t,u-t)))
    assert check(join(nx.Graph([(0,1),(2,3),(4,5)]),range(6)))==F(18,28)
    g=nx.complete_bipartite_graph(2,5)
    results=[]
    for v in (0,2):
        h=contacts(g,v)
        z,d=count(g),count(g,[v])
        assert (z,d)==(35,19 if v else 33) and h.n==3*385
        results.append(check(h,z,d))
    assert results[0]-results[1]>F(1,2)
    print("attachment gap",float(results[0]-results[1]))
    cycle=nx.cycle_graph(3)
    small=SixClosed(Probe(cycle,0,Comb(()),0),5,4)
    for inv in (False,True):
        assert 9*small.program(inv).m==small.inventory()['variables']
    job=SixClosed(probe(cycle,0,F(3,4),F(1,128)),5,4)
    print("calibrated depth, single signal, triangles, inventory",
          job.base.amplifier,job.size(),job.triangles(),job.inventory())
    for g in (nx.complete_graph(7),nx.complete_bipartite_graph(6,6),
              nx.disjoint_union(nx.complete_graph(7),nx.complete_graph(7))):
        estimator(g)


if __name__=="__main__":
    run()
