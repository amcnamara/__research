"""Check retaining the full signed field when net exterior edges are omitted from the planar cut."""
from fractions import Fraction
from itertools import product
from math import comb
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory

import networkx as nx

from check_packed_numbered_words_on_physical_sat_conflicts import write_native
from check_two_orientations_from_a_planar_sat_order import fixed_scores
from packed_numbered_words_on_physical_sat_conflicts import PackedNative
from sweeping_planar_orders_for_two_native_sat_words import (
    active_instance, ordered_numbered_file, pivot_options, planar_order, sweep,
)


def weighted_controls():
    rng=Random(41)
    graph=nx.complete_bipartite_graph(range(1,4),range(4,7))
    prefixes=0
    for index in range(256):
        active=[]
        for a,b in graph.edges:
            pref=rng.randrange(2)
            minority=rng.randrange(4)
            for d in (0,1):
                for j in range(minority+((d==pref)*(1+rng.randrange(6)))):
                    sign=rng.randrange(2)
                    active.append((-a if sign else a,-b if sign^1^d else b))
        rows=[(20,a,b) for a,b in active]
        for policy,unused in (('specified',index%9),('greedy',None)):
            extras = {'omitted':[list(graph.edges)[unused]]} if policy=='specified' else {'greedy_planar':True}
            host,counts,fields,x,lower,conflict=active_instance(rows,{20:0},**extras)
            gone=[e for e in counts if not host.has_edge(*e)]
            assert len(gone)==1
            k=sum(abs(counts[e][0]-counts[e][1]) for e in gone)
            assert lower==min(sum(values[1^word[a-1]^word[b-1]] if (a,b) not in gone else min(values)
                                  for (a,b),values in counts.items()) for word in product(range(2),repeat=6))
            assert 3*lower<=len(active)+conflict-k
            order=planar_order(host)
            trial=sweep(host,counts,fields,x,lower,conflict,order)
            bits=x.copy()
            best=fixed_scores(active,bits)
            for v in order:
                bits[v]^=1
                vals=fixed_scores(active,bits)
                if (max(vals),sum(vals))<(max(best),sum(best)):
                    best=vals
            assert best==trial.fixed_costs and k==trial.omitted_weight
            assert 12*max(best)<=2*(len(active)+conflict+2*k)+6*trial.cutwidth+3*trial.field_bound
            prefixes+=len(order)+1
    print('Nonplanar weighted controls',prefixes,'direct full-field prefixes',flush=True)


def nonplanar_rows():
    rng=Random(301)
    edge=((7,8),0)
    next_site=9
    groups=[]
    for shift in range(3):
        core=[((1+i,4+(i+shift)%3),int(i==0 and shift==0)) for i in range(3)]
        extra=[]
        for _ in range(26):
            extra.append(((next_site,next_site+1),rng.randrange(2)))
            next_site+=2
        groups.append(core+[edge]+extra)
    out=[]
    for i,block in enumerate(groups):
        for j in range(6):
            pivot=next_site+6*i+j
            for k,((u,v),bit) in enumerate(block):
                n=int(k>=15)
                a=rng.randrange(2)
                b=1^n^a^bit^(j%2)
                out.append((-pivot if n else pivot,-u if a else u,-v if b else v))
    return out


def raw_controls():
    rows=nonplanar_rows()
    with TemporaryDirectory() as folder:
        for decorated in (False,True):
            path=Path(folder)/'three-by-three.rows'
            digest=write_native(path,rows,decorated)
            tag,t,output=ordered_numbered_file(path)
            wire=PackedNative(path)
            costs=tuple(word.score(wire.rows) for word,_ in output)
            assert 16*max(costs)<45*18
            measured=[]
            for label,gauge,z in pivot_options(wire.raw.rows,6):
                if label!='observed':
                    continue
                G,counts,fields,x,A,B=active_instance(wire.raw.rows,z,greedy_planar=True)
                actual=sweep(G,counts,fields,x,A,B,planar_order(G))
                assert B==0 and actual.omitted_weight==3 and nx.check_planarity(G)[0]
                measured.append((gauge,A,actual.omitted_weight,actual.fixed_costs))
            assert len(measured)==2
            print('Received nonplanar',len(wire.rows),digest,'selected',tag,costs,'two acquired frames',measured,flush=True)


def sign_cube():
    # The actual 15+15 family has 4^30 signed stars. The finite table contract is rational.
    def bank_minimum(b):
        return sum(Fraction(min(i,j)*comb(b,i)*comb(b,j)*3**(2*b-i-j),4**(2*b))
                   for i,j in product(range(b+1),repeat=2))
    for b in (1,2,3):
        total=0
        for signs in product(range(4),repeat=2*b):
            total+=min(signs[:b].count(0),signs[b:].count(0))
        assert Fraction(total,4**(2*b))==bank_minimum(b)
    mu=bank_minimum(15)
    assert mu==Fraction(405989817103029675,2**57) and mu>Fraction(45,16)
    print('Degree-one simple support with opposed repetitions, full optimized mean',mu,flush=True)


if __name__=='__main__':
    weighted_controls()
    raw_controls()
    sign_cube()
