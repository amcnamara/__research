"""Check both the fractional graph bound and the conditional bank prices."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product

import networkx as nx

from check_charged_cycles_on_folded_numbered_sat_banks import printed_rows
from check_individual_pairs_on_linear_signed_sat_stars import joined_tiles,verify
from matching_individual_pairs_on_linear_signed_sat_stars import (
    linear_banks, numbered_matching_pair, residual,
)
from reciprocal_degree_matching_on_linear_sat_stars import ReciprocalBankMatching, uniform_density


def weight(graph):
    return sum(F(1,1+max(graph.degree(u),graph.degree(v))) for u,v in graph.edges)


def small_graphs():
    edges=list(combinations(range(5),2))
    checked=0
    for mask in range(1<<len(edges)):
        graph=nx.Graph()
        graph.add_nodes_from(range(5))
        graph.add_edges_from(e for j,e in enumerate(edges) if mask>>j&1)
        total=weight(graph)
        assert total<=len(nx.max_weight_matching(graph,maxcardinality=True))
        for n in (1,3,5):
            for subset in combinations(range(5),n):
                inner=sum(F(1,1+max(graph.degree(u),graph.degree(v)))
                          for u,v in graph.subgraph(subset).edges)
                assert inner<=(n-1)//2
                checked+=1
    return checked


def small_stars():
    blocks=((0,1,2,3),(0,4,5,6),(1,4),(2,5),(3,6),(1,5),(2,6),(3,4))
    fresh=len(blocks)+1
    rows={}
    for i in range(7):
        sites=[j+1 for j,group in enumerate(blocks) if i in group]
        needed=60-len(sites)
        sites+=list(range(fresh,fresh+needed))
        fresh+=needed
        pivot=1000+i
        rows[pivot]=[(pivot if (j+2*i)%30<15 else -pivot,a,b)
                     for j,(a,b) in enumerate(zip(sites[::2],sites[1::2]))]
    banks,hosts=linear_banks(rows)
    model=ReciprocalBankMatching(banks,hosts)
    prices={}
    for bits in product((0,1),repeat=7):
        graph=nx.Graph()
        graph.add_edges_from((u,v) for i,s,u,v,_ in model.edges if bits[i]==s)
        prices[bits]=weight(graph)
    checked=0
    for t in range(8):
        for prefix in product((0,1),repeat=t):
            model.pins=dict(enumerate(prefix))
            model.load=Counter()
            model.free={v:len(h) for v,h in hosts.items()}
            for i,s,u,v,_ in model.edges:
                if i<t:
                    for z in (u,v):
                        model.free[z]-=1
                        model.load[z]+=(s==prefix[i])
            mean=sum(p for b,p in prices.items() if b[:t]==prefix)/2**(7-t)
            assert F(sum(model.price(e) for e in range(len(model.edges))),model.denominator)==mean
            checked+=1
    matching,(initial,chosen)=ReciprocalBankMatching(banks,hosts).compute()
    assert initial==sum(prices.values())/128 and initial<=chosen<=len(matching)
    return checked


def caps():
    mu=residual(15,15)
    delta=mu-residual(14,15)
    for d in (608,717,723,724):
        gap=F(45,16)-mu+delta*uniform_density(d)
        if d==723:
            assert F(418,10**8)<gap<F(419,10**8)
        assert (gap>0)==(d<=723)
        print('Uniform degree',d,'strict saving',float(gap),flush=True)


def physical():
    raw,_=joined_tiles(1)
    for dec in (False,True):
        printed=printed_rows(raw,dec)
        outputs,(size,weights,mean,_)=numbered_matching_pair(printed,mode='reciprocal')
        costs=verify(printed,outputs)
        assert weights[0]==len(raw)//30*uniform_density(12) and size>=weights[1]
        assert costs==(1145,1171) and max(costs)<F(3*len(raw),32)
        if not dec:
            adopted,_=numbered_matching_pair(printed)
            assert verify(printed,adopted)==costs
        print('Literal clauses',len(printed),'protected',size,'mean',mean,'costs',costs,flush=True)


if __name__=='__main__':
    caps()
    print('Odd-set inequalities',small_graphs(),'conditional weights',small_stars(),flush=True)
    physical()
