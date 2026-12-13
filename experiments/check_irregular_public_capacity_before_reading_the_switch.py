"""Irregular trial fixtures and a scope adapter for the signed public reader."""

from itertools import product
from unittest.mock import patch

import networkx as nx
import numpy as np

import anchoring_public_capacity_across_many_switched_graphs as public
from checking_equal_switch_closures_on_two_correspondence_graphs import lift
from reading_both_capacity_trials_at_a_hidden_switch import inspect as regular
from real_capacity_from_signed_selector_scopes import restrict, windows
from weighted_capacity_on_unequal_exclusion_copies import inspect, quotient, quota, weighted_matrix


def uneven(seed, bits, extra, bad=()):
    g = nx.Graph(nx.paley_graph(13))
    sites = list(product(sorted(g),range(4),range(7)))
    copies = {s:[s] for s in sites}
    for i,j in enumerate(extra):
        copies[sites[j]].append((len(g)+i,0,0))
    def expanded(*args, **kwargs):
        if len(args)==3 and args[0]==sorted(g):
            return (v for site in sites for v in copies[site])
        return product(*args,**kwargs)
    def joins(*args):
        for u,v,delta in lift(*args):
            for i,j in product(copies[u],copies[v]):
                yield i,j,delta
    # Change only the fixture's set of sites and intersite exclusions.
    with patch.object(public,"product",expanded),patch.object(public,"lift",joins):
        return public.instance(g,4,7,seed,bits,bad)


def scoped_probe(rows,j,b,certificate):
    view = restrict(rows,{j:b})
    if view is None:
        return public_probe(rows,j,b,certificate)
    result = windows(view[1])
    if result is None:
        return public_probe(rows,j,b,certificate)
    _,parts = result
    return public_probe(rows,j,b,lambda g: certificate(g,parts))

public_probe = public.probe

def recover(rows):
    with patch.object(public,"probe",scoped_probe):
        return public.recover(rows,certificate=inspect)


def copied_host(count):
    g = nx.Graph(nx.paley_graph(13))
    g.add_edges_from([(j,w) for j in range(13,12+count) for w in g[0]])
    return g


def actual(rows, names, bits, bad, scoped):
    assert public.recover(rows, regular)[0] == "outside"
    status, hits, note = recover(rows) if scoped else public.recover(rows,inspect)
    print("rows, names, status, hits, trials",len(rows),
          len({abs(i) for c in rows for i in c}),status,len(hits),note,flush=True)
    assert all(left[1:] == right[1:] for _,left,right in note)
    if bad:
        assert status == "impossible" and not hits
        assert any(l[0]==r[0]=="strict" for _,l,r in note)
    else:
        assert status == "verified" and len(hits) == 3
        assert len({tuple(sorted(h.items())) for h in hits}) == 3
        for word in hits:
            assert tuple(word[i] for i in names) == bits
            assert all(any(word[abs(i)] == int(i>0) for i in clause) for clause in rows)
    return hits


def public_views(rows, name):
    for bit in (0,1):
        g,parts = windows(restrict(rows,{name:bit})[1])
        g.remove_nodes_from(list(nx.isolates(g)))
        yield g,[set(p) for p in parts if set(p).issubset(g)]


def pronounced():
    rows,names = uneven(762,(1,),[17]*183)
    for g,parts in public_views(rows,names[0]):
        sub,groups = quotient(g)
        assert (len(g),len(sub)) == (1641,1092)
        big = set().union(*(c for c in groups.values() if len(c)>1))
        assert len(big)==552 and not g.subgraph(big).size()
        assert len(big) > len(g)//3
        assert (quota(groups,None),quota(groups,parts)) == (3,364)
        print("independent vertices, needed, graph only, with scopes",
              len(big),len(g)//3,3,364,flush=True)
    actual(rows,names,(1,),(),True)


def irregular():
    host = copied_host(3)
    # Both branches have a negative direction for the unweighted D+2A.
    # Its coordinates are used only in this comparison, never by the reader.
    for good in (False,True):
        g = nx.Graph()
        for i,j,k in lift(host,4,7,good):
            for x in range(3):
                g.add_edge((*i,x),(*j,(x+k)%3))
        val = {u:(-156 if u in (0,13,14) else 91 if u in host[0] else -42)
               for u in host}
        z = {v:val[v[0]]*(6 if v[2]==0 else -1) for v in g}
        cost = sum(z[u]**2+z[v]**2+4*z[u]*z[v] for u,v in g.edges)
        assert cost == -5503680
        print("orientation, unweighted form",good,cost,flush=True)
    for seed,bits,bad in ((731,(0,),()),(734,(1,),()),(735,(1,),(0,))):
        rows,names = public.instance(host,4,7,seed,bits,bad)
        for g,parts in public_views(rows,names[0]):
            assert len(quotient(g)[0]) == len(g) == 1260
            _,scale,a = weighted_matrix(g,parts)
            assert scale.count(3)==252 and scale.count(1)==1008
            assert set(np.diag(a))=={30,90}
        actual(rows,names,bits,bad,True)


def twins():
    for seed,bits,bad in ((700,(0,),()),(701,(1,),()),(702,(1,),(0,))):
        rows,names = uneven(seed,bits,[17],bad)
        for g,_ in public_views(rows,names[0]):
            assert len(g)==1095 and len(quotient(g)[0])==1092
            assert {d for _,d in g.degree}=={30,31}
        actual(rows,names,bits,bad,False)


if __name__ == "__main__":
    twins()
    pronounced()
    irregular()
