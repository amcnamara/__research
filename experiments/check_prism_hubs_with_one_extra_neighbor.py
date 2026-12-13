"""Reconstruct the hubs from calibrated signed triples. No physical tables supplied."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import prod
from random import Random

import networkx as nx

from check_measured_unit_pairs_behind_a_remote_prism_exception import (
    model, program, RoutedLatin,
)
from reading_one_extra_neighbor_of_nonadjacent_prism_hubs import (
    DEPTH, RotationFactors, active_graph, marker_bounds, previous, identify, interval, estimate,
)
from two_remote_switches_at_a_numbered_prism_pair import Arms


def restored(cells,inv):
    rec = model(program(cells,inv))
    f = RotationFactors(rec.triples,rec.marker)
    w,a = active_graph(f)
    ports,table = f.tables[f.at]
    hubs = identify(w,a,ports)
    assert f.scalar==1 and rec.inverted==inv
    assert [key for key,rows in table.items() if any(rec.marker in r for r in rows)]==[(0,0)]
    assert nx.is_isomorphic(nx.Graph(a),nx.Graph([e for e in cells if len(e)==2]))
    return rec,f,w,a,ports,hubs


def rate(rows):
    return F(sum(r[1] for r in rows),sum(map(sum,rows)))


def small():
    expected = {
        "direct": [[192,256],[2,1],[3,2],[2,1]],
        "remote": [[320,384],[3,2],[5,3],[3,2]],
        "biased": [[136,132],[2,1],[4,2],[2,1]],
    }
    for label,addition in (("direct",[(4,0)]),("remote",[(4,12),(12,0)]),
                           ("biased",[(4,j) for j in range(5,10)])):
        edges = [(0,1),(0,5),(1,6),(2,4)]
        edges += [(i,j) for i in (2,3) for j in range(5,12)]
        for inv in (0,1):
            rec,f,w,a,ports,hubs = restored(edges+addition,inv)
            z,t,p = hubs
            assert all(w[v]==1 for v in a)
            assert len(a[z])==8 and len(a[t])==7
            rows = [[0,0] for _ in range(4)]
            for bits in product(range(2),repeat=len(a)):
                if any(bits[i] and bits[j] for i,j in f.edges):
                    continue
                rows[bits[z]+2*bits[t]][int(not any(bits[j] for j in ports))] += 1
            assert rows==expected[label]
            truth = rate(rows)
            wrong = rate([rows[0]]+[rows[2]]*3)
            if label=="direct":
                assert truth>wrong and any(p in a[j] for j in ports)
            if label=="remote":
                assert truth>wrong and min(nx.shortest_path_length(
                    nx.Graph(a),p,j) for j in ports)==2
            if label=="biased":
                # Without the hubs and both roots, p sees five free
                # contacts. Conditioning the common sites vacant halves p.
                assert len(a[p]&a[t])==5
                assert F(rows[1][1],rows[2][1])==F(1,2)
                assert F(2**7,rows[0][1])==F(32,33)
                assert F(2**7+3,sum(r[1] for r in rows))==F(131,136)
            (lo,hi),_ = interval(w,a,ports,hubs,DEPTH+1)
            assert lo<=truth<=hi
            coin,h,calls = estimate(rec)
            assert (h,calls)==(-1,0)
            assert abs(coin.probability()-(1-truth if inv else truth))<=coin.error<F(1,4)
        print(label,"sector rows, true, spurious weight-three",rows,truth,wrong)


def signed(discount,inv):
    cells = [e for e in Arms(12,twins=True).core() if e!=(3,14 if discount else 4)]
    cells.extend((v,b) for v in range(4,14) for b in range(26,29))
    cells.extend((b,) for b in range(14,29))
    rec,f,w,a,ports,hubs = restored(cells,inv)
    z,t,p = hubs
    assert w[p]==(F(1,2) if discount else 1)
    assert len(a[z])==22 and len(a[t])==21 and len(a)==29
    assert Counter(f.weights.values())=={(1,1):14,(2,1):15}
    fixed = [z,t,*ports]+[j for j in w if w[j]<1 and len(a[j])==10]
    free = set(w)-set(fixed)
    assert len(fixed)==7 and all(not a[j]&free for j in free)
    rows = [[0,0] for _ in range(4)]
    for bits in product(range(2),repeat=len(fixed)):
        active = {v for v,b in zip(fixed,bits,strict=True) if b}
        if any(a[v]&active for v in active):
            continue
        count = prod(f.weights[i][int(i in active)] if i not in free or a[i]&active
                     else sum(f.weights[i]) for i in w)
        rows[bits[0]+2*bits[1]][int(not any(bits[2:4]))] += count
    assert rows[0]==[292292550,4363662051] and rows[1]==rows[3]==[221184,110592]
    assert rows[2]==([331776,165888] if discount else [253952,143360])
    truth = rate(rows)
    base = marker_bounds(rec.triples,rec.marker)
    assert base.cells==99 and base.kind=="00"
    target = 1-truth if inv else truth
    miss = abs(base.coin(rec).probability()-target)
    assert miss>F(288,1000)
    for method,reason in [(previous,"different or nonremote"),
                          (lambda r:RoutedLatin(r.triples,r.marker),"pendant")]:
        try:
            method(rec)
        except ValueError as e:
            assert reason in str(e)
        else:
            raise AssertionError("unexpected earlier return")
    coin,h,n = estimate(rec)
    assert abs(coin.probability()-target)<=coin.error<F(22070,100000)
    assert (h,n)==(2,54)
    rng = Random(192278)
    draws = Counter(coin.draw(rng) for _ in range(4096))
    assert set(draws)==set(product(range(2),repeat=2))
    print("discount,sign,true,old miss,h,visits,new,bound,draws",
          discount,inv,target,float(miss),h,n,float(coin.probability()),float(coin.error),draws)


def graph_checks():
    """Generate one graph per root pattern. Condition on a small cycle,
    the private site, both hubs and both marks to count independently.
    """
    count = scans = 0
    trace = Counter()
    rng = Random(982326)
    for K in range(11):
        for v,u in ((0,0),(1,0),(1,1)):
            for c in range(6-v):
                for a in range(6-v-c):
                    for b in range(6-u-c):
                        if a+b+c>K:
                            continue
                        n = K+3*(K==10)
                        contacts = list(range(9,9+n))
                        half = list(range(9+n,10+n+max(0,7-n)))
                        g = nx.Graph([(0,1),(2,4)])
                        nx.add_cycle(g,range(5,9))
                        for z in (2,3):
                            g.add_edges_from((z,i) for i in contacts+half)
                        g.add_edges_from((0,j) for j in contacts[:a+c])
                        g.add_edges_from((1,j) for j in contacts[a:a+c+b])
                        g.add_edges_from((i,4) for i in range(v+u))
                        g.add_edges_from((4,j) for j in rng.sample(range(5,9),2))
                        for j in [0,1]:
                            for k in rng.sample(range(5,9),2):
                                if max(g.degree(j),g.degree(k))<6:
                                    g.add_edge(j,k)
                        for j in contacts:
                            for k in rng.sample(range(4,9),3):
                                if max(g.degree(j),g.degree(k))<6:
                                    g.add_edge(j,k)
                        assert all(2<=g.degree(j)<=6 for j in g if j not in (2,3))
                        w = {j:F(1,2) if j in half else F(1) for j in g}
                        adj = {j:set(t) for j,t in g.adj.items()}
                        hubs = identify(w,adj,(0,1))
                        assert hubs==(2,3,4)
                        assert len(adj[0]&adj[1]&adj[3])==c
                        assert len(adj[0]&adj[3])==a+c and len(adj[1]&adj[3])==b+c
                        rows = [[0,0] for _ in range(4)]
                        for bits in product(range(2),repeat=9):
                            on = {i for i,k in enumerate(bits) if k}
                            if any(adj[j]&on for j in on):
                                continue
                            available = sum(not (on&adj[j]) for j in contacts)
                            s = bits[2]+2*bits[3]
                            rows[s][int(not any(bits[:2]))] += (
                                2**available*(2 if s else 3)**len(half))
                        assert rows[1]==rows[3] and rows[1]!=rows[2]
                        truth = rate(rows)
                        for h in (0,1,3,DEPTH+1):
                            (lo,hi),visits = interval(w,adj,(0,1),hubs,h,trace=trace)
                            assert lo<=truth<=hi
                            scans += visits
                        assert hi-lo<F(49999,100000)
                        count += 1
    assert count==1386
    assert all(trace[key] for key in ((True,False,1),(False,True,0),
                                      (False,True,1),(False,False,1)))
    print("graphs,visits,group types",count,scans,len(trace))


if __name__=="__main__":
    small()
    for discount,inv in product(range(2),repeat=2):
        signed(discount,inv)
    graph_checks()
