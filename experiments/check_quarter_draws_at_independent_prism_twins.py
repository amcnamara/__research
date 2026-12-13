"""Actual marker pair after recovery of equal neighborhoods and repeated contacts."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random
from sys import argv

import networkx as nx

from check_measured_unit_pairs_behind_a_remote_prism_exception import (
    model,program,carrier,RoutedLatin,
)
from delaying_shared_neighbors_of_a_remote_prism_exception import local
from conditioning_on_the_whole_contact_group_at_independent_prism_twins import (
    ReceivedJoin,RotationFactors,active_graph,marker_bounds,coalesce,
    previous,interval,estimate,H,
)

def compact(inv):
    # W2 has two children W1, each with one child W0.
    edges=[(0,1)]
    half=[]
    unit=iter(range(8,100000))
    def discounts(v,k):
        for index in range(k):
            label=100000+index
            edges.append((v,label))
            half.append(label)
    def w(parent,j):
        t=next(unit)
        edges.append((parent,t))
        if j:
            for _ in range(j):
                w(t,j-1)
        discounts(t,5-j)
    for i in range(4,8):
        edges.extend(((0,i),(2,i),(3,i)))
        w(i,2)
        discounts(i,2)
    for _ in range(5):
        w(1,2)
    half.append(91005)
    edges.append((0,91005))

    for hub in (2,3):
        edges.extend((hub,k) for k in range(90000,90003))
    half.extend(range(90000,90003))
    edges.sort(key=lambda e:max(e)>=90000)
    return program(edges+[(h,) for h in sorted(set(half))],inv)


def physical_counts():
    table = [[0,0] for _ in range(4)]
    for mask in range(32):
        def open_to(k):
            return int(mask%(1<<k)==0)
        scale = 2**(5-mask.bit_count())
        a,b = 1,open_to(5)
        a,b = a+b,a*open_to(4)
        a,b = (a+b)**2,a*a*open_to(3)
        off,on = a+b,a*open_to(2)
        for z in range(4):
            price = scale*(8 if z else 27)
            for x,y in ((0,0),(1,0),(0,1)):
                left = (2 if x else 3)*(off if z or x else off+on)**4
                right = (a if y else a+b)**5
                table[z][int(x+y==0)] += price*left*right
    return table


def check(rec):
    table = physical_counts()
    assert table[1]==table[2]==table[3]
    counts = tuple(map(sum,zip(*table)))
    truth = F(counts[1-rec.inverted],sum(counts))
    f = RotationFactors(rec.triples,rec.marker)
    ports,_ = f.tables[f.at]
    w,a,z,m = coalesce(*active_graph(f),ports)
    assert m==3 and len(a[z])==7 and len(w)==61 and f.scalar==1
    assert sum(v==F(1,2) for v in w.values())==9
    left,right = sorted(ports,key=lambda i:-len(a[i]&a[z]))
    assert len(a[left]&a[z])==4 and not a[right]&a[z]
    base = marker_bounds(rec.triples,rec.marker)
    assert base.cells==271
    assert base.refined==(F(87,226),F(96,103))
    try:
        previous(rec)
    except ValueError as e:
        assert str(e)=="unresolved independent twins"
    else:
        raise AssertionError("old interval unexpectedly sufficient")
    try:
        RoutedLatin(rec.triples,rec.marker)
    except ValueError as e:
        assert "pendant" in str(e)
    else:
        raise AssertionError("pruning succeeded")
    old,_ = local(w,a,ports,z,18,multiplicity=3)
    earlier = sum(local(w,a,ports,z,h,multiplicity=3)[1] for h in range(19))
    trace = Counter()
    new,_ = interval(w,a,ports,z,H+1,trace=trace)
    assert old[1]-old[0]>F(500211,10**6) and new[1]-new[0]<F(496402,10**6)
    assert trace=={(4,0,0):1}
    coin,h,calls = estimate(rec)
    assert abs(coin.probability()-truth)<=coin.error<F(1,4)
    assert (h,calls)==(4,389)
    rng = Random(190821)
    hist = Counter(coin.draw(rng) for _ in range(4096))
    assert len(hist)==4
    print("inv,ground counts,truth,old,new",int(rec.inverted),counts,float(truth),
          float(old[1]-old[0]),float(new[1]-new[0]))
    print("h,old calls,calls,coin,error,draws",h,earlier,calls,
          float(coin.probability()),float(coin.error),hist)
    return counts


def measured():
    for inv in (False,True):
        p = compact(inv)
        job,reader,obs,tap = carrier(p)
        print("bundles,pairs,tap",len(reader.native.sites)//30,len(obs),tap)
        rec = ReceivedJoin(reader,{},obs,tap)
        assert rec.inverted==inv and rec.program==p and rec.unit==job.ground_factor
        counts = check(rec)
        assert F(*rec.floor_counts(counts))==F(*counts)**(-1 if inv else 1)
        del reader,rec,job,obs


def exact_cases():
    """For every initial pattern put two or more arcs behind each root
    where space permits. Count all configurations by conditioning on
    the noncontacts. Extra common leaves are independent discounts.
    """
    rng = Random(290044)
    howmany = 0
    for K in range(11):
        for c in range(6):
            for i in range(6-c):
                for j in range(i+1):
                    if i+j+c>K:
                        continue
                    # z is a merged twin. Skip its two source names in
                    # the explicit count and reinsert their three choices.
                    nxtra = K+(3 if K==10 else 0)
                    graph = nx.Graph([(0,1)])
                    slots = list(range(3,3+nxtra))
                    graph.add_edges_from((2,s) for s in slots)
                    graph.add_edges_from((0,s) for s in slots[:i+c])
                    graph.add_edges_from((1,s) for s in slots[i:i+c+j])
                    extra = list(range(3+nxtra,7+nxtra))
                    nx.add_cycle(graph,extra)
                    for k,room in ((0,5-i-c),(1,5-j-c)):
                        for e in rng.sample(extra,min(room,3)):
                            if graph.degree(e)<6:
                                graph.add_edge(k,e)
                    for s in slots:
                        for e in rng.sample(extra,4):
                            if graph.degree(s)<5 and graph.degree(e)<6:
                                graph.add_edge(s,e)
                    # Make both high vertices genuine even when K is small.
                    leaves = list(range(7+nxtra,10+nxtra+max(0,7-nxtra)))
                    for e in leaves:
                        graph.add_edge(2,e)
                    w = {v:F(1,2) if v in leaves else F(1) for v in graph}
                    a = {v:set(n) for v,n in graph.adj.items()}
                    assert len(a[0]&a[1]&a[2])==c
                    assert len(a[0]&a[2])==i+c and len(a[1]&a[2])==j+c
                    assert all(len(a[s])<=5 for s in slots)
                    assert all(len(a[v])<=6 for v in graph if v!=2)
                    counts = [0,0]
                    fixed = [0,1]+extra
                    for bits in product(range(2),repeat=len(fixed)):
                        active = {v for b,v in zip(bits,fixed) if b}
                        if any(a[v]&active for v in active):
                            continue
                        free = sum(not (a[s]&active) for s in slots)
                        counts[int(not any(bits[:2]))] += (
                            2**free*3**len(leaves)+3*2**len(leaves))
                    p = F(counts[1],sum(counts))
                    for h in (1,3,6,H+1):
                        (lo,hi),visits = interval(w,a,(0,1),2,h)
                        assert lo<=p<=hi
                    assert hi-lo<F(4998,10000)
                    howmany += 1
    assert howmany==336
    print("joint cases",howmany)


def calibrated():
    from two_remote_switches_at_a_numbered_prism_pair import Arms,Shape
    from math import prod
    def trial(terminal,i,j,c):
        # Same eight levels. A group hitting both roots has two other
        # children. Each untouched neighbor has the original five.
        shape = Shape(Arms(12,twins=True))
        plan,(v,o) = shape.plan()
        s = 1<<104
        odds = [int(s*terminal)]
        for half,kids in plan:
            odds.append(s**(len(kids)+1)//((1+half)*prod(s+odds[k] for k in kids)))
        w = F(odds[plan[v-1][1][0]],s)
        e = F(odds[o+1],s)
        a = (1+F(odds[o],s))**-12
        d = (1+(1+w)**-3)**-i
        f = (1+(1+w)**-3)**-j
        g = (1+(1+w)**-2)**-c
        r = 3*a*g*d*f
        p = 1/(1+(1+w)**-3*(1+e)**-2)
        return (1+r)/(1+r+(g*d+r)*p**(5-i-c)+(g*f+r)*p**(5-j-c))
    for case in ((5,5,0),(0,0,1),(1,0,0)):
        gap = trial(F(65,1000),*case)-trial(F(73,100),*case)
        print("rounded arm diagnostic",case,float(gap))
        assert gap<F(49,100)


if __name__=="__main__":
    if "bundles" in argv:
        measured()
    else:
        calibrated()
        exact_cases()
        for sign in (False,True):
            check(model(compact(sign)))
