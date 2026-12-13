"""Degree-preserving switches and two signed streams at the min-degree test."""
from decimal import Decimal as Real, ROUND_CEILING, ROUND_FLOOR, localcontext
from fractions import Fraction as F
from itertools import product
from math import prod
from random import Random
from sys import argv

import networkx as nx

from no_leaves_in_the_fixed_density_prism_front import (
    HIGH, LOW, END, Schedule, cells, chain, triangles, regular_split, boundary,
    core_pair, dummy, calibration, invert,
)
from peeling_the_exterior_at_the_fixed_prism_calibration import (
    P, NumberedCyclicSAT, ParityReference, coin, from_names, dense_interval,
)
from check_peeled_density_on_numbered_prism_inputs import (
    front, triangle_rich_cubic, independent_set_print, physical_pins, stream_digest,
    two_layers, COLD_CELL, grid_weight,
)
from fixed_density_at_the_seven_layer_prism_marker import D, power, product as times
from tuning_the_connected_prism_front_at_one_fixed_back_length import advance
from connected_unit_counts_from_a_prism_edge_with_equal_neighborhoods import counts, marker
from check_the_connected_prism_front_at_one_fixed_back_length import fan_decimal


def independent(graph):
    bits = {v:i for i,v in enumerate(graph)}
    masks = [(1<<bits[v])|(1<<bits[w]) for v,w in graph.edges]
    return [s for s in range(1<<len(graph)) if all(s&e!=e for e in masks)]


def brute(graph):
    """Delete directly on the emitted graph, with no knowledge of terminals."""
    from functools import cache
    @cache
    def count(nodes):
        if not nodes:
            return 1
        g = graph.subgraph(nodes)
        parts = list(nx.connected_components(g))
        if len(parts)>1:
            return prod(count(frozenset(p)) for p in parts)
        v = max(nodes,key=g.degree.__getitem__)
        return count(nodes-{v})+count(nodes-{v}-set(g[v]))
    return count(frozenset(graph))


def joined():
    checked = 0
    for k in (0,1):
        base,last = core_pair(nx.complete_graph(3),0,2,k,lambda:marker(1,1))
        v,w = counts(1,1)[0],counts(1,1,True)[0]
        l,m = advance((5*v,2*w),2,(4*4**k,3*2**k))
        l,m = advance((l,m),2,(4*4**(1-k),3*2**(1-k)))
        for h in range(3):
            full = cells(base,last,2,1,h)
            i,j,s,t = chain(2,1,h)
            assert brute(full)==l*(i+j)+m*(s+t)
            checked += 1
    print("direct joined counts",checked)


def tests():
    for h in (0,1):
        g = cells(nx.empty_graph(1),0,1,1,h)
        unit = g.subgraph(range(1,9))
        assert set(unit)==set(range(1,9)) and nx.is_connected(unit)
        Q = [[0,0],[0,0]]
        for s in independent(unit):
            # Subgraph enumerations can use an implementation-specific order.
            i,j = (list(unit).index(v) for v in (1,3))
            Q[s>>i&1][s>>j&1] += 1
        assert tuple(map(sum,zip(*Q)))+tuple(Q[0])==(LOW,HIGH)[h]
        assert Q==([[26,24],[2,2]],[[33,32],[2,1]])[h]
        assert len(independent(nx.cycle_graph(4)))==sum(END[:2])
        assert len(independent(nx.path_graph(3)))==sum(END[2:])
    triangle = nx.empty_graph(1)
    triangles(triangle,1,1,0)
    assert [sum(s%2==k for s in independent(triangle)) for k in (0,1)]==[4,2]
    assert all(5*x>=6*y and 2*x<=3*y for x,y in zip(HIGH,LOW,strict=True))
    for i,j in product(range(3,7),repeat=2):
        assert 2**i+2**j-1<P**(i+j)
    g,t = F(104147,100000),F(17616,10000)
    for i,j in product(range(2,7),repeat=2):
        assert (2**i+2**j-1)*g**(2*i*j-2*(i+j))<=t**(i+j)
    assert t**1000<g**2093*P**1000
    for h in range(3):
        base,u = marker(1,1)
        first = cells(base,u,2,1,h)
        J = first.subgraph(range(len(base),len(first)))
        assert len(J)==28 and J.number_of_edges()==59 and min(dict(J.degree()).values())==2
        pair = frozenset((0,1))
        shores = [(first,pair,1),(calibration(len(first),1),pair,1)]
        try:
            dense_interval(shores,1,2)
        except ValueError as e:
            assert "certified density" in str(e)
        else:
            raise AssertionError("expected refusal at 59/14")
        low,high = dense_interval(shores,1,2,minimum=True)
        direct = [(brute(c),brute(c.subgraph(set(c)-pair))) for c,_,_ in shores]
        rate = 1-F(sum(v for _,v in direct),sum(n for n,_ in direct))
        assert low<=rate<=high and high-low<F(499,1000)
        print("mean 59/14",h,rate,float(high-low))
    A,B,FIB = F(16898,10000),F(16392,10000),F(1618034,1000000)
    for M,q,v,direction in [(HIGH,95558,A,1),(LOW,92603,B,-1)]:
        a,b,c,d = M
        assert direction*(F(100000*a+q*b,100000)-v**8)>0
        assert direction*(F(100000*c+q*d,q)-v**8)>0
    assert (A*A*F(148914,100000))**200>2*FIB**600
    assert (B*B*F(149,100))**200*2<P**600

    stages = 0
    for base in (nx.complete_graph(7),nx.complete_bipartite_graph(6,6),
                 nx.random_regular_graph(6,14,seed=7)):
        def callback(g,u):
            nonlocal stages
            assert min(dict(g.degree()).values())>=4 and g.degree(u)<=5
            previous = None
            for k in (0,1):
                core,last = core_pair(g,u,2,k,lambda:marker(1,1))
                for h in range(5):
                    full = cells(core,last,4,3,h)
                    J = full.subgraph(range(6,len(full)))
                    assert len(J)==2*(len(g)+8)+4+4*8+3*12
                    assert J.number_of_edges()==2*(g.number_of_edges()+12)+4+4*12+3*36
                    degrees = dict(J.degree())
                    assert nx.is_connected(J) and 2==min(degrees.values())<=max(degrees.values())==6
                    if previous is not None:
                        assert previous==degrees
                    previous = degrees
                    stages += 1
            return len(independent(g))
        assert regular_split(base,callback)==len(independent(base))
    print("min-degree source/control graphs",stages)
    for n in (6,30):
        sch = Schedule(n,36)
        assert 0<=sch.outside-64000*sch.budget<36
        for s in range(1,n+1):
            for f,k in product(range(s,3*s+1),range(2)):
                a,b = sch.blocks(s,f,k)
                assert abs(3*8*a-2*sch.outside)<=12*sch.budget
                assert abs(3*12*b-sch.outside)<=12*sch.budget
    print("terminal tables, three degree ranges and two tilt factors passed")


def decimal_total(sch,k,h,odd,rounding):
    with localcontext() as c:
        c.prec,c.rounding,c.Emax,c.Emin = 80,rounding,10**17,-10**17
        r = sch.copies
        # Component K6 from a one-vertex deletion in K7.
        a,b = sch.blocks(6,15,k)
        def convert(M):
            return tuple(map(Real,M))
        acc = times(times(power(convert(HIGH),h),power(convert(LOW),a-h)),
                    power(convert(D),b))
        free,taken = (fan_decimal(8,p,odd) for p in (False,True))
        x,y = Real(7*4**k),Real(6*2**k)
        l,m = advance((5*free,2*taken),r,(x,y))
        l,m = advance((l,m),r,(Real(4*4**(1-k)),Real(3*2**(1-k))))
        z = l*(acc[0]+acc[1])+m*(acc[2]+acc[3])
        back = sum(advance(tuple(fan_decimal(7,p,odd) for p in (False,True)),
                           sch.order-1,(Real(1),Real(1))))
        return z,back


def sweep():
    for k in (0,1):
        sch = Schedule(7,36*140000)
        a,b = sch.blocks(6,15,k)
        def bracket(h,odd=False):
            return [decimal_total(sch,k,h,odd,r) for r in (ROUND_FLOOR,ROUND_CEILING)]
        def above(h):
            (x,v),(y,w) = bracket(h)
            assert x<=y and v<=w and (x>w or y<v)
            return x>w
        lo,hi = 0,a
        while hi-lo>1:
            j = (lo+hi)//2
            if above(j):
                hi = j
            else:
                lo = j
        assert not above(lo) and above(hi)
        row = []
        for h in (0,lo,hi,a):
            (x,v),(y,w) = bracket(h)
            (xx,vv),(yy,ww) = bracket(h,True)
            with localcontext() as c:
                c.prec,c.rounding,c.Emax,c.Emin = 70,ROUND_FLOOR,10**17,-10**17
                lnum,lden = xx+vv,x+v
                c.rounding = ROUND_CEILING
                high = int((yy+ww)*10**9/lden)
                hden = y+w
                c.rounding = ROUND_FLOOR
                assert int(lnum*10**9/hden)==high
                row.append(high)
        assert row[3]-row[0]>500100000
        print("j,k,counts,crossing,prices",sch.order,k,a,b,hi,row)


def integer_inversion():
    r = 200
    out = []
    for k in (0,1):
        v,w = counts(1,1)[0],counts(1,1,True)[0]
        x,y = 7*4**k,6*2**k
        plain = sum(advance((v*x,w*y),r-1,(x,y)))
        l,m = advance((5*v,2*w),r,(x,y))
        l,m = advance((l,m),r,(4*4**(1-k),3*2**(1-k)))
        def total(h):
            i,j,s,t = chain(300,30,h)
            return l*(i+j)+m*(s+t)
        back = total(150)
        assert total(0)<<16<back and total(300)>back<<16
        def answer(h):
            q = total(h)
            return (q>back<<16 or (q<<16>back and h%2==1))
        pos,estimate = boundary(300,30,back,answer,7*dummy(r,k))
        assert not answer(pos-1) and answer(pos)
        assert F(1,1<<19)<F(plain,estimate)<1<<18
        out.append(F(estimate,1<<r) if k else estimate)
    _,value = invert(6,r,*out,d=1,leaves=1)
    assert 6<value<8
    print("raw K6 count after two hostile crossings",value)


def physical(decorated):
    g = front(3)
    back = calibration(12,1)
    packet = two_layers(g,back,services=19,sources=22)
    rich,_ = triangle_rich_cubic(packet.prism)
    case = independent_set_print(rich,decorated,repeats=1,seed=132571)
    pins = physical_pins(case,case.frame(0,Random(8147)))
    printed = case.native.printed
    reader = NumberedCyclicSAT(printed)
    obs,pair = packet.physical(case)
    dig = stream_digest(printed)
    assert dig==("7b26a9ffa2a74a80b08c3d8dc8201b142bdec6410fab2b498633e1cd8b306feb",
                 "0b6bf23c3f6c6cd36810f86e2cadb5ad2ed5aa8fc49be53a274434109aa677c9")[decorated]
    weight = grid_weight(COLD_CELL)**(2*len(rich)+31)
    model = ParityReference(reader,pins,obs,weight=weight)
    lo,hi = from_names(model,pins,pair,1,2,minimum=True)
    assert lo<=F(737,1389)<=hi
    result = coin((lo,hi),model.fiber.logical_count*model.law.q,Random(7817))
    assert result is not None
    print("measured minimum",dig,pair,float(lo),float(hi),result,flush=True)


if __name__=="__main__":
    tests()
    joined()
    integer_inversion()
    sweep()
    if "--physical" in argv:
        for dec in (False,True):
            physical(dec)
