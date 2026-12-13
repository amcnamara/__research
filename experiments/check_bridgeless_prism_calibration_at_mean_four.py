"""Independent exact counts, hostile bisections and the actual seven-layer rates."""
from decimal import Decimal as Real, ROUND_CEILING, ROUND_FLOOR, localcontext
from fractions import Fraction as F
from itertools import product
from math import prod

import networkx as nx

from check_named_degrees_and_errors_in_the_prism_tilt import count
from check_no_leaves_in_the_fixed_density_prism_front import brute, fan_decimal
from connected_unit_counts_from_a_prism_edge_with_equal_neighborhoods import (
    marker, counts, path_sum,
)
from no_leaves_in_the_fixed_density_prism_front import (
    HIGH, LOW, D, power, chain, product as times,
)
from closing_the_degree_four_prism_exterior_around_a_deleted_edge import (
    CELL, VACANT, OCCUPIED, Ring, advance, cells, closed_front, dummy_strip,
    substitute, boundary, calibration, two_layers,
)

L,U = F(1618033,10**6),F(1618034,10**6)


def lone_ring():
    for copies in (1,2,3):
        by_label = None
        for h in range(3*copies+1):
            J = cells(nx.empty_graph(1),0,3*copies,copies,h)
            J.remove_node(0)
            J.add_edge(36*copies-5,1)
            assert nx.is_connected(J) and not list(nx.bridges(J))
            assert len(J)==36*copies and J.number_of_edges()==72*copies
            assert J.degree(3)==2 and max(dict(J.degree()).values())==6
            if by_label is None:
                by_label = dict(J.degree())
            assert by_label==dict(J.degree())
            r = chain(3*copies,copies,h)
            Z = r[0]+r[3]
            assert count(J)==Z
            assert sum(d==2 for d in by_label.values())==18*copies
            if h not in (0,3*copies):
                continue
            if copies<3:
                assert brute(J)==Z
            # The positive larger eigenvalue is above trace/2.
            t = (U if h and copies>1 else L)**len(J)
            test = t*t-Z*t+r[0]*r[3]-r[1]*r[2]
            assert t>Z/2 and (test<0)==(h>0 and copies>1)
            assert (Z>t)==(h>0 and copies>1)
            blocked = count(J.subgraph(set(J)-{3}))
            assert Z<=2*blocked
            print("ring vertices,high,total,blocked",len(J),h,Z,blocked)
    # Degree-product raised to 36. One period has three sparse units.
    assert 67**108*127**36>U**1296
    assert 67**90*127**39*7**27<L**1296


def transfer_tests():
    for x,tbl in enumerate((VACANT,OCCUPIED)):
        rows = []
        for i,j in product(range(2),repeat=2):
            legal = [m for m in range(128) if m>>6==x and
                     not (i and m>>2&1 or j and m>>3&1) and
                     all(not (m>>a&1 and m>>b&1) for a,b in CELL)]
            rows.append(len(legal))
        assert tuple(rows)==tbl
    assert tuple(2*a-3*b for a,b in zip(VACANT,OCCUPIED))==(1,1,1,0)
    assert all(5*q>=6*p and 2*q<=3*p for q,p in zip(HIGH,LOW))
    for d in range(7,101):
        for r in (36,72,36*6400*d,36*123456789*d):
            sch = Ring(d,r)
            assert 0<=sch.outside-64000*sch.budget<36
            for s in range(7,d+1):
                a,b = sch.blocks(s)
                assert abs(24*a-2*sch.outside)<=6*sch.budget
                assert abs(36*b-sch.outside)<=3*sch.budget
    print("terminal masks and schedules",4*sum(range(1,95)))


def source(blocks):
    # Cutting the first edge leaves a chain of opened complete graphs.
    graph = nx.Graph([(0,7*blocks-1)])
    for i in range(blocks):
        j = 7*i
        graph.add_edges_from((u+j,v+j) for u,v in nx.complete_graph(7).edges if (u,v)!=(0,6))
        if j:
            graph.add_edge(j-1,j)
    assert not list(nx.bridges(graph))
    return graph


def weights(g):
    edge = next(iter(g.edges))
    core = g.copy()
    core.remove_edge(*edge)
    assert len(list(nx.bridges(core)))==len(g)//7-1
    table = []
    for i,j in product(range(2),repeat=2):
        hide = set(edge)
        for v,bit in zip(edge,(i,j)):
            if bit:
                hide.update(core[v])
        table.append(count(core.subgraph(set(core)-hide)))
    A,B = (sum(a*b for a,b in zip(t,table)) for t in (VACANT,OCCUPIED))
    assert 2*A-3*B==count(g)==sum(table[:3])
    assert F(5,8)<=F(B,A)<=F(7,11)
    return A,B


def ring_total(A,B,v,w,r,k,chain_matrix,*,cast=int):
    # The marker is attached to a neighbor of the first dummy spine vertex.
    def site(x,y):
        return x,y,x,cast(0)
    x = site(cast(A*4**k),cast(B*2**k))
    root = site((2*v+w)*4**(1-k),v*2**(1-k))
    y = site(cast(3*4**(1-k)),cast(2**(1-k)))
    t = times(times(power(x,r),root),times(power(y,r-1),chain_matrix))
    return t[0]+t[3]


def small_joined():
    base,_ = marker(1,1)
    v,w = counts(1,1)[0],counts(1,1,True)[0]
    n = len(base)
    runs = 0
    for blocks in (1,3):
        g = source(blocks)
        A,B = weights(g)
        r,a,b = 4,len(g)+1,1
        m = r*(len(g)+13)+8*a+12*b
        back = calibration(m+n,1)
        by_label = first = None
        for k,h in product(range(2),range(a+1)):
            front = closed_front(g,r,k,a,b,h,attachment=lambda:marker(1,1))
            J = front.subgraph(range(n,n+m))
            assert len(J)==m and J.number_of_edges()==2*m
            assert nx.is_connected(J) and not list(nx.bridges(J))
            assert 2==min(dict(J.degree()).values()) and max(dict(front.degree()).values())==6
            if by_label is None:
                by_label = dict(front.degree()),dict(J.degree())
            assert by_label==(dict(front.degree()),dict(J.degree()))
            packet = two_layers(front,back)
            info = (packet.taps,packet.common,len(packet.prism),len(packet.checks))
            if first is None:
                first = info
            assert info==first
            c = chain(a,b,h)
            z = ring_total(A,B,v,w,r,k,c)
            assert z==count(front)
            charged = sum(advance((v*A*4**k,w*B*2**k),r-1,(A*4**k,B*2**k)))
            scale = dummy_strip(r,k)*(c[0]+c[1])*charged
            assert scale<=16*z and z<=2*scale
            if h:
                assert 6*prev<=5*z and 2*z<=3*prev
            prev = z
            runs += 1
        print("joined order,A,B,old count,measured",m,A,B,2*A-3*B,first)
    assert runs==64


def hostile():
    r = 512
    a,b = 17*r//4,r
    v,w = counts(1,1)[0],counts(1,1,True)[0]
    A,B = 88,56
    def signal(k,h):
        return ring_total(A,B,v,w,r,k,chain(a,b,h))
    back = signal(0,a//2)
    def phi(r,t):
        return path_sum(r,t,v,w)
    for k in (0,1):
        assert (signal(k,0)<<16)<back and signal(k,a)>(back<<16)
    for i,j in product(range(3),repeat=2):
        out = []
        for k,mode in enumerate((i,j)):
            def answer(h):
                total = signal(k,h)
                return total>back<<16 or (total<<16>back and (False,True,h%2==0)[mode])
            pos,estimate = boundary(a,b,back,answer,dummy_strip(r,k))
            assert answer(pos) and not answer(pos-1)
            target = (A*4**k)**r*phi(r,F(B,A*2**k))
            assert F(1,1<<21)<estimate/target<1<<18
            out.append(estimate)
        old = substitute(7,r,out,evaluate=phi)
        print("hostile answers",i,j,old,float(old/8))
        assert 4<old<16


def decimal_total(sch,k,h,odd,rounding):
    with localcontext() as c:
        c.prec,c.rounding,c.Emax,c.Emin = 80,rounding,10**17,-10**17
        a,b = sch.blocks(7)
        def convert(M):
            return tuple(map(Real,M))
        acc = times(times(power(convert(HIGH),h),power(convert(LOW),a-h)),
                    power(convert(D),b))
        v,w = (fan_decimal(8,p,odd) for p in (False,True))
        z = ring_total(88,56,v,w,sch.copies,k,acc,cast=Real)
        back = sum(advance(tuple(fan_decimal(7,p,odd) for p in (False,True)),
                           sch.order-1,(Real(1),Real(1))))
        return z,back


def sweep():
    # epsilon=1/2, order seven, K7.
    sch = Ring(7,36*89600)
    a,b = sch.blocks(7)
    for k in (0,1):
        def bracket(h,odd=False):
            return [decimal_total(sch,k,h,odd,z) for z in (ROUND_FLOOR,ROUND_CEILING)]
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
        print("j,k,lengths,crossing,prices",sch.order,k,a,b,hi,row)


if __name__=="__main__":
    transfer_tests()
    lone_ring()
    small_joined()
    hostile()
    sweep()
