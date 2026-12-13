"""Root fingerprints, fixed-length calibrated rates, and an averaged query bound."""

from collections import Counter
from decimal import Decimal as D, ROUND_CEILING, ROUND_FLOOR, localcontext
from fractions import Fraction as F
from itertools import product
from math import comb

import networkx as nx
import numpy as np

from check_the_connected_prism_front_at_one_fixed_back_length import fan_decimal
from identical_root_vacancies_at_the_measured_prism_marker import (
    BACK, FRONT, ROOT, Palette, advance, capacities, spine, tree,
)


def subcounts(g,u,parent=None):
    a,b = 1,1
    for v in g[u]:
        if v != parent:
            x,y = subcounts(g,v,u)
            a,b = a*(x+y),b*x
    return a,b


def counts():
    for bit in range(2):
        g = tree(bit)
        assert nx.is_tree(g) and [g.degree(i) for i in range(10)]==[3,4,2,1,1,1,2,2,1,1]
        masks = [i for i in range(1024) if not any((i>>v)&(i>>u)&1 for v,u in g.edges)]
        totals = Counter((i>>ROOT)&1 for i in masks)
        assert (totals[0],totals[1]) == subcounts(g,ROOT) == (17*(8+bit),5*(8+bit))
    t = 0
    for m in range(1,9):
        palette = Palette(m,small=True)
        old = palette.base
        entries = list(palette.front.edges)
        start = 2*old.sources-len(palette.front)
        tokens = {old.checks[start+2*i+j][0]:e[j]
                  for i,e in enumerate(entries) for j in (0,1)}
        for bits in product(range(2),repeat=m):
            g,_,_ = spine(bits,True)
            packet = palette.packet(bits)
            edges = {tuple(sorted(tokens[packet.checks[start+2*i+j][0]] for j in (0,1)))
                     for i in range(len(entries))}
            assert edges == {tuple(sorted(e)) for e in g.edges}
            assert sum(a!=b for a,b in zip(packet.checks,old.checks,strict=True))==3*sum(bits)
            terminal = g.subgraph(range(6,len(g)))
            c = 8**(m-sum(bits))*9**sum(bits)
            u,v = advance((22,17),m-1,(22,17))
            assert subcounts(terminal,6)==(c*u,c*v)
            if m==2:
                print("two sites",bits,c*u,c*v)
                assert (u,v)==(858,374)
            t+=1
    print("path cases",t)


def power(x,n):
    a = D(1)
    while n:
        if n&1:
            a *= x
        x *= x
        n >>= 1
    return a


def rates(m,weight,t,h,n,odd,rounding):
    with localcontext() as ctx:
        ctx.prec,ctx.rounding,ctx.Emax,ctx.Emin = 70,rounding,10**14,-10**14
        mult = power(D(8),m-weight)*power(D(9),weight)
        x = D(22)*fan_decimal(8,False,odd)*mult
        y = D(17)*fan_decimal(8,True,odd)*mult
        a = advance((x,y),m-1,(D(22),D(17)))
        b = advance(a,h,(D(24),D(2)))
        hi = sum(advance(b,t-h,(D(11),D(4))))
        lo = sum(advance((fan_decimal(7,False,odd),fan_decimal(7,True,odd)),n-1,(D(1),D(1))))
        return hi,lo,hi+lo


def marked(m):
    base = FRONT+11*m
    t,n = 12*base,73*base
    def both(weight,h,odd=False):
        return [rates(m,weight,t,h,n,odd,r) for r in (ROUND_FLOOR,ROUND_CEILING)]
    def test(h):
        (x,y,_),(u,v,_) = both(m//2,h)
        if x>v:
            return True
        assert u<y
        return False
    lo,hi = 0,t
    assert not test(lo) and test(hi)
    while hi-lo>1:
        k = (lo+hi)//2
        if test(k):
            hi = k
        else:
            lo = k
    values = []
    for shift in (-108,0,108):
        with localcontext() as ctx:
            ctx.prec,ctx.Emax,ctx.Emin = 60,10**14,-10**14
            w = m//2+shift
            (a,b,c),(d,e,f) = both(w,hi)
            (_,_,first),(_,_,last) = both(w,hi,True)
            ctx.rounding = ROUND_CEILING
            if shift>0:
                assert a > 65536*e
            if shift<0:
                assert b > 65536*d
            upper = int(10**12 * last/c)
            ctx.rounding = ROUND_FLOOR
            lower = int(10**12 * first/f)
            assert upper==lower
            values.append(lower)
    assert values[2]-values[0]>500100000000
    T,S,M = capacities(m,t,n,hi)
    side = 2*((T+S+5)//6)
    N = 38*side
    pivots = (7*N//2)*(2*N+31)+3*N
    print("switches, tiles, h, n=j",m,t,hi,n,"T,S,M",T,S,M,"P",pivots,"rates",values)
    assert M==30*(3*S+4*T-2*n-BACK)+59


def transport():
    # Exact unnormalized containment. The two layers have equal order here.
    cases = 0
    for m in range(4,11,2):
        for a in range(1,m//2):
            b = m-a
            X = np.array([x for x in range(1<<m) if x.bit_count()==a],dtype=np.int64)
            Y = np.array([y for y in range(1<<m) if y.bit_count()==b],dtype=np.int64)
            I = (X[None,:]&Y[:,None])==X[None,:]
            r = comb(b,a)
            assert (I.sum(axis=0)==r).all() and (I.sum(axis=1)==r).all()
            for i in range(m):
                diff = I & ((((X[None,:]^Y[:,None])>>i)&1)==1)
                assert max(diff.sum(axis=0))*b == max(diff.sum(axis=1))*b == (b-a)*r
                # A controlled operation on an arbitrary nonzero set of active branches.
                # Each column below is one alternative for the addressed bit.
                for sign in (1,-1):
                    left = sign*(1-2*((X>>i)&1))
                    right = sign*(1-2*((Y>>i)&1))
                    op = I*right[:,None]-I*left[None,:]
                    assert (abs(op)==2*diff).all()
                    assert (op*op).sum()==4*diff.sum()
                    cases+=1
    print("containment slices",cases)


if __name__=="__main__":
    counts()
    assert 9**108 > 2**18*8**108
    for length in (432,4096,1048576):
        marked(length)
    transport()
