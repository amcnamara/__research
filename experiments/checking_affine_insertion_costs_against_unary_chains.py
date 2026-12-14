"""Test the unary insertion threshold independently by truth supports."""
from collections import Counter
from functools import cache
from itertools import permutations
from random import Random

from check_all_rank_one_paths_by_growing_truth_support_normals import (
    Cube,bases,dim,span)
from choosing_two_affine_factors_by_their_common_difference import (
    acquire,add,first,thin)
from check_public_translations_after_resolving_flag_values import encode
from inserting_unary_guards_between_ordered_polar_planes import (
    fill,plane,polar,sample)
from acquiring_an_order_before_mixed_affine_readouts import order
from check_all_affine_moves_against_the_public_directions import answers
from minimizing_affine_tests_on_lifted_polar_families import best
from one_guard_readouts_by_binary_group_products import accepts
from repairing_private_pairs_on_a_common_quadratic_space import linear_chart,mixed


def reference(c,F):
    S=span(c.word(f) for f in F)
    planes={}
    unary=[]
    parts=set()
    for w in S:
        p=frozenset(polar(c.anf(w)))
        parts.add(p)
        Q=c.facets(w)
        if Q:
            N=span(c.lines[t] for t in Q)
            if p:
                assert planes.setdefault(p,N)==N
            else:
                unary.append(N)
    def cost(P):
        if any(p not in planes for p in P):
            return
        @cache
        def more(i,W):
            if i==len(P):
                best=0
            elif not planes[P[i]]<=W:
                best=more(i+1,span(W|planes[P[i]]))
            else:
                best=-100
            for U in unary:
                if not U<=W:
                    best=max(best,1+more(i,span(W|U)))
            return best
        z=more(0,span([]))
        if z>=0:
            return dim(S)-z-len(P)
    return sorted(parts-{frozenset()},key=sorted),cost


def census():
    c=Cube(3,[])
    tests=Counter()
    spaces=Counter()
    for V in bases(len(c.terms)):
        F=[{t for i,t in enumerate(c.terms) if v>>i&1} for v in V]
        parts,cost=reference(c,F)
        m=(len(parts)+1).bit_length()-1
        spaces[m]+=1
        # Above two, the first plane uses two of only three dimensions.
        # One independent order suffices to check that inevitable refusal.
        orders=permutations(parts,m) if m<3 else [tuple(thin(3,parts))]
        optimum=None
        for P in orders:
            h=cost(P)
            C=fill(3,F,P)
            assert (C is None)==(h is None)
            if C is not None:
                optimum=h if optimum is None else min(optimum,h)
                assert len(C.outputs)==h
                for x in c.X:
                    y=sum(((((v>>1)&x).bit_count()^v)&1)<<i
                          for i,v in enumerate(C.chart.flags))
                    assert accepts(C.flags,C.tests,y)==all(
                        not (c.word(f)>>x)&1 for f in F)
            tests[h]+=1
        opt=best(3,F,2)
        assert (opt is None)==(optimum is None)
        if opt is not None:
            assert len(opt.outputs)==optimum
    print("three bits",spaces,tests,flush=True)
    assert tests=={None:68464,0:4377,1:16242,2:4382,3:42}
    assert sum(spaces.values())==29212


def traps(k):
    F=[]
    C={0}
    for i in range(k):
        a,b,c,d,e,f=[1<<(6*i+j) for j in range(6)]
        F.extend(({a|b},{c|d},{e|f},{e,a},{f,c}))
        C|={b,d}
    return F+[C]


def gap(k):
    n=6*k
    R=traps(k)
    assert first(n,R) is None
    seed=41
    B=linear_chart(n,R,seed)
    P=[polar(f) for f in B]
    H=mixed(n,R,seed)
    assert first(n,B) is None
    good=P[2::5]+P[:5*k:5]+P[1::5]
    bad=P[:5*k:5]+P[1::5]+P[2::5]
    a,b=fill(n,H,good),fill(n,H,bad)
    assert len(a.outputs)==1 and len(b.outputs)==k
    x=sample(n,H,a,Random(36).getrandbits)
    assert x is not None
    print("growth",k,len(a.outputs),len(b.outputs),x,flush=True)


def cross():
    return [{3},{12},{17,20},{34,40}]


def direct():
    polar_rows=cross()
    F=polar_rows+[{16},{32}]
    assert first(6,F) is None
    assert [t for t in range(1,16) if len(plane(6,add(polar_rows,t)))==2]==[1,2,4,8]
    _,cost=reference(Cube(6,[]),F)
    profile=Counter()
    for order_ in permutations(polar_rows):
        h=cost(tuple(map(frozenset,order_)))
        W=fill(6,F,order_)
        assert (None if W is None else len(W.outputs))==h
        profile[h]+=1
    assert profile=={None:12,2:4,1:8}
    assert len(best(6,F,2).outputs)==1
    assert best(6,F,1) is None
    assert fill(3,[{3},{5,4},{1}],[{3,5},{5}]) is None
    assert fill(3,[{3,4},{4,0}],[{3}]) is None
    print("crossing",profile,flush=True)


def signed(sign,negative=None):
    F=cross()
    seed=24
    if negative is None:
        F.extend([{16},{32}])
        count=9
        before=2
    else:
        seed=1
        F.extend([{16,0},{32,0},{1,0}])
        if negative:
            F[1].add(4)
        count=int(not negative)
        before=1+int(negative)
    rows,_=encode(6,mixed(6,F,seed),sign,13,preserve=True)
    n,H,expand,_,_=acquire(rows)
    W=best(n,H,2)
    assert len(W.outputs)==1
    P=order(n,H,2)
    assert len(fill(n,H,P).outputs)==before
    x=sample(n,H,W,Random(94).getrandbits)
    X=answers(n,H)
    assert len(X)==count
    print("signed",len(rows),sign,count,before,len(W.outputs),x,flush=True)
    if not X:
        assert x is None
        return
    assert x in X
    w=expand(x)
    assert set(w)=={abs(l) for c in rows for l in c}
    assert all(any(w[abs(l)]==int(l>0) for l in c) for c in rows)
    return rows,w


if __name__=="__main__":
    direct()
    for k in (2,3,7,12):
        gap(k)
    for sign in (0,1):
        for neg in (None,False,True):
            signed(sign,neg)
    census()
