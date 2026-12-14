"""Check each row certificate on public equations before any search for a zero.

The small reference computes the longest possible chain of support normals
from truth vectors. The large control verifies a prescribed kernel directly.
"""
from collections import Counter
from functools import reduce
from operator import or_

from certifying_the_original_guard_order_before_witness_search import (
    recognize,check,data,write,lift_mask)
from check_all_rank_one_paths_by_growing_truth_support_normals import (
    Cube,bases,span)
from choosing_two_affine_factors_by_their_common_difference import (
    acquire,add,restrict,units)
from keeping_an_extra_test_live_on_mixed_quadratic_rows import (
    choose_known,divide,evaluate,joint)
from probing_the_projection_of_a_large_guard_difference_space import blocks,wide
from repairing_private_pairs_on_a_common_quadratic_space import mixed
from testing_two_hidden_conditions_on_signed_guarded_triples import (
    answers,encode,hanging)


def full():
    cube=Cube(3,[])
    counts=Counter()
    kinds=Counter()
    for V in bases(len(cube.terms)):
        F=[{t for i,t in enumerate(cube.terms) if v>>i&1} for v in V]
        log=[]
        W=recognize(3,F,2,log)
        S=span(cube.word(f) for f in F)
        d=cube.deficiency(S)
        assert (W is None)==(d>2),(F,W,d,log)
        if W is not None:
            assert len(W.extra)==d and check(3,F,2,W)
            kinds.update({l[0] for l in log})
        counts[d,reduce(or_,S,0)!=cube.all]+=1
    print("three-bit spaces",sorted(counts.items()),kinds,flush=True)
    assert [(counts[d,True],counts[d,False]) for d in range(5)]==[
        (2739,0),(9912,7170),(2268,6461),(72,581),(0,9)]
    assert sum(counts.values())==29212


def adverse():
    F=[{9,3,5},{10,18,6},{4,12,36},{40},{48},
       {0,32,4,8,40,12,16,24}]
    assert len(recognize(6,F,1).extra)==1
    n,H,_=restrict(6,F,[{2,4,8}])
    assert n==5 and recognize(n,H,1) is None
    W=recognize(n,H,2)
    assert check(n,H,2,W) and not check(n,H,1,W)
    cube=Cube(n,H)
    assert cube.deficiency(cube.root)==2 and len(answers(n,H))==10
    bad=[W._replace(flags=(W.flags[1],)+W.flags[1:]),
         W._replace(activations=(2,)+W.activations[1:]),
         W._replace(selectors=(1,)+W.selectors[1:]),
         W._replace(extra=(W.extra[1],)*2)]
    assert all(not check(n,H,2,B) for B in bad)
    print("adverse",W,flush=True)
    for d,G,h in [(0,[],0),(0,[set(),{0},{0}],1),
                  (3,[{1},{1},set(),{0,1}],1),(4,[{3,12}],1)]:
        U=recognize(d,G,2)
        assert len(U.extra)==h and check(d,G,h,U)


def branches(k):
    n,F=blocks(k)
    wide(k)
    x,_,_,_,*U=units(n)
    y,r,s=U[:k],U[k:2*k],U[2*k:]
    path=[(F[4+3*i],r[i]) for i in range(k)]
    path+=[(F[5+3*i],s[i]) for i in range(k)]
    path+=[(F[3+3*i],y[i]) for i in range(k-1,-1,-1)]
    print("three prescribed kernels",k,flush=True)
    for mask in (7,2,4):
        K,_=divide(F,mask)
        # Verify an explicit suffix chain at every size, even on K7.
        _,word,cols=data(n,K)
        W=write(n,word,cols,path+([] if mask==7 else [(F[0],x)]))
        assert check(n,K,2,W) and len(W.extra)==1+(mask==7)
        assert check(n,F,2+(mask==7),lift_mask(n,F,mask,W))
        if k>3:
            continue
        # Ask the blind recognizer directly about this particular kernel.
        B=recognize(n,K,1)
        assert (B is None)==(mask==7)
        if B is not None:
            parent=lift_mask(n,F,mask,B)
            assert parent.extra==((1,) if k==2 and mask==2 else (1,2))
            assert check(n,F,2,parent)
            print("promoted",mask,parent.extra,flush=True)
    if k<=3:
        H=recognize(n,F,2)
        assert len(H.extra)==k-1 and check(n,F,2,H)


def triangles(t):
    return [{e<<(3*i)} for i in range(t) for e in (3,5,6)]


def signed(n,F,sign,expected,count,preserve=False):
    rows,_=encode(n,mixed(n,F,37),sign,13,preserve=preserve)
    d,R,expand,_,_=acquire(rows)
    assert d==n
    W=recognize(d,R,2)
    assert (W is None)==(expected is None)
    if W is not None:
        assert check(d,R,2,W) and W.extra==expected
    # Witness and count checks start only here.
    X=answers(d,R)
    assert len(X)==count
    if W is None:
        print("outside",len(rows),sign,count,flush=True)
        return
    x=choose_known(n,[add(R,u) for u in W.selectors if u],
                   joint([R[i] for i in W.extra]),[])
    print("inside",len(rows),sign,count,W.extra,x,flush=True)
    if not X:
        assert x is None
        return
    assert x in X and not any(evaluate(f,x) for f in R)
    word=expand(x)
    assert set(word)=={abs(l) for c in rows for l in c}
    assert all(any(word[abs(l)]==int(l>0) for l in c) for c in rows)
    return rows,word


if __name__=="__main__":
    adverse()
    for k in (2,3,14):
        branches(k)
    assert recognize(6,[{0}]+triangles(2),2) is None
    for sign in (0,1):
        signed(6,triangles(2),sign,(0,1),16)
        signed(9,triangles(3),sign,None,64)
        signed(*hanging(0),sign,(0,4),9,True)
        signed(*hanging(0,True),sign,(0,3),0,True)
    full()
