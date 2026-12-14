"""Full derivative spaces when ranks one and two are absent.

The search takes only a public quadratic list. The exponential controls check
the projection and the actual words independently on the displayed samples.
"""
from collections import Counter
from itertools import product

from choosing_two_affine_factors_by_their_common_difference import (
    acquire, apply, basis, column, compressed, restrict, solve as before,
    transversal, triangular, units, values)
from keeping_an_extra_test_live_on_mixed_quadratic_rows import (
    choose_known, ideal, joint, proposals, pullback, sections)
from repairing_private_pairs_on_a_common_quadratic_space import mixed
from testing_public_signed_triples_without_a_complete_border import encode


def direct(n,F):
    """Two moving products beyond ordered guards, with a rank-three trial.

    Sound statuses on all inputs. Completeness uses the rank floor, a full
    product basis and the ordered base plus two products promise.
    """
    if ideal(n,F,5)({0}):
        return "empty",None,None
    H,lost=sections(n,F)
    if lost:
        return "outside",None,None
    for v,d,K,guards,L in proposals(n,H,3,4):
        if not triangular(n,K):
            continue
        assert len(L)==2
        for h in guards:
            m,T,lift=restrict(n,K,[h])
            w=pullback(m,joint(L),lift)
            x=choose_known(m,T,w,[])
            if x is not None:
                y=lift(x)
                assert not values(F,y)
                return "verified",y,(v,d)
    return "outside",None,None


def rank(F,v):
    return len(basis(column(F,v)))


def projection(n,F):
    """Check every direction, using the known first coordinate only for scoring."""
    profile=Counter(rank(F,v) for v in range(1<<n))
    assert not profile[1] and not profile[2] and profile[3]
    image=list(basis(column(F,1)))
    assert len(image)==3
    plane=[apply(image,x) for x in range(1,8)]
    V=transversal(n,F,plane)
    B=compressed(n,F,V)
    columns={tuple(column(F,apply(B,z))) for z in range(1<<len(B))}
    # The first coordinate in a fixed form is x2 on these examples.
    assert any(label&4 for label in plane)
    masks={sum(1<<i for i,a in enumerate(col) if a&4) for col in columns}
    assert len(masks)==len(columns)==1<<len(B)
    assert all(not mask&~(3|(3<<(len(F)-2))) for mask in masks)
    assert len(B)<=4
    assert len(V)-len(B)==profile[0].bit_length()-1
    return profile,B


def multiply(a,b):
    row=set()
    for x in a:
        for y in b:
            row ^= {x|y}
    return row


def path(n):
    assert n>=8
    S={0,*units(n)}
    F=[{3<<i} for i in range(n-1)]
    return F+[multiply(S,{0,2,4,1<<(n-1)}),
              multiply(S^{1<<(n-3)},{0,8,16,32})]


def four():
    # x,w, four check flags, three pairs, y,z. Prefix shifts and simultaneous
    # pair flips give all 16 classes of the first image.
    F=[{3},{66,1026,130,6,10,18},{132,4,8196,36,68,1028,2052,12},
       {40,8,72,136},{4112,272,2064,528,1040},{96,1056,2080,160},
       {4160},{8320},{4352},{8704},{5120},{10240},set(),set(),
       {4160,4097,66,3,4608,514,4224,130,5120,1026,4100,6,6144,2050},
       {8448,8193,258,3,8320,130,8704,514,10240,2050,8208,18}]
    for i,t in enumerate(F[:-2]):
        assert all(m&-m==1<<i for m in t)
    assert F[-2]==multiply({1,4,64,128,512,1024,2048},{2,4096})
    assert F[-1]==multiply({1,16,128,256,512,2048},{2,8192})
    return F


def matched(positive):
    # Change the affine tail by complementing one factor.
    F=[{9,17,33},{2,10,34,6},{20,4,12,36},{8,40},{16,48},{32},
       multiply({0,32,2,4,8,16},{8,1}),
       multiply({0,8,2,32},{1,4,8,16} if positive else {0,1,4,8,16})]
    return F


def signed(n,F,sign):
    rows,_=encode(n,mixed(n,F,37),sign,13)
    m,H,expand,_,_=acquire(rows)
    assert n==m
    actual=[x for x in range(1<<n) if not values(H,x)]
    status,x,trace=direct(n,H)
    prior=before(n,H,certify=True)[0]
    print("signed",n,sign,len(rows),len(actual),prior,status,x,trace,flush=True)
    if not actual:
        assert status=="empty"
        return None
    assert status=="verified" and x in actual and prior=="outside"
    word=expand(x)
    assert all(any(word[abs(i)]==int(i>0) for i in row) for row in rows)
    return rows,word


def run():
    F=four()
    profile,B=projection(14,F)
    assert profile[3]==45 and B==[1,192,768,3072]
    assert sum(not values(F,x) for x in range(1<<14))==822
    print("four",B,profile,flush=True)
    for n in range(8,13):
        F=path(n)
        hist,B=projection(n,F)
        assert B==[1] and hist[0]==1
        count=sum(not values(F,x) for x in range(1<<n))
        print("path",n,hist[3],count,flush=True)
    # Add two common periods, then hide their coordinates in the public chart.
    F=path(8)
    hist,B=projection(10,F)
    assert hist[0]==4 and B==[1]
    status,x,trace=direct(10,mixed(10,F,37))
    assert status=='verified'
    print('periods',hist[0],x,trace,flush=True)
    for positive in (False,True):
        F=matched(positive)
        assert sum(not values(F,x) for x in range(64))==int(positive)
        hist,B=projection(6,F)
        assert hist[3]==(7 if positive else 5) and B==[1]
        for sign in (0,1):
            signed(6,F,sign)
    for n,sign in product((8,9,10),(0,1)):
        signed(n,path(n),sign)


if __name__=="__main__":
    run()
