"""Compare greedy omission, exact rank, complementary choices and public words."""
from collections import Counter
from itertools import product

import finding_a_cover_by_one_ternary_equation_per_square as f
from checking_the_signed_ternary_square_witness import (
    Random, printed_rows, transformed, force, score, Selector, probe, Field,
    calls, controls, packet, grid as oldgrid)
from separating_two_arcs_by_a_centred_ternary_change import neg, HIT, MISS, FOUR
from choosing_a_square_line_by_successive_ternary_probes import Trial
from a_prescribed_colour_requiring_many_changes_of_square_line import hard
from forcing_both_lines_and_branching_on_one_ternary_arc import ring
from lifting_a_signed_reading_over_a_cactus_of_square_pieces import ring as joined
from checking_a_growing_opposite_pair_cycle_against_two_line_changes import grid, wide
from looking_for_a_visible_kernel_in_one_ternary_basis import (
    bits, read, response, visible)


def shifts():
    extra=(2,0,1,2,2,1,2,2,1,2,1,2,0,0,0,1,2,0,1,2)
    T=neg(HIT)
    for j,h in enumerate(extra):
        for t in range(3*j,3*j+3):
            x,y,p=T[t]
            T[t]=(x,3*(y//3)+(y+h)%3,p)
    return T


def exchange_failure(X):
    for x in sorted(X,key=lambda s:(s.bit_count(),s)):
        for y in sorted(X,key=lambda s:((s^x).bit_count(),s)):
            for i in sorted(bits(x^y)):
                if all(x^((1<<i)|(1<<j)) not in X for j in bits(x^y)):
                    return sorted(bits(x)),sorted(bits(y)),i
    return None


def census(C,key):
    Z=Trial(C,key)
    n=len(Z.D)
    I,_=f.choose(Z.U,Z.L)
    assert len(I)==n
    A,p,b,d=response(Z.U,Z.L,I,Z.fix)
    assert not any(b) and d
    origin={}
    for row in Z.U:
        f.add(origin,row)
    tally=[]
    for mask in range(1<<n):
        B=origin.copy()
        for i,q in enumerate(I):
            f.add(B,Z.L[q^(mask>>i&1)])
        null=2*n-len(B)
        f.add(B,Z.fix)
        ok=0 not in B
        assert (null==1 and ok)==visible(A,p,mask)
        tally.append((null,ok))
    assert all(v==tally[~m][0] for m,(v,_) in enumerate(tally))
    full={m for m,(v,y) in enumerate(tally) if v==0}
    hits={m for m,(v,y) in enumerate(tally) if y}
    useful={x^(1<<j) for x in hits for j in range(n) if x^(1<<j) in full}
    assert bool(useful)==bool(hits)
    if n==12:
        assert len(full)==8*3*6**2+2*(6**3-(-3)**3)//3
    # Use the previous exchange order, starting over for each omission.
    accepted=[]
    for i in range(n):
        L=[r for j,r in enumerate(Z.L) if j//2!=i]
        J,_=f.choose(Z.U+[Z.fix],L)
        assert len(J)==n-1
        v=f.solution(Z.U+[Z.fix]+[L[q] for q in J])
        if 0 in [f.value(r,v) for r in Z.L[2*i:2*i+2]]:
            accepted.append(i)
    if n<12:
        assert not accepted
    failures=exchange_failure(full),exchange_failure(hits)
    if n==10:
        assert len(hits)==25 and len(useful)==132
        assert all(failures)
        assert not any(tally[~x][1] for x in hits)
    print("choices",len(C),key,len(full),len(useful),accepted,failures,
          sorted(Counter((v,y,tally[~m][1]) for m,(v,y) in enumerate(tally)).items()))
    return bool(hits)


def one(T,j,seed,cap=3,*,wanted=True,all_choices=False):
    C,K=transformed(printed_rows(len(T)//3,T),Random(seed))
    log=[]
    W=read(C,K[j],log,cap=cap)
    print("reading",len(C),K[j],log,flush=True)
    assert W if wanted else W is False
    if all_choices:
        assert census(C,K[j])==wanted
    if W:
        assert score(C,W)==0 and score(force(C,K[j]),W|{len(W)+1:0,len(W)+2:0})==0
    return C,K,W,log


def run():
    markers=[]
    controls()
    for seed in (37,38):
        C,K,W,L=one(neg(HIT),22,seed,all_choices=True)
        V=W|{len(W)+1:0,len(W)+2:0}
        assert [score(force(C,K[j]),V) for j in (19,22,25)]==[1,0,1]
        D=Selector(V,force(C,K[22]),seed-37)
        i=2*len(V)
        assert D.variables[i:i+2]==bytes((38-seed,seed-37))
        probe(Field(D.Q),D)
        markers.append(D.variables[i+1])
        C,K,_,_=one(neg(MISS),100,seed,4,wanted=False,all_choices=True)
        assert read(C,K[100],cap=3) is None
        one(hard(1),118,seed,all_choices=True)
        one(ring(3),4,seed,all_choices=True)
        one(neg(FOUR),40,seed)
        C,K,_,log=one(shifts(),61,seed,1)
        assert log[0][0]=="two"
        P=Trial(C,K[61])
        I,_=f.choose(P.U,P.L)
        assert not any(f.solution(P.U+[P.fix]+[P.L[k^r^int(i==h)]
                       for i,k in enumerate(I)]) for h in range(-1,len(I)) for r in (0,1))
        one(oldgrid(4),4,seed)
        for k in (1,2,8):
            C,K,_,log=one(joined(k),4,seed,2,wanted=False)
            assert log[0][2]==5
        for T,key in [(grid(7),4)]+[(wide(r),166) for r in (3,5,9)]:
            C,K,_,log=one(T,key,seed)
            assert len(log[0][3])==3
    calls(packet(),markers)


if __name__=="__main__":
    run()
