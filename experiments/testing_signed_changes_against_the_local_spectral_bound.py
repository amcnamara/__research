"""Hostile tests of the bounded-vertex spectrum. Both signs are printed."""
from fractions import Fraction as Q
from math import comb
from random import Random
from double_hits_against_the_best_parity_at_exact_distance import masks
from fixed_weight_responses_to_a_bounded_number_of_public_changes import (
    optimum,indices,outcomes,
)
from testing_a_double_hit_on_the_two_signed_public_words import (
    fixture,rename,relabel,satisfied,
)


def signed():
    for seed,target in [(728,6),(2812,12)]:
        F=fixture(seed,target,True)
        n,H=F.full()
        perm,T=rename(n,H,Random(971+seed))
        for N in (6,8):
            entries=indices(n,T,N)
            words=[relabel(x,perm) for x in F.pair(target)]
            assert satisfied(T,*words)
            print('raw',seed,N,[outcomes(entries,2,q,*words) for q in range(5)])


def extreme():
    # For one outer character and each q-bit pattern take any reply
    # sign, fixed positive at zero. Enumerate even nonsymmetric replies.
    num=rows=0
    for n in range(4,11,2):
        for r in range(2,n,2):
            best=0
            for q in range(4):
                z=(1<<q)-1
                actual=None
                for w in range(n-q+1):
                    groups=[0]*(1<<q)
                    for hit in masks(n,r):
                        groups[hit&z]+=(-1)**((hit>>q)&((1<<w)-1)).bit_count()
                    for answers in range(0,1<<(1<<q),2):
                        v=sum(c*(-1)**((answers>>j)&1) for j,c in enumerate(groups))
                        if actual is None or v<actual:
                            actual=v
                        rows+=1
                b=optimum(n,r,q)[0]
                assert b==Q(-actual,comb(n,r)) and b>=best
                if q==1:
                    assert b==best
                best=b
                num+=1
    print('local profiles',num,rows)


def asymptotics():
    for k in (8,16,32,64,128,256):
        n=k*k
        r=2*k
        plain=optimum(n,r,0)[0]
        assert plain>0
        scale=[]
        for q in (2,3,4):
            b,w,t=optimum(n,r,q)
            inc=(b/plain-1)*n/(2*r*comb(q,2))
            assert inc>0
            scale.append(round(float(inc),6))
        print('sparse',n,r,scale)
    # A change from vanishing to constant relative density.
    for k in (16,64,256,1024):
        n=8*k
        b=optimum(n,2*k,0)[0]
        c=optimum(n,2*k,2)[0]
        ratio=c/b
        print('quarter',n,ratio.numerator.bit_length()-ratio.denominator.bit_length())
        assert c>b and (k<256 or ratio>2**(n//80-10))


if __name__=='__main__':
    signed()
    extreme()
    asymptotics()
