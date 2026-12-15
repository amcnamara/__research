"""A centred bit passed over a single opening. Count all terminal choices."""
from random import Random
from itertools import product

from checking_the_signed_ternary_square_witness import (
    printed_rows, transformed, force, score, Selector, probe, Field,
    calls, controls, packet)
from choosing_signed_squares_on_both_sides_of_a_two_edge_cut import read as cactus
from both_readings_of_an_open_square_circulant import read, search
from a_prescribed_colour_requiring_many_changes_of_square_line import hard

def circulant(n, closure=(1, 1)):
    # Center each cell by subtracting readings (0,1,0,2) at x,y,z,t.
    T=[]
    for j in range(n):
        for k in range(2):
            u=2*j+k
            v=2*((j+k+1)%n)+k
            a,b=(-1 if j+k+1>=n else 1),0
            if j==0 and k==1:
                a,b=closure
            e=len(T)//3
            for x in range(3):
                T.append((3*u+x,3*v+(a*(x-2*k)+b+k)%3,e))
        for h,k in product(range(2),repeat=2):
            e=len(T)//3
            for x in range(3):
                T.append((3*(2*j+h)+x,3*(2*j+k)+(x+int(h==k==0))%3,e))
    return T


def formula(n):
    assert not n%3
    h=(-1)**n
    b=(2**n-h)//3
    a=b+2*h
    # In the actual coordinates the terminal comparison is on (a+2,b+1).
    return (2,0,b,b,0,2,0,a,0)


def direct():
    for m in range(2,34):
        n=3*m
        L=[]
        assert search(circulant(n),3,L)
        assert L[0][2]==formula(n)
        assert L[0][1]<=729
    for i in (39,40,41):
        assert search(hard(1),i) is None
    print("last direct",L,"outside on hard(1)")


def live(n):
    T=circulant(n)
    markers=[]
    for seed in (37,38):
        C,K=transformed(printed_rows(6*n,T),Random(seed))
        signs=[K[10+3*i] for i in range(3)]
        prior=[]
        counts=[]
        for i,q in enumerate(signs):
            L=[]
            W=read(C,q,L)
            m,peak,A=L[0]
            assert m==n and sorted(A)==sorted(formula(n))
            assert peak<=729 and sorted(A[0::4])==[0,0,2]
            if n<=12:
                X=cactus(C,q)
                assert X if i==0 else ((X is False) if n<=9 else (X is None))
                prior.append(None if X is None else bool(X))
            if i:
                assert W is False
                continue
            assert W and not score(C,W)
            V=W|{len(W)+1:0,len(W)+2:0}
            assert [score(force(C,l),V) for l in signs]==[0,1,1]
            if n==12:
                D=Selector(V,force(C,q),seed-37)
                j=2*len(V)
                assert D.variables[j:j+2]==bytes((38-seed,seed-37))
                probe(Field(D.Q),D)
                markers.append(D.variables[j+1])
            counts=[A[0],A[4],A[8]]
        print("signed",n,seed,len(C),signs,peak,counts,prior)
    return markers


if __name__=="__main__":
    direct()
    controls()
    for n in (6,9,12,30,99):
        values=live(n)
        if values:
            out=values
    calls(packet(),out)
