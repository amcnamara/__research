"""Test the shift formula, multiplicities, mixed requests and the surviving gap."""
from itertools import product
from random import Random

from reading_overlapping_squares_of_a_ternary_transport import (
    RainbowSource, complete, frames, identify, partitions, read, search)
from finding_a_cover_by_one_ternary_equation_per_square import read as previous
from reading_a_chain_of_unmarked_squares_before_the_three_colours import checked
from closing_two_paths_by_extending_prescribed_colours import read as prescribed
from testing_a_forced_neighbour_before_the_square_choice import extension, grid, evidence
from checking_the_signed_ternary_square_witness import (
    printed_rows, transformed, force, score, Field, Selector, calls, controls, packet, probe)


def strip(m,twist=None):
    n=2*m
    E=[(j,j,1,0) for j in range(n)]
    for j in range(n):
        s=-1 if j==twist else 1
        E.extend([(j,(j+1)%n,s,1),((j+1)%n,j,s,0)])
    return [(3*u+x,3*v+(a*x+b)%3,e) for e,(u,v,a,b) in enumerate(E) for x in range(3)]

def copies(m):
    E=[]
    for j in range(m):
        a=2*j
        E.extend([(a,a,1,1),(a,a,1,2),(a,a+1,1,0),
                  (a+1,a,1,0),(a+1,a+1,1,0),(a+1,(a+3)%(2*m),1,0)])
    return [(3*u+x,3*v+(s*x+b)%3,e) for e,(u,v,s,b) in enumerate(E) for x in range(3)]

def skew(d=4):
    E=[(2*i+j,2*i+k,1,int(not(j or k))) for i in range(d) for j,k in product(range(2),repeat=2)]
    for j in range(0,d,2):
        b=(j-1)%d
        E.extend([(2*j,2*b,1,0),(2*j+1,2*b+1,1,0),(2*b,2*j,1,0),(2*j+3,2*j+1,1,0)])
    return [(3*u+x,3*v+(a*x+b)%3,e) for e,(u,v,a,b) in enumerate(E) for x in range(3)]

def split(d):
    E=[]
    for i in range(d*d):
        a=4*i
        for x in (a,a+2):
            E.extend((x+j,x+k,1,int(not(j or k))) for j in range(2) for k in range(2))
        E.extend([(a,a+2,1,0),(a+2,a,1,0)])
        right=4*(d*(i//d)+(i+1)%d)
        below=4*((i+d)%(d*d))
        E.extend([(a+1,right+1,-1 if i==0 else 1,0),(a+3,below+3,1,0)])
    return [(3*u+x,3*v+(a*x+b)%3,e) for e,(u,v,a,b) in enumerate(E) for x in range(3)]


def arithmetic(m, x):
    # Eliminate the difference variable round the cycle, then count the
    # independent signs by a ternary sum. x is the actual first rung colour.
    r = (2*m+1)//3 - int(m%3==0)
    d = 2 if m%3==0 else 1
    c = 2 if (x+m)%3==0 else -1
    return d*((2**r+c*(-1)**r)//3)


def sizes():
    for m in range(2,51):
        T=strip(m,0)
        total=0
        for x in range(3):
            L=[]
            W=search(T,x,L)
            count=arithmetic(m,x)
            assert bool(W)==bool(count) and L[-1][1]==count
            assert L[0][1]==(3 if m==2 else 2) and sum(L[0][2])==2
            total+=count
        assert total==2**((2*m+1)//3)
    for m in range(3,51):
        L=[]
        assert search(copies(m),None,L)
        assert L[0]==("geometric",1,(2**m,)) and L[-1][1]==3*2**m
    print("last frame count",L)
    for seed in range(120):
        T=skew(6)
        reorder=list(range(36))
        Random(seed).shuffle(reorder)
        L=[]
        assert search([(x,y,reorder[e]) for x,y,e in T],None,L)
        assert L[-1][1]==24
    print("120 shuffled 3-1 controls",L)


def options(C,literal):
    M=RainbowSource(C)
    rare={s.sites[b.bit_length()-1]*(-1 if m&b else 1):i
          for i,(s,(b,m)) in enumerate(zip(M.source.cores,M.local))}
    s,E=identify(M.triples,parallel=True)
    return [int(bool(complete(E,frames(E,t)[1],rare[literal],[]))) for t in partitions(s,E)]


def lifts(W,C,literals,j):
    X=W|{len(W)+1:0, len(W)+2:0}
    assert score(C,W)==0
    assert [score(force(C,k),X) for k in literals]==[int(i!=j) for i in range(3)]
    return X


def ring(m):
    T=strip(m,0)
    for seed in (37,38):
        C,K=transformed(printed_rows(6*m,T),Random(seed))
        literals=[K[3*i+1] for i in range(3)]
        P=[]
        H=[]
        for i,lit in enumerate(literals):
            L=[]
            W=read(C,lit,L)
            assert previous(C,lit) is None
            assert L[0]==("geometric",2,(1,1))
            assert L[-1][1]==arithmetic(m,i)
            if W:
                lifts(W,C,literals,i)
            else:
                assert W is False
            if m==3:
                P.append(options(C,lit))
                assert prescribed(C,lit,backend=checked) is None and extension(C,lit) is None
            H.append(L[-1][1:])
        if m==3:
            assert P[0]==[0,0] and sorted(P[1:])==[[0,1],[1,0]]
        print("ring",seed,len(C),literals,H,P)


def torus(d):
    T=split(d)
    out=[]
    for seed in (37,38):
        C,K=transformed(printed_rows(12*d*d,T),Random(seed))
        literals=[K[3*i+1] for i in range(30,33)]
        for i,lit in enumerate(literals):
            L=[]
            W=read(C,lit,L)
            assert L[0]==("geometric",1,(1,))
            if i!=int(d%3!=0):
                assert W is False and L[-1]==("slope",False)
                continue
            assert W and L[-1][1]==2*d*d
            assert previous(C,lit) is None
            if d==3:
                assert prescribed(C,lit,backend=checked) is None and extension(C,lit) is None
                assert options(C,lit)==[1]
            X=lifts(W,C,literals,i)
            print("unique",seed,len(C),literals,i,L)
            if d==4:
                D=Selector(X,force(C,lit),seed-37)
                j=2*len(X)
                assert D.variables[j:j+2]==bytes((38-seed,seed-37))
                probe(Field(D.Q),D)
                out.append(D.variables[j+1])
    return out


def miss():
    evidence()
    T=grid(4)
    for seed in (37,38):
        C,K=transformed(printed_rows(96,T),Random(seed))
        L=[]
        assert read(C,K[4],L) is None and L[0]==("geometric",1,(1,))
        assert [t[1] for t in L if t[0]=="rank"]==[15,16]
        print("completion gap",seed,len(C),K[4],L)


if __name__=="__main__":
    sizes()
    miss()
    for m in (3,20):
        ring(m)
    controls()
    for d in (3,4,8,16):
        hits=torus(d)
        if hits:
            markers=hits
    calls(packet(),markers)
