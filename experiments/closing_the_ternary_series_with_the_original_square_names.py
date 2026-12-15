"""Projected versus native costs on a series of transported squares.

Only the fixture and lower-bound substitutions use the generator order.
The public comparison starts over from signed clauses and one literal.
"""
from itertools import product

import numpy as np

from ternary_cubic_closure_after_the_signed_choice_totals import (
    Closure, reduce_affine, both, buckets,
)
from choosing_a_square_line_by_successive_ternary_probes import (
    Trial, close, dimensions, Paths,
)
from separating_two_arcs_by_a_centred_ternary_change import neg,MISS,HIT,Random,printed_rows,transformed
from checking_the_signed_ternary_square_witness import C,I as IDENTITY


def series(A,k):
    """Keep the first bundle in its old order so the signed key still applies."""
    assert k>=1
    m=len(A)
    T=[]
    def emit(u,v,p):
        e=len(T)//3
        T.extend((3*u+i,3*v+p[i],e) for i in range(3))
    for u in range(m):
        j=A.index(u)
        emit((k-1)*m+u,j,[(j%2 + (1-2*int(j==0))*(x-2*(u%2)))%3 for x in range(3)])
    for j in range((k-1)*m):
        emit(j,j+m,C)
    for r in range(k*m//2):
        for i,j in product(range(2),repeat=2):
            emit(2*r+i,2*r+j,C if i==j==0 else IDENTITY)
    if k==1:
        assert T==neg(A)
    return T

def read(C, key):
    """Return the two proof costs and a rejection or a checked word.

    One failed *split* means both alternatives have failed at one cell.
    Failure of greedy search on its own has no negative interpretation.
    """
    T=Trial(C,key)
    P=Paths(T.H,T.unfixed)
    H=P.H
    root=close(H,[],3)
    if root is None:
        return P,None,None,False
    dead=[i for i in range(len(H)) if close(H,[i],3) is None]
    sizes=dimensions(root,H.shape[1]-1,3)
    if any(i^1 in dead for i in dead):
        return P,sizes,dead,False
    return P,sizes,dead,T.search(3,[],True)


def signs():
    for A,r in ((MISS,100),(HIT,22)):
        for k in (1,2,3,8):
            for seed in (37,38):
                t=series(A,k)
                W,K=transformed(printed_rows(len(t)//3,t),Random(seed))
                P,sizes,dead,w=read(W,K[r])
                assert len(P.length)==len(A)//2 and set(P.length)=={k}
                if A==MISS:
                    assert sizes==(37,26) and dead==list(range(16)) and w is False
                    assert close(P.H,[],4) is None
                    assert sum(single(P.H,i) for i in range(8))==2
                else:
                    assert sizes==(95,43) and not dead and w
                print(len(W),K[r],sizes,len(dead),bool(w),flush=True)


def cell():
    """Core equations in centred coordinates, sender index 11 carries 1."""
    A=MISS
    J=np.eye(17,dtype=int)
    rows=[]
    lines=[]
    for i in range(8):
        x,y=J[A[2*i]],J[A[2*i+1]]
        if not i:
            x=-x
        z,t=J[2*i],J[2*i+1]
        lines.extend([x-y,z-t])
        rows.append(x+y-z-t)
    rows.append(J[11]-J[-1])
    F=reduce_affine(np.array(rows))
    return np.array(lines)@F%3


def single(H,i,selectors=False):
    """One extra product D=(q-p)(q+p), with its cubic consequences.

    The four squares and the defining equation are interderivable at
    cap three in the presence of pq=0 and the field equations.
    """
    n=H.shape[1]-1
    r=n+1+(len(H)//2 if selectors else 0)
    J=np.eye(r+1,dtype=int)
    X=H@J[list(range(n))+[-1]]
    R=[(a,b,0) for a,b in zip(X[::2],X[1::2])]
    D=J[n]
    p,q=X[2*i:2*i+2]
    R.extend((a,a,1) for a in (
        D+J[-1]-p,D+J[-1]+p,D-J[-1]-q,D-J[-1]+q))
    if selectors:
        for j,(a,b) in enumerate(zip(X[::2],X[1::2])):
            w=J[n+1+j]
            R.extend([(w,w-J[-1],0),(a,w,0),(b,w-J[-1],0)])
    return 1 in Closure(r,3,R,True).tab


def lift(ids,d):
    """All seam differences within each path use its Boolean gate."""
    H=cell()
    n=H.shape[1]-1
    r=n+len(ids)
    J=np.eye(r+1,dtype=int)
    X=H@J[list(range(n))+[-1]]
    R=list(zip(X[::2],X[1::2],[0]*8))
    for j,i in enumerate(ids):
        w=J[n+j]
        R += [(w,w-J[-1],0),(X[2*i],w,0),(X[2*i+1],w-J[-1],0)]
    P=Closure(r,d,R,True)
    return P.summary(),dimensions(P,r,d)


def native(k):
    """Small restrictions suffice to audit the growing degree lower bound."""
    T=series(MISS,k)
    I=np.eye(len(T)+1,dtype=int)
    rows=[sum(I[i] for i in R)-I[-1] for j in range(3)
          for R in buckets(T,range(len(T)),j).values()]
    rows.append(I[33]-I[-1])
    if k==3:
        # Identify the two bundles of bridge options, before closure.
        rows.extend(I[48+j]-I[96+j] for j in range(48))
    N=reduce_affine(np.array(rows))
    P=Closure(N.shape[1]-1,2,both(T,N))
    assert 1 not in P.tab
    assert (P.n,len(P.tab))==[(528,287),(2080,623),(2628,1634)][k-1]
    print("native",k,N.shape,P.summary(),flush=True)


def square():
    from finding_a_cover_by_one_ternary_equation_per_square import STATES
    assert len(STATES)==15
    for (x,y,z,t),local in STATES.items():
        h=(-x-y+1)%3
        p=x-y+1
        q=z-t+2
        w=local[0]
        D=w-h-1+p+q
        assert (D-q*q+p*p)%3==0
        assert (w*w-(h*h+q*q+1-h+h*p+h*q-h*D-q))%3==0


if __name__=="__main__":
    assert __debug__
    square()
    a,b=lift(range(8),3)
    assert a==(816,[47,487,593,625],False) and b==(191,90)
    print("selectors",a,b)
    for flag in (False,True):
        good=[i for i in range(8) if single(cell(),i,flag)]
        assert good==[2,3]
        print("one product",flag,good)
    for k in (1,2,3):
        native(k)
    signs()
