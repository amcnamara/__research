"""Independent direct port enumeration, and local line words of the K4."""
from collections import Counter
from itertools import product
from random import Random

from forcing_both_lines_and_branching_on_one_ternary_arc import SOURCE
from looking_for_a_visible_kernel_in_one_ternary_basis import search, frames
from separating_two_arcs_by_a_centred_ternary_change import neg


def local():
    B=[SOURCE.index(i) for i in range(10)]
    X={}
    for V in product(range(3),repeat=8):
        x,a,b,y,c,d,e,f=V
        W=V+((x+y)%3,0)
        Z=[(W[2*j],W[2*j+1],W[B[2*j]],W[B[2*j+1]]) for j in range(4)]
        if any((r+s-t-u)%3 for r,s,t,u in Z):
            continue
        for Q in product(*[[i for i in (0,1) if z[2*i]==z[2*i+1]] for z in Z]):
            X.setdefault(Q,[]).append((x,y))
    rows=Counter(tuple(sorted(Y)) for Y in X.values())
    assert len(X)==16 and sorted(rows.values())==[1,1,3,3,8]
    print("K4 line words",rows)


def trial(T):
    n=len(T)//18
    groups=[(2*j,2*j+1,2*n+2*j,2*n+2*j+1) for j in range(n)]
    E=[]
    for i in range(0,len(T),3):
        G=T[i:i+3]
        E.append((G[0][0]//3,2*n+G[0][1]//3,
                  {(x%3,y%3):i+j for j,(x,y,_) in enumerate(G)}))
    _,D=frames(E,groups)
    ps=[dict(e[2].keys()) for e in E[:2*n]]
    inp=[next(j for j,(_,v,_) in enumerate(E[:2*n]) if v==2*n+i) for i in range(2*n)]
    hit=set()
    for W in product(range(3),repeat=2*n):
        for j in range(n):
            i=2*j
            h,k=inp[i:i+2]
            x,y,z,t=ps[h][W[h]],ps[k][W[k]],W[i],W[i+1]
            if (z+t-x-y-1)%3 or ((y-x-1)%3 and (z-t-1)%3):
                break
        else:
            hit.update(3*j+w for j,w in enumerate(W))
    for pin in range(6*n):
        log=[]
        J=search(E,D,pin,log,n//2)
        assert J is not None and bool(J)==(pin in hit)
        if J:
            assert pin in J and len(J)==6*n
            for i in range(3):
                assert {T[u][i] for u in J}==set(range(6*n))
    return len(hit)


def random_shifts():
    rand=Random(53)
    yes=0
    for j in range(32):
        n=5
        A=[2*((u-h-1)%n)+h for u,h in product(range(n),range(2))]
        T=neg(A)
        for i in range(2*n):
            s=rand.randrange(3)
            for k in range(3*i,3*i+3):
                a,b,e=T[k]
                T[k]=a,b//3*3+(b+s)%3,e
        yes+=trial(T)
    print("shifted choices",yes,32*6*n-yes)


if __name__=="__main__":
    local()
    random_shifts()
