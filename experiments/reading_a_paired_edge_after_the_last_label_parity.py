"""The receiver is given only the compressed signed system."""
from collections import Counter
from functools import reduce
from itertools import combinations
from operator import xor

from acquiring_a_partial_multiplication_space_from_signed_triples import acquire
from closed_public_products_below_the_last_degree import search
from recovering_a_prescribed_red_matching_from_two_idle_pools import extremes
from recovering_guarded_hole_menus_after_all_parities import transpose,values
from splitting_the_exterior_kernel_of_paired_slots import (
    add,apply,grouping,solver,substitution,thin,units)


def menus(n,F,blocks,log):
    """Restore all local points with all affine relations among the local coordinates."""
    out=[]
    U=[]
    count=[]
    for B,G in blocks:
        cols=transpose(n,B)
        pre=solver(cols)[0]
        if not B or len(B)<3 or any(pre(e) is None for e in units(len(B))):
            return
        H=[]
        view=substitution(len(B),pre)
        original=substitution(n,lambda x:apply(cols,x))
        for z in G:
            f=add(F,z)
            g=view(f)
            if original(g)!=f:
                return
            H.append(g)
        pts,rep=search(len(B),3,H)
        if rep["basis"]!=rep["prior"]:
            return
        count.append(len(pts))
        out.append([x<<len(U) for x in pts])
        U.extend(B)
    back=solver(transpose(n,U))[0]
    S=solver(U)[1]
    R=[{sum(((a&v).bit_count()&1)<<j for j,a in enumerate(S)):v
        for v in words} for words in out]
    log.append(("menus",sorted(count),sorted(map(len,R)),len(S)))
    return R,back


def options(X):
    """The real square and the spare pair labels meet at one point."""
    d=Counter(a^b for a,b in combinations(X,2))
    D={v for v in d if d[v]==2}
    if len(D)!=3:
        return
    Q={a for a in X if any(a^v in X for v in D)}
    if len(Q)!=4:
        return
    center=[a for a in Q if any(d[a^b]>=4 for b in X-Q)]
    if len(center)!=1:
        return
    z=center[0]
    if {v^z for v in Q}!={0}|D:
        return
    return z,D,frozenset(a^z for a in X-Q)


def star(S,a,b):
    """Two incident edges and an independent third name their common center."""
    c=next((x for x in sorted(S) if x!=a^b and x^a in S and x^b in S),None)
    if c is None:
        return
    T={a,b,c}
    B=T|{x for x in S if all(x^y in S for y in T)}
    if len(B)<4 or S!=B|{x^y for x,y in combinations(B,2)}:
        return
    return B


def matching(R,log):
    q=[options(set(X)) for X in R]
    if not q or not all(q):
        return
    origins,real,spares=zip(*q)
    need=reduce(xor,origins,0)
    freq=Counter(x for D in real for x in D)
    V=sorted(v for v in freq if freq[v]>1)
    if not V or len(V)%2 or len(set(spares))!=2:
        return
    red=spares[0]
    blue=next(U for U in spares if U!=red)
    E=[]
    for D,U in zip(real,spares):
        J=sorted(D.intersection(V))
        if len(J)!=2:
            return
        a,b=J
        if D!={a,b,a^b}:
            return
        E.append((a,b,int(U==red)))
    if len({(a,b) for a,b,c in E})!=len(E):
        return
    common=red&blue
    for x,y in combinations(sorted(common),2):
        if x^y not in common:
            continue
        A,B=star(red,x,y),star(blue,x,y)
        if not A or not B:
            continue
        P=sorted(A|B)
        pre,rel=solver(V+P)
        if rel:
            continue
        w=pre(need)
        if w is None:
            return False
        if (w&((1<<len(V))-1))!=(1<<len(V))-1:
            continue
        paid={v for j,v in enumerate(P,len(V)) if w>>j&1}
        if len(paid)+len(V)!=2*len(E):
            continue
        m=sum(c for a,b,c in E)
        lo=(2*m-len(paid&A)+1)//2
        hi=(2*m-len(paid&(A-B)))//2
        log.append(("graph",len(V),len(E),len(A),len(B),lo,hi))

        def lift(J):
            Y=[None]*len(E)
            for j in J:
                a,b,_=E[j]
                Y[j]=a^b
            targets=[sorted(paid&(B-A)),sorted(paid&(A-B))]
            both=sorted(paid&A&B)
            for c in (0,1):
                slots=[j for j,(_,_,r) in enumerate(E) if c==r and Y[j] is None]
                p=targets[c]
                p.extend(both.pop() for _ in range(2*len(slots)-len(p)))
                for j in slots:
                    Y[j]=p.pop()^p.pop()
                assert not p
            assert not both
            return sum(U[z^a] for U,z,a in zip(R,origins,Y))

        return E,lo,hi,lift


def solve(n,H,engine=extremes,*,fallback=True,partition=grouping):
    log=[]
    F=thin(n,H)
    # A compressed test is tried first. A complete projection is polynomial.
    for full in ([False,True] if fallback else [False]):
        B=partition(n,F,log,full=full)
        if not B or len(B)<2:
            continue
        indices=[z for _,G in B for z in G]
        if (len(indices)!=len(F) or any(z>>len(F) for z in indices)
                or solver(indices)[1]):
            continue
        data=menus(n,F,B,log)
        if data is None:
            continue
        R,back=data
        if any(not X for X in R):
            return "empty",None,log
        result=matching(R,log)
        if result is False:
            return "empty",None,log
        if result is None:
            continue
        E,lo,hi,lift=result
        st,J=engine(E,lo,hi,log)
        if st!="verified":
            return st,None,log
        x=back(lift(J))
        assert x is not None and not values(H,x)
        return st,x,log
    return "outside",None,log


def read(C,**kwargs):
    if any(len(c)!=3 or 0 in c or len(set(map(abs,c)))!=3 for c in C):
        return "outside",None,[]
    P=acquire(C)
    if not P:
        return "outside",None,[]
    n,H,expand,_,_=P
    st,x,log=solve(n,H,**kwargs)
    if x is None:
        return st,None,log
    W=expand(x)
    assert set(W)=={abs(l) for c in C for l in c}
    assert all(any(W[abs(a)]==int(a>0) for a in c) for c in C)
    return st,W,log
