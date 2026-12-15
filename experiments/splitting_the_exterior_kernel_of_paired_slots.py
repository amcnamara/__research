"""Recover edge pieces by splitting relations among products of polar forms."""
from itertools import combinations
from random import Random

from closed_public_products_below_the_last_degree import insert,nullspace
from recovering_guarded_hole_menus_after_all_parities import (
    add,apply,basis,bits,indexbits,polar,solver,thin,units)


def substitution(n,lift):
    """Image of a quadratic under an affine map from the n-bit cube."""
    c=lift(0)
    cols=[lift(x)^c for x in units(n)]
    memo={0:{0}}
    def term(z):
        if z in memo:
            return memo[z]
        a=z&-z
        if z==a:
            h={1<<j for j,v in enumerate(cols) if v&z}
            if c&z:
                h.add(0)
        else:
            h=set()
            for x in term(a):
                for y in term(z^a):
                    h^={x|y}
        memo[z]=h
        return h
    def read(f):
        g=set()
        for t in f:
            g^=term(t)
        return g
    return read


def reduced(rows,n):
    """Small packed row blocks. Eliminate each pivot range before continuing."""
    echelon={}
    rest=list(rows)
    for end in range(n,0,-7):
        if not rest:
            break
        start=max(0,end-7)
        basis={}
        new=[]
        keep=[]
        size=1<<(end-start)
        for r in rest:
            q=r>>start
            while q:
                i=q.bit_length()-1
                if i not in basis:
                    basis[i]=r
                    echelon[start+i]=r
                    if len(basis)==end-start:
                        break
                    r=0
                    break
                r^=basis[i]
                q=r>>start
            if len(basis)==end-start:
                keep=rest[len(new):]
                break
            new.append(r)
        if keep:
            table=[0]*size
            for a in range(1,size):
                v=basis[a.bit_length()-1]
                table[a]=v^table[a^(v>>start)]
            new.extend(r^table[r>>start] for r in keep)
        rest=[r for r in new if r]
    return nullspace(echelon,n)[1]


def projected(n,P,X):
    """Kernel on the test directions X. A superset if the directions miss rows."""
    m=len(P)
    adj={}
    for j,p in enumerate(P):
        for t in p:
            i,k=indexbits(t)
            adj[i,k]=adj.get((i,k),0)^(1<<j)
    C={}
    for a,b in combinations(range(len(X)),2):
        x,y=X[a],X[b]
        z=0
        for (i,k),v in adj.items():
            if ((x>>i&y>>k)^(y>>i&x>>k))&1:
                z^=v
        C[a,b]=z
    shifts=[j*(j-1)//2 for j in range(m)]
    lows=[(1<<j)-1 for j in range(m)]
    def outer(x,y):
        z=0
        for j in indexbits(x):
            z^=(y&lows[j])<<shifts[j]
        for j in indexbits(y):
            z^=(x&lows[j])<<shifts[j]
        return z
    def tests():
        for i,j,k,l in combinations(range(len(X)),4):
            yield (outer(C[i,j],C[k,l])^outer(C[i,k],C[j,l])^outer(C[i,l],C[j,k]))
    r=m*(m-1)//2
    if len(X)==n:
        rows={}
        for a in tests():
            insert(rows,a)
        kernel=nullspace(rows,r)[1]
    else:
        kernel=reduced(tests(),r)
    ij=[(i,j) for j in range(m) for i in range(j)]
    A=[]
    for z in kernel:
        T=[0]*m
        for t in indexbits(z):
            i,j=ij[t]
            T[i]^=1<<j
            T[j]^=1<<i
        A.append(T)
    return A


def centre(m,A,X):
    """Require TB alternating for every B. First solve on a set of probes."""
    span={}
    probes=[]
    for x in X:
        cols=[apply(B,x) for B in A]
        probes.append(cols)
        for v in cols:
            insert(span,v)
        if len(span)==m:
            break
    if len(span)<m:
        return
    def rows():
        for i,V in enumerate(probes):
            for a in V:
                yield a<<(m*i)
            for j in range(i):
                for a,b in zip(probes[j],V):
                    yield (a<<(m*i))|(b<<(m*j))
    k=len(probes)
    R={}
    for x in rows():
        insert(R,x)
    Y=nullspace(R,k*m)[1]
    cols=sum(probes,[])
    pre,rels=solver(cols)
    lift=[pre(u) for u in units(m)]
    mask=(1<<m)-1
    images=[[apply(B,(z>>(i*m))&mask) for i in range(k) for B in A] for z in Y]
    errors=[]
    for Q in images:
        e=sum(apply(Q,v)<<(m*i) for i,v in enumerate(rels))
        errors.append(e)
    Ys=solver(errors)[1]
    candidates=[[apply([apply(Q,t) for Q in images],z) for t in lift] for z in Ys]
    # Extra solutions on probes can only enlarge the candidate space.
    # Impose the full equations by another linear system on that space.
    tests={}
    for B in A:
        L=[[apply(T,b) for b in B] for T in candidates]
        for j in range(m):
            insert(tests,sum(((D[j]>>j)&1)<<t for t,D in enumerate(L)))
            for i in range(j):
                insert(tests,sum((((D[j]>>i)^(D[i]>>j))&1)<<t for t,D in enumerate(L)))
    return [[apply([T[j] for T in candidates],z) for j in range(m)]
            for z in nullspace(tests,len(candidates))[1]]


def split(m,actions):
    live=[units(m)]
    for T in actions:
        out=[]
        for group in live:
            H=[apply(T,v) for v in group]
            parts=[]
            for cols in (H,[a^b for a,b in zip(group,H)]):
                L=[apply(group,t) for t in solver(cols)[1]]
                if L:
                    parts.append(L)
            if sum(map(len,parts))!=len(group):
                return []
            out.extend(parts)
        live=out
    return live


def grouping(n,F,log,full=False):
    P=list(map(polar,F))
    m=len(F)
    if m<2 or len(thin(n,P))!=m:
        return
    rnd=Random(239)
    t=4
    while t*(t-1)*(t-2)*(t-3)<12*m*(m+1):
        t+=1
    t+=3
    X=units(n) if full or t>=n else [rnd.getrandbits(n) for _ in range(t)]
    A=projected(n,P,X)
    log.append(("kernel",n,m,len(X),len(A)))
    T=centre(m,A,[rnd.getrandbits(m) for _ in range(12)]+units(m))
    if not T:
        return
    C=split(m,T)
    log.append(("pieces",len(T),sorted(map(len,C))))
    result=[]
    for B in C:
        A=[]
        for z in B:
            H=[0]*n
            for term in add(P,z):
                a,b=indexbits(term)
                H[a]^=1<<b
                H[b]^=1<<a
            A.extend(H)
        result.append((basis(A),B))
    return result
