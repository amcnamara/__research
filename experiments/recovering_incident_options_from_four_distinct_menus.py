"""Four-slot equations on cliques of ports linked by external choices."""
from collections import defaultdict
from functools import reduce
from itertools import combinations,groupby,product
from operator import xor
from random import Random

import numpy as np

from choosing_both_marks_after_conditioning_on_a_tight_cut import totals
from cographic_local_normals import perfect_matching
from separating_a_hidden_plane_by_the_rank_between_choice_columns import (
    basis,solver)


def pair_groups(D):
    """All pairs of differences with the same XOR, verified at full width.

    The fixed binary hash is only for sorting into batches. Hash collisions
    may add comparisons. They never identify a dependency.
    """
    rng=Random(31)
    A=[rng.getrandbits(64) for _ in range(max(D,default=0).bit_length())]
    def word(x):
        v=0
        while x:
            v^=A[(x&-x).bit_length()-1]
            x&=x-1
        return v
    H=np.array(list(map(word,D)),dtype=np.uint64)
    bits=max(0,min(9,(len(D)**2//2000000).bit_length()))
    width=1<<bits
    groups=[np.where((H&(width-1))==i)[0] for i in range(width)]
    for k in range(width):
        U,V=[],[]
        for i,B in enumerate(groups):
            j=i^k
            if j<i:
                continue
            if j==i:
                u,v=np.triu_indices(len(B),k=1)
                U.append(B[u])
                V.append(B[v])
            else:
                U.append(np.repeat(B,len(groups[j])))
                V.append(np.tile(groups[j],len(B)))
        X=np.concatenate(U)
        Y=np.concatenate(V)
        L=H[X]^H[Y]
        order=L.argsort()
        same=L[order[1:]]==L[order[:-1]]
        duplicate=order[np.flatnonzero(np.r_[same,False]|np.r_[False,same])]
        for _,items in groupby(duplicate,key=lambda a:int(L[a])):
            pairs=defaultdict(list)
            for a in items:
                i,j=sorted((int(X[a]),int(Y[a])))
                pairs[D[i]^D[j]].append((i,j))
            for hit in pairs.values():
                if len(hit)>=2:
                    yield hit


def squares(M):
    """For each observed incidence intersect possible partner menus."""
    Q=[(i,a,b) for i,T in enumerate(M) for a,b in combinations(T,2)]
    D=[a^b for _,a,b in Q]
    if len(D)!=len(set(D)):
        return
    N={}
    count=0
    for group in pair_groups(D):
        for (i,j),(k,l) in combinations(group,2):
            if i>k:
                i,j,k,l=k,l,i,j
            if j>=k:
                continue
            rows=[Q[x] for x in (i,j,k,l)]
            sites={v for v,a,b in rows}
            if len(sites)!=4:
                continue
            count+=1
            for v,a,b in rows:
                for x in (a,b):
                    N.setdefault((v,x),sites-{v}).intersection_update(sites)
    return N,count


def alignment(M):
    # Incidences are identified by menu index and full public vector.
    M=list(map(set,M))
    if not M or any(len(T)<3 for T in M):
        return None,["short"]
    got=squares(M)
    if not got:
        return None,["repeated differences"]
    N,count=got
    log=[("squares",count,len(N))]
    if any(len(s)!=1 for s in N.values()):
        return None,log+["ambiguous"]
    def require(cond):
        if not cond:
            raise ValueError
    try:
        linked={}
        for (i,a),(j,) in N.items():
            require((i,j) not in linked)
            linked[i,j]=a
        G=[{} for _ in M]
        for (i,j),a in linked.items():
            require((j,i) in linked)
            G[i][j]=a
        # Shift each slot so that the identified edges have equal endpoints.
        shift={}
        colour={}
        B=[]
        for start in range(len(M)):
            if start in shift:
                continue
            block=set()
            shift[start]=0
            colour[start]=0
            todo=[start]
            while todo:
                u=todo.pop()
                block.add(u)
                for v,x in G[u].items():
                    z=x^G[v][u]^shift[u]
                    if v in shift:
                        require(shift[v]==z and colour[v]!=colour[u])
                    else:
                        shift[v]=z
                        colour[v]=1-colour[u]
                        todo.append(v)
            B.append(sorted(block))
        pending=[[(u,x) for u in sites for x in M[u] if (u,x) not in N]
                 for sites in B]
        return (G,shift,colour,B,pending),log
    except ValueError:
        return None,log+["inconsistent"]


def reconstruct(M):
    data,log=alignment(M)
    if data is None:
        return None,log
    G,shift,colour,B,pending=data
    def require(cond):
        if not cond:
            raise ValueError
    try:
        bundles={}
        external={}
        for i,j in combinations(range(len(B)),2):
            groups=defaultdict(list)
            for (u,x),(v,z) in product(pending[i],pending[j]):
                groups[x^z^shift[u]^shift[v]].append((u,x,v,z))
            hits=[(w,L) for w,L in groups.items() if len(L)>=3]
            if not hits:
                continue
            require(len(hits)==1)
            w,L=hits[0]
            for u,x,v,z in L:
                require(u not in external and v not in external)
                external[u]=x
                external[v]=z
                G[u][v]=x
                G[v][u]=z
            bundles[i,j]=w,L
        sites=[]
        for i,A in enumerate(B):
            P=[u for u in A if colour[u]==1]
            C=[u for u in A if colour[u]==0]
            if len(C)>len(P):
                P,C=C,P
            require(len(C)>=3 and len(P)==len(C)+1)
            require(all(v not in external for v in C))
            rest=[(u,x) for u,x in pending[i] if x!=external.get(u)]
            require(len(rest) in (0,2))
            bad=None
            if rest:
                (u,x),(v,z)=rest
                if u not in P:
                    u,x,v,z=v,z,u,x
                require(u in P and v in C and v not in G[u])
                c=x^z^shift[u]^shift[v]
                require(c)
                bad=u,v,c
                G[u][v]=x
                G[v][u]=z
            require(all(set(G[v])<=set(P) for v in C))
            require(all(set(G[u])&set(A)<=set(C) for u in P))
            sites.append((P,C,bad))
        require(all(len(T)==len(L) and set(L.values())==set(T) for L,T in zip(G,M)))
        log.append(("blocks",len(B),sorted(set(map(len,B))),len(bundles),
                    sum(int(z is not None) for p,c,z in sites)))
        return (G,sites,bundles,shift),log
    except ValueError:
        return None,log+["incomplete"]


def incidence(G):
    """Certify the actual incidence image, including all missing mark bits."""
    ids={(u,v):i for i,(u,v) in enumerate((u,v) for u,A in enumerate(G) for v in A if u<v)}
    def unit(u,v):
        return 1<<ids[min(u,v),max(u,v)]
    D=[]
    E=[]
    origin=0
    demand=0
    for u,A in enumerate(G):
        v=min(A)
        origin^=A[v]
        demand^=unit(u,v)
        for w in A:
            if w!=v:
                D.append(A[w]^A[v])
                E.append(unit(u,v)^unit(u,w))
    def at(V,x):
        z=0
        while x:
            z^=V[(x&-x).bit_length()-1]
            x&=x-1
        return z
    coords,rel=solver(D)
    if any(at(E,t) for t in rel):
        return
    K=basis([at(D,t) for t in solver(E)[1]])
    def parity(y):
        x=coords(y^origin)
        return None if x is None else demand^at(E,x)
    return parity,K


def inside(G,out,P,C,bad,use):
    U=[x for x in P if out[x] is None]
    V=C[:]
    ban=None
    if bad:
        u,v,_=bad
        if use:
            U.remove(u)
            V.remove(v)
            out[u],out[v]=G[u][v],G[v][u]
        else:
            ban=(u,v)
    assert len(U)==len(V)
    n=len(U)
    adj=[[] for _ in range(2*n)]
    for i,x in enumerate(U):
        for j,y in enumerate(V,n):
            if y in G[x] and (x,y)!=ban:
                adj[i].append(j)
                adj[j].append(i)
    mate=perfect_matching(adj)
    if mate is None:
        return False
    for i,x in enumerate(U):
        y=V[mate[i]-n]
        out[x],out[y]=G[x][y],G[y][x]
    return True


def choose(M,y,*,limit=2):
    return from_chart(M,y,reconstruct(M),limit=limit)


def from_chart(M,y,result,*,limit=2):
    chart,log=result
    log=log[:]
    if chart is None:
        return "outside",None,log
    G,sites,bundles,shift=chart
    cert=incidence(G)
    if cert is None:
        return "outside",None,log+["dependence"]
    parity,K=cert
    log.append(("marks",len(K)))
    if parity(y) is None:
        return "empty",None,log+["span"]
    if parity(y):
        status="empty" if parity(y).bit_count()>len(M) else "outside"
        return status,None,log+["odd",parity(y).bit_count()]
    # One cancellable artificial unit per old edge, above the original bits.
    width=max(max(T) for T in M).bit_length()
    old=[]
    endpoints={}
    for j,((a,b),(w,L)) in enumerate(bundles.items()):
        tag=1<<(width+j)
        old.append((a,b,w^tag,tag))
        endpoints[tag]=a,b,L
    W,trace=totals(len(sites),old,limit)
    log.append(("tight",trace))
    if W is None:
        return "outside",None,log
    marked=[(i,z[2]) for i,(_,_,z) in enumerate(sites) if z]
    offset=reduce(xor,shift.values(),y)
    find=solver([c for i,c in marked])[0]
    for a,Y in W.items():
        h=find(a^offset)
        if h is None:
            continue
        flags={i for j,(i,c) in enumerate(marked) if (h>>j)&1}
        out=[None]*len(M)
        for tag in {x>>width<<width for x in Y}:
            i,j,L=endpoints[tag]
            bi,bj=sites[i][2],sites[j][2]
            u,x,v,z=next((u,x,v,z) for u,x,v,z in L
                         if (not bi or bi[0]!=u) and (not bj or bj[0]!=v))
            out[u]=x
            out[v]=z
        for i,(A,B,bad) in enumerate(sites):
            if not inside(G,out,A,B,bad,i in flags):
                return "outside",None,log+["local matching"]
        assert all(x in T for x,T in zip(out,M)) and reduce(xor,out,0)==y
        return "verified",out,log
    return "empty",None,log
