"""Solve the remaining choice problem on stars with two occurrences per unit.

Inputs include a supplied projection. No hidden graph, port assignment or
location of the two parity labels is required.
"""
from collections import defaultdict
from functools import reduce
from itertools import combinations,product
from operator import and_,xor

from cographic_local_normals import perfect_matching
from matching_nonrooted_menus_by_their_graphic_differences import realize,solver


def crossing(n,E):
    neighbors=[set() for _ in range(n)]
    for u,v,_,_ in E:
        neighbors[u].add(v)
        neighbors[v].add(u)
    classes=defaultdict(set)
    for i,adj in enumerate(neighbors):
        classes[frozenset(adj)].add(i)
    shores=[U|S for S,U in classes.items() if len(S)==len(U)+1]
    shores.extend({i} for i in range(n))
    return [tuple(j for j,(u,v,_,_) in enumerate(E) if (u in X)!=(v in X))
            for X in shores]


def potential(n,E,deleted):
    adj=[[] for _ in range(n)]
    for j,(u,v,x,y) in enumerate(E):
        if j not in deleted:
            adj[u].append((v,x^y))
            adj[v].append((u,x^y))
    pi={}
    for s in range(n):
        if s in pi:
            continue
        pi[s]=0
        todo=[s]
        while todo:
            u=todo.pop()
            for v,c in adj[u]:
                if v not in pi:
                    pi[v]=pi[u]^c
                    todo.append(v)
                elif pi[v]!=pi[u]^c:
                    return
    return pi


def complete(n,E,dead):
    adj=[[] for _ in range(n)]
    back={}
    for j,(u,v,x,y) in enumerate(E):
        if j not in dead:
            if (u,v) not in back:
                adj[u].append(v)
                adj[v].append(u)
            back[u,v]=x
            back[v,u]=y
    mate=perfect_matching(adj)
    if mate is not None:
        return [back[u,v] for u,v in enumerate(mate)]


def totals(n,E,limit=2):
    """E entries (u,v,x,y) give original options x at u and y at v."""
    cuts=crossing(n,E)
    attempts=0
    for k in range(limit+1):
        for C in combinations(cuts,k):
            attempts+=1
            removed=set().union(*C)
            pi=potential(n,E,removed)
            if pi is None:
                continue
            seen={}
            for fixed in product(*C):
                dead=set().union(*(set(S)-{j} for S,j in zip(C,fixed)))
                if dead.intersection(fixed):
                    continue
                val=reduce(xor,pi.values(),0)
                for j in set(fixed):
                    u,v,x,y=E[j]
                    val^=pi[u]^pi[v]^x^y
                if val in seen:
                    continue
                z=complete(n,E,dead)
                if z is not None:
                    assert reduce(xor,z,0)==val
                    seen[val]=z
            return seen,(attempts,list(map(len,C)),len(seen))
    return None,(attempts,None,None)


def prepare(M,y,p,q,*,limit=2):
    if any(not T for T in M):
        return {},["local"]
    if not p or not q or p==q or any(len(T)<3 for T in M):
        return None,["input"]
    def proj(x):
        return min(x,x^p,x^q,x^p^q)
    D=sorted({proj(x^z) for T in M for x,z in combinations(T,2)})
    if 0 in D:
        return None,["collision"]
    base=list(map(min,M))
    t=proj(reduce(xor,base,y))
    if solver(D)[0](t) is None:
        return {},["span"]
    R=realize(D)
    if R is None:
        return None,["graphic"]
    image,inc=R
    demand=image(t)
    B=defaultdict(list)
    for i,(T,a) in enumerate(zip(M,base)):
        pivot=reduce(and_,(inc[proj(a^x)] for x in T if x!=a))
        if pivot.bit_count()!=1:
            return None,["orientation"]
        demand^=pivot
        for x in T:
            col=pivot^(inc[proj(a^x)] if x!=a else 0)
            if col.bit_count()!=1:
                return None,["star"]
            B[col].append((i,x))
    if any(len(L)!=2 for L in B.values()):
        return None,["incidence"]
    # Odd-demand incidences are split by a vertex with two zero options.
    E=[]
    n=len(M)
    for col,((u,x),(v,z)) in B.items():
        if col&demand:
            demand^=col
            E.extend(((u,n,x,0),(v,n,z,0)))
            n+=1
        else:
            E.append((u,v,x,z))
    if demand:
        return {},["unavailable"]
    out,cost=totals(n,E,limit)
    if out is not None:
        for b,Z in out.items():
            del Z[len(M):]
            assert proj(b)==proj(y)
            assert all(x in T for x,T in zip(Z,M))
    return out,[n,len(E),len(D),cost]


def solve(M,y,p,q,*,limit=2):
    W,log=prepare(M,y,p,q,limit=limit)
    if W is None:
        return "outside",None,log
    if y not in W:
        return "empty",None,log
    return "verified",W[y],log
