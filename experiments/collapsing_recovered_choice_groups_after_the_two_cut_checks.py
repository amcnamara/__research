"""A reduction after the labelled incidence has been recovered.

Return actual choices without any bundle, old labels or origin data. The
last bounded backend is for tests on a small recovered matching graph.
"""
from collections import defaultdict
from functools import reduce
from itertools import combinations
from operator import and_,xor

from choosing_both_marks_after_conditioning_on_a_tight_cut import (
    complete,crossing,potential,totals)
from listing_dense_vertex_rows_by_packing_public_columns import (
    basis,detect,differences,solver,sum_at)
from retaining_both_marks_on_projected_choice_menus import bounded


def paired_graph(M,y,log):
    D=differences(M)
    done=[]
    out=detect(D,log=done)
    if out is None:
        return
    K,A,nodes=out
    log.append(("columns",len(D),done[-1],nodes))
    image=dict(zip(D,A))
    anchor=reduce(xor,map(min,M),y)
    w=solver(D)[0](anchor)
    if w is None:
        return False
    demand=sum_at(A,w)
    B=defaultdict(list)
    for i,T in enumerate(M):
        o=min(T)
        if len(T)<5:
            return
        edge=reduce(and_,(image[o^x] for x in T if x!=o))
        if edge.bit_count()!=1:
            return
        demand^=edge
        for x in sorted(T):
            q=edge if x==o else edge^image[o^x]
            if q.bit_count()!=1:
                return
            B[q].append((i,x))
    if demand or any(len(L)!=2 for L in B.values()):
        return
    E=[]
    for (u,x),(v,z) in B.values():
        if u==v:
            return
        E.append((u,v,x,z))
    return K,E


def groups(n,E):
    N=[set() for _ in range(n)]
    for a,b,x,y in E:
        if a==b or b in N[a]:
            return
        N[a].add(b)
        N[b].add(a)
    s=len(N[0])
    if s<6 or any(len(Z)!=s for Z in N):
        return
    sides=[]
    for a in range(n):
        U=frozenset(b for b in range(n) if len(N[a]&N[b])>=3)
        if len(U) not in (s+1,s+2):
            return
        sides.append(U)
    block={}
    right=set()
    k=0
    for a,U in enumerate(sides):
        if a in block or len(U)!=s+1:
            continue
        L=set.union(*(N[b] for b in U))
        if len(L)!=s+2 or L&U or any(b in block for b in U|L):
            return
        if any(len(N[b]&U)<s-1 for b in L):
            return
        right.update(U)
        for b in U|L:
            block[b]=k
        k+=1
    if len(block)!=n:
        return
    links=set()
    for j,(a,b,_,_) in enumerate(E):
        if block[a]!=block[b]:
            if a in right or b in right:
                return
            links.add(j)
        elif (a in right)==(b in right):
            return
    return k,block,links


def reduce_graph(n,E,K,y,log,backend=bounded):
    part=groups(n,E)
    if part is None:
        return
    k,block,links=part
    pi=potential(n,E,links)
    if pi is None:
        return
    q,p=sorted(basis(K))
    q=min(q,q^p)
    assert p.bit_length()>q.bit_length() and q
    def tag(x):
        return (x>>(p.bit_length()-1)&1)*2+(x>>(q.bit_length()-1)&1)
    old=[]
    lift=[]
    for j in sorted(links):
        u,v,x,z=E[j]
        a,b=sorted((block[u],block[v]))
        old.append((a,b,tag(x^z^pi[u]^pi[v])))
        lift.append(j)
    need=tag(reduce(xor,pi.values(),y))
    answer=backend(k,old)
    if answer is None:
        return
    log.append(("contract",k,len(old),len(set(old)),len(answer),need in answer))
    if need not in answer:
        if getattr(answer,"complete",True):
            return False
        return
    keep={lift[j] for j in answer[need]}
    word=complete(n,E,links-keep)
    if word is None or reduce(xor,word,0)!=y:
        return
    return word


def solve(M,y,backend=bounded,check_cuts=True):
    log=[]
    Z=paired_graph(M,y,log)
    if Z is None:
        return "outside",None,log
    if Z is False:
        return "empty",None,log
    K,E=Z
    n=len(M)
    if check_cuts:
        done,t=totals(n,E)
        log.append(("cuts",len(crossing(n,E)),t))
        if done is not None:
            return ("verified",done[y],log) if y in done else ("empty",None,log)
    word=reduce_graph(n,E,K,y,log,backend)
    if word is None:
        return "outside",None,log
    if word is False:
        return "empty",None,log
    assert all(x in T for x,T in zip(word,M))
    return "verified",word,log
