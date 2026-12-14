"""A public alternative when all but a few quotient vertices have degree three.

Try a width certificate directly. On failure pair trials may eliminate all
collisions. An unrecognized pair is never discarded.
"""
from functools import reduce
from itertools import combinations
from operator import xor

from acquiring_a_product_tree_from_the_paired_normal_spaces import acquire_tree
from reading_short_rows_on_a_connected_two_mark_graph import (
    basis,bounded,search,solver)


def ternary(M,y):
    """Replace a high-rank menu by monotone transitions with private seams."""
    width=max([y]+[x for T in M for x in T]).bit_length()
    slots=[]
    def slot(i,options):
        origin=min(options)
        slots.append({v^origin:(i,x) for v,x in options.items()})
        return origin
    for i,T in enumerate(M):
        a=min(T)
        if len(basis(x^a for x in T))<=2:
            y^=slot(i,{x:x for x in T})
            continue
        prev=0
        for j,x in enumerate(sorted(T)):
            nxt=1<<width if j+1<len(T) else 0
            width+=1
            L={x^nxt:x}
            if nxt:
                L[0]=None
            if prev:
                L[prev^nxt]=None
            y^=slot(i,L)
            prev=nxt
    def restore(u):
        out=[None]*len(M)
        for T,v in zip(slots,u):
            i,x=T[v]
            if x is not None:
                assert out[i] is None
                out[i]=x
        assert all(x in T for T,x in zip(M,out))
        return out
    return slots,y,restore


def tree(M,y,k):
    if not all(M):
        return "empty",None,["slot"]
    if not M:
        return ("empty",None,[]) if y else ("verified",[],[])
    slots,target,restore=ternary(M,y)
    planes=[(basis(T)+[0,0])[:2] for T in slots]
    n=len(slots)
    shape=acquire_tree(planes,k) if n>1 else 0
    if shape is None:
        return "outside",None,["tree",k]
    peak=rank=0
    total=len(basis(x for T in planes for x in T))
    def visit(node):
        nonlocal peak,rank
        if isinstance(node,int):
            ids=[node]
            pairs=((a,[a]) for a in slots[node])
        else:
            I,L=visit(node[0])
            J,R=visit(node[1])
            ids=I+J
        rest=set(range(n))-set(ids)
        A=basis(x for j in ids for x in planes[j])
        B=basis(x for j in rest for x in planes[j])
        bound=len(A)+len(B)-total
        pivots={}
        for v in B:
            while v.bit_length() in pivots:
                v^=pivots[v.bit_length()]
            pivots[v.bit_length()]=v
        ordered=sorted(pivots.values(),reverse=True)
        def key(v):
            for w in ordered:
                v=min(v,v^w)
            return v
        if isinstance(node,int):
            W={v:P for v,P in pairs if not key(target^v)}
        else:
            buckets={}
            for b,Q in R.items():
                buckets.setdefault(key(b),[]).append((b,Q))
            W={a^b:P+Q for a,P in L.items() for b,Q in buckets.get(key(target^a),())}
        assert len(W)<=1<<bound
        peak=max(len(W),peak)
        rank=max(bound,rank)
        return ids,W
    I,L=visit(shape)
    log=["tree",n,rank,peak]
    if target not in L:
        return "empty",None,log
    out=restore([v for _,v in sorted(zip(I,L[target]))])
    assert reduce(xor,out,0)==y
    return "verified",out,log


def prune(M,y,high=0,backend=bounded):
    """No test uses an edge map, a hidden mark or the equality of projected labels."""
    M=list(map(set,M))
    keep=[set(T) for T in M]
    tried=0
    for i,T in enumerate(M):
        if not keep[i]:
            break
        for a,b in combinations(sorted(T),2):
            if a not in keep[i] and b not in keep[i]:
                continue
            tried+=1
            p=a^b
            def proj(v):
                return min(v,v^p)
            J=[j for j in range(len(M)) if j!=i]
            reps=[{proj(x):x for x in sorted(M[j])} for j in J]
            if not all(reps):
                return "empty",None,["empty"]
            offsets=list(map(min,reps))
            R=[{x^u for x in L} for L,u in zip(reps,offsets)]
            t=reduce(xor,offsets,proj(y^a))
            st,z,_=search(R,t,1,6,high,backend,None)
            if st=="empty":
                keep[i]-={a,b}
            if st=="verified":
                out=[0]*len(M)
                for j,L,v,u in zip(J,reps,z,offsets):
                    out[j]=L[v^u]
                out[i]=reduce(xor,out,y)
                assert out[i] in (a,b)
                return st,out,["forced",tried]
    removed=sum(map(len,M))-sum(map(len,keep))
    if not all(keep):
        return "empty",None,["eliminated",tried,removed]
    status,out,log=tree(keep,y,high+7)
    return status,out,["reduced",tried,removed,log]


def solve(M,y,high=0,backend=bounded):
    first=tree(M,y,high+7)
    return first if first[0]!="outside" else prune(M,y,high,backend)
