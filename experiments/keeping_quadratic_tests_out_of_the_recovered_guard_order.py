"""Mixed affine tests, additional arbitrary quadratic rows and an unknown order.

All rows must vanish. Input polynomials are sets of squarefree monomial masks.
The two fixed parameters are the base excess and the number of arbitrary rows.
"""
from itertools import combinations
from secrets import randbits

from acquiring_an_order_before_mixed_affine_readouts import (
    acquire,add,apply,basis,bits,differ,families,fill,insert,kernel,
    next_row,plane,polar,simple,solver,thin,units,values)
from certifying_the_original_guard_order_before_witness_search import data
from keeping_an_extra_test_live_on_mixed_quadratic_rows import divide,ideal
from separating_a_public_filter_by_cubic_pfaffian_consequences import (
    equations,pfaffian)
from filtering_a_hidden_binary_system_by_one_more_quadratic import pullback
from ordered_quadratic_tests_by_translation import find


def selector_basis(n,S,h):
    """Rank-two polar span using degree h+2 in coefficient variables."""
    m=len(S)
    pf=list(equations(n,S))
    def possible(section):
        return not ideal(m,pf+section,h+2)({0})
    chosen=[]
    for _ in S:
        for a in kernel(m,chosen):
            section=[{0,*bits(a)}]
            if not possible(section):
                continue
            z=0
            for b in units(m):
                if possible(section+[{b}]):
                    section.append({b})
                else:
                    section.append({0,b})
                    z|=b
            if (a&z).bit_count()%2 and plane(add(S,z)):
                chosen.append(z)
                break
        else:
            break
    return [add(S,z) for z in chosen]


def simple_span(n,S,h,trace):
    """Shortcuts for a supplied simple basis and for exposed hyperplanes."""
    if all(plane(p) for p in S):
        return S
    H=pfaffian(n,S)
    if len(H)>h:
        return
    C=[add(S,u) for u in kernel(len(S),H)] if H else S
    if H:
        trace.append(("linear",len(H)))
    out=simple(n,C)
    if out is None and h>len(H):
        trace.append(("higher",h-len(H)+2))
        out=selector_basis(n,C,h-len(H))
    return out


def spaces(n,S,r):
    """Candidate r-spaces of contraction labels and their compatible directions."""
    normals=[plane(f) for f in S]
    labels=[(a,b,a^b) for a,b in normals]
    names=sorted({a for group in labels for a in group})
    seen=set()
    for sub in combinations(names,r):
        if len(basis(sub))!=r:
            continue
        codes={apply(sub,u):u for u in range(1,1<<r)}
        key=tuple(sorted(codes))
        if key in seen:
            continue
        seen.add(key)
        kill=list(sub)
        for row in labels:
            if not any(x in codes for x in row):
                kill.extend(row[:2])
        V=kernel(n,kill)
        if V:
            yield labels,codes,V


def column(S,v):
    # The constant part of a Boolean difference contributes zero here.
    return [sum(differ(f,v)) for f in S]


def peel(n,S):
    for _,_,V in spaces(n,S,1):
        for v in V:
            C=column(S,v)
            if any(C):
                j=next(i for i,e in enumerate(C) if e)
                R=[p^S[j] if C[i] else p for i,p in enumerate(S) if i!=j]
                return R,v


def projected(n,S,h):
    """Hyperplanes of the pure polar space. No choice of tails is made here."""
    seen=set()
    for r in range(2,h+2):
        for labels,codes,V in spaces(n,S,r):
            C=[[codes.get(a,0) for a in column(S,v)] for v in V]
            def project(row,j):
                return sum(((a&j).bit_count()%2)<<i for i,a in enumerate(row))
            for j in range(1,1<<r):
                X=basis(project(c,j) for c in C)
                if len(X)>h*(1<<(r-1))+h+1:
                    continue
                for t in range(1,1<<len(X)):
                    mask=apply(X,t)
                    if mask not in seen:
                        seen.add(mask)
                        yield mask
                    images=[]
                    for i,row in enumerate(labels):
                        if not mask>>i&1:
                            images.append(0)
                            continue
                        possible=[codes[a] for a in row if a in codes]
                        if len(possible)!=1:
                            break
                        images.append(possible[0])
                    else:
                        for b in units(r):
                            u=project(images,b)
                            if u and u not in seen:
                                seen.add(u)
                                yield u


def directions(n,S,h,trace):
    """Return contractions reducing a triangular subspace one rank at a time."""
    if h<0:
        return
    out=[]
    while len(S)>h:
        reduced=peel(n,S)
        if reduced is None:
            if not h:
                return
            for mask in projected(n,S,h):
                C,_=divide(S,mask)
                B=simple_span(n,C,h-1,trace)
                if B is None:
                    continue
                tail=directions(n,B,h-1+len(B)-len(C),trace)
                if tail is not None:
                    trace.append(("projection",len(S),mask))
                    return out+tail
            return
        S,v=reduced
        out.append(v)
    return out


def cover(n,S,h,trace):
    """Consume the contractions on all of S, retaining every nonzero label."""
    moves=directions(n,S,h,trace)
    if moves is None:
        return
    labels=set()
    widths=[]
    for v in moves+units(n):
        C=column(S,v)
        B=basis(C)
        if not B:
            continue
        if len(B)>h+1:
            return
        widths.append(len(B))
        labels.update(apply(B,z) for z in range(1,1<<len(B)))
        S=[add(S,m) for m in solver(C)[1]]
        if not S:
            break
    trace.append(("cover",len(labels),tuple(widths)))
    return sorted(labels)

def order(n,F,labels,target,bound):
    pool=list(families(n,F,labels))
    def visit(C,path,left):
        while len(path)<target and (p:=next_row(C,pool)) is not None:
            path.append(p)
            for a in plane(p):
                insert(C,a)
        if len(path)>=target:
            return path
        if not left:
            return
        for group in pool:
            p=next_row(C,[group],True)
            if p is None:
                continue
            R=C.copy()
            for a in plane(p):
                insert(R,a)
            answer=visit(R,path+[p],left-1)
            if answer is not None:
                return answer
    return visit({},[],bound)


def recover(n,rows,*,extras=1,max_jumps=1,log=None):
    """Output equations to keep, an ordered Lift and original-coordinate tests."""
    if min(extras,max_jumps)<0:
        raise ValueError("negative structural bound")
    if log is None:
        log=[]
    F,word,_=data(n,rows)
    S=thin(n,[polar(f) for f in F])
    target=max(0,len(S)-extras)
    P=simple_span(n,S,extras,log)
    if P is None or len(P)<target:
        return
    labels=cover(n,P,len(P)-target,log)
    if labels is None:
        return
    chosen=order(n,F,labels,target,max_jumps)
    if chosen is None:
        return
    C=[word(polar(f)) for f in F]
    lift,rels=solver(C)
    keep=[add(F,z) for z in rels]
    keep.extend(add(F,lift(word(p))) for p in chosen)
    W=fill(n,keep,chosen)
    if W is None:
        return
    piv={}
    for p in chosen:
        insert(piv,word(p))
    Q=[f for f,m in zip(F,C) if insert(piv,m) is not None]
    if len(Q)>extras:
        return
    log.append(("chart",len(chosen),len(W.tests),len(Q)))
    return keep,W,Q


def ordered(n,W,Q,draw):
    """Pull all remaining tests to flag coordinates and invert the final word."""
    G=W.chart.flags
    offset=sum((v&1)<<i for i,v in enumerate(G))
    C=[sum(((v>>1)&x!=0)<<i for i,v in enumerate(G)) for x in units(n)]
    inverse=solver(C)[0]
    def back(y):
        return inverse(y^offset)
    tests=[(b,m,[]) for m,b in W.tests]
    for f in Q:
        p=pullback(n,f,back)
        edges=[tuple(t.bit_length()-1 for t in bits(u)) for u in sorted(p)
               if u.bit_count()==2]
        tests.append((int(0 not in p),sum(t for t in p if t.bit_count()==1),edges))
    y=find(W.flags,tests,draw)
    return None if y is None else back(y)


def solve(n,F,*,extras=1,max_jumps=1,scale=1,draw=randbits):
    if scale<0:
        raise ValueError("negative affine budget")
    log=[]
    F=tuple(map(frozenset,F))
    recovered=recover(n,F,extras=extras,max_jumps=max_jumps,log=log)
    if recovered is None:
        return "outside",None,log
    _,W,Q=recovered
    if len(W.tests)>max_jumps+3*extras+scale*n.bit_length():
        return "outside",None,log
    x=ordered(n,W,Q,draw)
    if x is None:
        return "miss",None,log
    assert not values(F,x)
    return "verified",x,log


def read(rows,**options):
    rows=tuple(map(tuple,rows))
    if any(len(c)!=3 or 0 in c or len(set(map(abs,c)))!=3 for c in rows):
        return "outside",None,[]
    parsed=acquire(rows)
    if parsed is None:
        return "outside",None,[]
    n,F,expand,_,_=parsed
    status,x,log=solve(n,F,**options)
    if x is None:
        return status,None,log
    word=expand(x)
    assert set(word)=={abs(l) for c in rows for l in c}
    assert all(any(word[abs(l)]==int(l>0) for l in c) for c in rows)
    return status,word,log
