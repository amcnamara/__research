"""Recover finite choice sets in independent supports and match odd demands."""
from itertools import combinations

from pinning_maximal_classes_of_affinely_hidden_binary_clauses import saturated
from closed_public_products_below_the_last_degree import search
from recovering_locally_restricted_guard_spaces_from_public_rows import (
    acquire,add,basis,data,finest,local_rows,polar,pullback,
    right_inverse,solver,thin,units,values)


def choices(n,F):
    F,word,cols=data(n,F)
    S=thin(n,[polar(f) for f in F])
    parts=finest(n,S)
    if parts is None:
        return
    rel=solver([word(polar(f)) for f in F])[1]
    A=[add(F,q) for q in rel]
    if solver(cols)[0](word({0})) is not None:
        return [],1,None
    # Evaluate only affine rows supported in the sum of the polar pieces.
    U=[a for B in parts for a in B]
    rows=solver(U+[sum(f) for f in A])[1]
    H=[add(A,z>>len(U)) for z in rows]
    spaces=[local_rows(n,F,B) for B in parts]
    if len(thin(n,A+[f for rows in spaces for f in rows]))!=len(thin(n,F)):
        return
    lift=right_inverse(n,U)
    menus=[]
    off=0
    for B,L in zip(parts,spaces):
        s=len(B)
        view=lambda x:lift(x<<off)
        C=saturated(s,[pullback(s,f,view) for f in L])
        if {0} in C:
            return [],1,None
        if len(thin(s,[polar(f) for f in C]))!=s*(s-1)//2:
            return
        points,_=search(s,2,C)
        table={}
        for p in points:
            x=view(p)
            assert not values(L,x)
            table[values(H,x)^values(H,0)]=p<<off
        if not table:
            return [],1,None
        menus.append(table)
        off+=s
    out=solver([sum(((a&u).bit_count()%2)<<i for i,a in
                     enumerate(U+[sum(f) for f in A])) for u in units(n)])[0]
    return menus,values(H,0),lambda w:out(w|(values(A,0)<<len(U)))


def roots(menus):
    """Choose one origin per set making all distinct nonzero labels independent."""
    possible=[set(M) for M in menus]
    links=[[] for _ in menus]
    faces=[]
    for M in menus:
        if not M or len(basis(z^min(M) for z in M))!=len(M)-1:
            return
        faces.append({x^y:(x,y) for x,y in combinations(M,2)})
    for i,j in combinations(range(len(menus)),2):
        common=faces[i].keys() & faces[j].keys()
        if not common:
            continue
        X,Y=({x for d in common for x in faces[k][d]} for k in (i,j))
        possible[i]&=X
        possible[j]&=Y
        if len(common)>1:
            shifts=[min(X)^y for y in sorted(Y) if {x^min(X)^y for x in X}==Y]
            if len(shifts)!=1:
                return
            links[i].append((j,shifts[0]))
            links[j].append((i,shifts[0]))
    answer=[None]*len(menus)
    for i in range(len(menus)):
        if answer[i] is not None:
            continue
        offset={i:0}
        todo=[i]
        allowed=possible[i].copy()
        while todo:
            j=todo.pop()
            allowed&={v^offset[j] for v in possible[j]}
            for k,d in links[j]:
                if k in offset:
                    if offset[k]!=offset[j]^d:
                        return
                else:
                    offset[k]=offset[j]^d
                    todo.append(k)
        if not allowed:
            return
        for j,s in offset.items():
            answer[j]=min(allowed)^s
    labels=sorted({v^r for r,M in zip(answer,menus) for v in M if v!=r})
    if len(basis(labels))==len(labels):
        return answer,labels


def match(available,required):
    """Augment to cover the odd labels. On failure return a Hall obstruction."""
    assignment=[0]*len(available)
    for u in required:
        todo=[u]
        labels={u}
        via={}
        while todo:
            a=todo.pop()
            for i,M in enumerate(available):
                if a not in M or i in via:
                    continue
                via[i]=a
                b=assignment[i]
                if not b:
                    break
                todo.append(b)
                labels.add(b)
            else:
                continue
            break
        else:
            assert len(labels)>len(via)
            return None,(sorted(labels),sorted(via))
        while True:
            a=via[i]
            j=assignment.index(a) if a in assignment else None
            assignment[i]=a
            if j is None:
                break
            i=j
    return assignment,None


def solve(n,F):
    """Three outcomes. Only a checked obstruction can reject a branch."""
    F=list(map(set,F))
    table=choices(n,F)
    if table is None:
        return "outside",None,[]
    menus,y,back=table
    if back is None:
        return "empty",None,[("local",)]
    origin=roots(menus)
    log=[("sizes",tuple(map(len,menus)))]
    if origin is None:
        return "outside",None,log
    r,L=origin
    for a in r:
        y^=a
    z=solver(L)[0](y)
    if z is None:
        return "empty",None,log+[("span",)]
    required=[x for i,x in enumerate(L) if z>>i&1]
    log.append(("labels",len(L),len(required)))
    used,cut=match([{x^s for x in M} for M,s in zip(menus,r)],required)
    if cut:
        return "empty",None,log+[("Hall",*cut)]
    w=back(sum(M[s^x] for M,s,x in zip(menus,r,used)))
    assert w is not None and not values(F,w)
    return "verified",w,log


def read(rows):
    rows=tuple(map(tuple,rows))
    if any(len(c)!=3 or 0 in c or len(set(map(abs,c)))!=3 for c in rows):
        return "outside",None,[]
    parsed=acquire(rows)
    if not parsed:
        return "outside",None,[]
    n,F,expand,_,_=parsed
    status,x,log=solve(n,F)
    if x is None:
        return status,None,log
    w=expand(x)
    assert set(w)=={abs(l) for c in rows for l in c}
    assert all(any(w[abs(l)]==int(l>0) for l in c) for c in rows)
    return status,w,log
