"""Restore locally forced triples after all linear equations were removed.

Masks index row combinations, never input assignments. The full solver uses
the independently maintained labelled-graph matcher only after reconstruction.
"""
from itertools import combinations
from recovering_guarded_hole_menus_after_all_parities import (
    add,apply,basis,expand_slots,plane,polar,pullback,search,selectors,
    solver,thin,transpose,values)


def full_planes(n,F,log):
    P=list(map(polar,F))
    m=len(F)
    if not m or len(thin(n,P))!=m:
        return {}
    eqs=selectors(n,P)
    for d in sorted({min(m,3),min(m,4)}):
        hits,report=search(m,d,eqs)
        log.append(("selectors",d,len(eqs),report["basis"],len(hits)))
        if len(hits)==report["basis"]:
            break
    else:
        return {}
    groups={}
    for h in hits:
        if not h:
            continue
        B=plane(add(P,h))
        if B is None:
            return {}
        columns=transpose(n,B)
        lift=solver(columns)[0]
        g=add(F,h)
        f=pullback(2,g,lift)
        if pullback(n,f,lambda x:apply(columns,x))!=g:
            continue
        if sum(bool(values([f],x)) for x in range(4))==1:
            groups[h]=(B,[h])
    log.append(("products",len(groups)))
    return groups


def bases(columns,m):
    """One five-term relation suffices at any node still containing the true basis."""
    if len(columns)==m:
        if len(basis(columns))==m:
            yield columns
        return
    if len(columns)<m:
        return
    for a,b,c,d,e in combinations(columns,5):
        if not a^b^c^d^e:
            for drop in (a,b,c,d,e):
                yield from bases([x for x in columns if x!=drop],m)
            break


def restored(n,rows,log):
    """Yield width, expanded system, inverse and forward chart."""
    F=thin(n,rows)
    groups=full_planes(n,F,log)
    if len(groups)-len(F)>len(F).bit_length():
        return
    for cols in bases(sorted(groups),len(F)):
        wide=expand_slots(n,F,[groups[i] for i in cols],log)
        if wide is not None:
            yield wide


def solve(n,rows):
    from matching_nonrooted_menus_by_their_graphic_differences import solve as match
    rows=list(map(set,rows))
    log=[]
    for N,G,inverse,forward in restored(n,rows,log):
        status,v,more=match(N,G)
        log.extend(more)
        if status=="empty":
            return status,None,log
        if status=="verified":
            x=inverse(v)
            assert x is not None and forward(x)==v and not values(rows,x)
            return status,x,log
    return "outside",None,log
