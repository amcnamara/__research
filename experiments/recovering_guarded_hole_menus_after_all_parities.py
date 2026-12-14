"""Recover disjoint coordinate blocks from a parity-eliminated Boolean system.

The input to recover() consists only of the restricted mixed polynomials.
Each monomial is represented by a bit mask. A returned menu system is
equivalent under the displayed linear embedding, even outside the promise.
"""
from itertools import combinations

from acquiring_an_order_before_mixed_affine_readouts import (
    add,apply,basis,bits,insert,plane,polar,solver,thin,units,values)
from closed_public_products_below_the_last_degree import indexbits,search
from filtering_a_hidden_binary_system_by_one_more_quadratic import pullback
from pinning_maximal_classes_of_affinely_hidden_binary_clauses import (
    restrict,transpose)
from separating_one_mixed_quadratic_by_polar_minors import multiply
from certifying_the_original_guard_order_before_witness_search import data


def eliminate(n,rows):
    """The sender's operation. Remove every affine row, remembering a section."""
    F,word,_=data(n,rows)
    masks=solver([word(polar(f)) for f in F])[1]
    A=[add(F,z) for z in masks]
    out=restrict(n,F,A)
    if out is None:
        return
    size,G,section=out
    return size,thin(size,G),section


def selectors(n,S):
    """Four-index Pfaffians as Boolean equations in mixed coefficient bits."""
    m=len(S)
    pairs=list(combinations(units(n),2))
    terms=units(m)+[a|b for b in units(m) for a in bits(b-1)]
    M={(a,b):sum((int((a|b) in p))<<i for i,p in enumerate(S))
       for a,b in pairs}
    piv={}
    for a,b,c,d in combinations(units(n),4):
        row=(multiply(M[a,b],M[c,d],m)^multiply(M[a,c],M[b,d],m)^
             multiply(M[a,d],M[b,c],m))
        insert(piv,row)
    return [{terms[i] for i in indexbits(r)} for r in piv.values()]


def path_masks(n,S,log):
    m=len(S)
    eqs=selectors(n,S)
    hits,report=search(m,3,eqs)
    log.append(("selectors",n,m,len(eqs),report['basis'],len(hits)))
    if len(hits)!=report["basis"] or not hits or hits[0]!=0:
        return
    rest=set(hits[1:])
    planes={z:plane(add(S,z)) for z in rest}
    if not all(planes.values()):
        return
    groups=[]
    while rest:
        G=[rest.pop()]
        for z in G:
            neighbors={x for x in rest if x^z in planes}
            G.extend(sorted(neighbors))
            rest-=neighbors
        normals=basis(x for z in G for x in planes[z])
        groups.append((normals,basis(G)))
    if sum(len(B) for _,B in groups)!=m or len(basis(
            x for _,B in groups for x in B))!=m:
        return
    return groups


def recover(n,rows,log=None):
    """Return slot count, widened equations, inverse and induced embedding."""
    if log is None:
        log=[]
    F=thin(n,rows)
    P=list(map(polar,F))
    if len(F)<3 or len(thin(n,P))!=len(F):
        return
    grouped=path_masks(n,P,log)
    if grouped is None:
        return
    return expand_slots(n,F,grouped,log)


def expand_slots(n,F,grouped,log):
    """Lift a spanning list of disjoint row groups to separate coordinates."""
    U=[]
    wide=[]
    for B,G in grouped:
        columns=transpose(n,B)
        lift,K=solver(columns)
        if any(lift(v) is None for v in units(len(B))):
            return
        start=len(U)
        U.extend(B)
        for z in G:
            g=add(F,z)
            f=pullback(len(B),g,lift)
            if pullback(n,f,lambda x:apply(columns,x))!=g:
                return
            wide.append({a<<start for a in f})
    columns=transpose(n,U)
    inverse,periods=solver(columns)
    if periods:
        return
    links=solver(U)[1]
    log.append(("slots",sorted(len(B) for B,G in grouped),len(links)))
    return len(U),wide+[set(bits(r)) for r in links],inverse,lambda x:apply(columns,x)


def solve(n,rows):
    """The input has already lost every original parity row."""
    from matching_the_affine_syndromes_of_hidden_choice_blocks import solve as match
    rows=list(map(set,rows))
    log=[]
    wide=recover(n,rows,log)
    if wide is None:
        return "outside",None,log
    width,F,inverse,forward=wide
    status,y,trace=match(width,F)
    if y is None:
        return status,None,log+trace
    x=inverse(y)
    assert x is not None and forward(x)==y and not values(rows,x)
    return "verified",x,log+trace
