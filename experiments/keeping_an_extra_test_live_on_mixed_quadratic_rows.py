"""Keep a known test through hidden retractions and two unknown conditions.

The support procedure uses degree four on the selector bits. Polynomial
calculus on the primary bits uses a different, fixed bound. All sets encode
Boolean polynomials by monomial support masks. Public rows are wanted zero.
"""
from itertools import combinations

from choosing_an_affine_retraction_of_mixed_public_equations import (
    degree,evaluate,indexbits,insert,normal,product_term,saturated)
from choosing_two_affine_factors_by_their_common_difference import (
    acquire,add,apply,basis,bits,column,compressed,cut,facets,factors,first,
    maskset,product_basis,propose,restrict,solver,terms,thin,transversal)
from transporting_readouts_under_public_affine_retractions import forms,pullback


def multiply(f,g):
    out=set()
    for t in g:
        out ^= product_term(f,t)
    return out


def joint(rows):
    w={0}
    for f in rows:
        w=multiply(w,f^{0})
    return w


def ideal(n,F,cap):
    """Return a membership test for reusable derivations within the cap."""
    table=terms(n,cap)
    pos={t:i for i,t in enumerate(table)}
    def pack(f):
        return sum(1<<pos[t] for t in f)
    lower=len(terms(n,cap-1))
    piv={}
    todo=list(map(pack,F))
    while todo:
        j=insert(piv,todo.pop())
        if j is None or j>=lower:
            continue
        if not j:
            return lambda f: True
        old=[table[i] for i in indexbits(piv[j])]
        for i in range(n):
            x=1<<i
            z=0
            for t in old:
                z ^= 1<<pos[x|t]
            todo.append(z)
    return lambda f:not normal(piv,pack(f))


def choose_known(n,F,w,trace):
    """An ordered row space and any one supplied live polynomial."""
    R=saturated(n,F)
    lifts=[]
    while n:
        belongs=ideal(n,R,max(3,degree(w)+1))
        if belongs(w):
            return
        step=None
        for v in propose(n,R):
            for h in forms(n,R,v):
                def reset(x):
                    return x^(v if evaluate(h,x) else 0)
                if not belongs(pullback(n,w,reset)):
                    step=h
                    break
            if step is not None:
                break
        if step is None:
            return
        n,R,lift=restrict(n,R,[step])
        w=pullback(n,w,lift)
        lifts.append(lift)
    if not evaluate(w,0) or any(evaluate(f,0) for f in R):
        return
    x=0
    for lift in reversed(lifts):
        x=lift(x)
    trace.append(("ordered",len(lifts)))
    return x


def sections(n,F):
    """Return generators that are products and a fixed complement."""
    F=thin(n,F)
    if all(factors(n,f) is not None for f in F):
        return F,[]
    B=product_basis(n,F)
    piv={}
    P=[]
    for u,_ in B:
        if insert(piv,u) is not None:
            P.append(add(F,u))
    lost=[f for i,f in enumerate(F) if insert(piv,1<<i) is not None]
    return P,lost


def proposals(n,F,r,width):
    seen=set()
    for sub in combinations(maskset(n,F),r):
        if len(basis(sub))<r:
            continue
        P=tuple(sorted(apply(sub,u) for u in range(1,1<<r)))
        if P in seen:
            continue
        seen.add(P)
        V=compressed(n,F,transversal(n,F,P))
        if len(V)>width:
            continue
        for a in range(1,1<<len(V)):
            v=apply(V,a)
            C=column(F,v)
            if len(basis(C))!=r:
                continue
            piv={}
            L=[f for f,c in zip(F,C) if insert(piv,c) is not None]
            _,rels=solver(C)
            K=[add(F,z) for z in rels]
            G=[g for g in facets(n,L[0]) if (v&sum(g)).bit_count()%2]
            yield v,len(V),K,G,L[1:]


def descend(n,F,w,unknown,trace,width):
    """Only recurse on fewer hidden conditions. Every returned bit is checked."""
    source=F
    incoming=w
    lifts=[]
    def out(x):
        if x is None:
            return
        for lift in reversed(lifts):
            x=lift(x)
        if all(not evaluate(f,x) for f in source) and evaluate(incoming,x):
            return x
    if not unknown:
        return out(choose_known(n,F,w,trace))
    R,lost=sections(n,F)
    if len(lost)>unknown:
        return
    if lost:
        trace.append(("split",n,len(R),len(lost)))
        w=multiply(w,joint(lost))
        unknown-=len(lost)
        if not unknown:
            return out(choose_known(n,R,w,trace))
    while R:
        v=first(n,R)
        if v is None:
            break
        G=cut(n,R,v)[1]
        for g in G:
            k,H,lift=restrict(n,R,[g])
            h=pullback(k,w,lift)
            # Recompute on the child, whose guaranteed deficiency did not grow.
            ok=not ideal(k,H,max(3,degree(h)+2*unknown+1))(h)
            trace.append(("one",n,v,tuple(sorted(g)),ok))
            if ok:
                n,R,w=k,thin(k,H),h
                lifts.append(lift)
                break
        else:
            return
    if not R:
        return out(choose_known(n,R,w,trace))
    for r in range(2,unknown+2):
        for v,d,K,G,L in proposals(n,R,r,3 if unknown==1 else width):
            for g in G:
                k,H,lift=restrict(n,K,[g])
                live=pullback(k,multiply(w,joint(L)),lift)
                trace.append(("trial",unknown,r,v,d,tuple(sorted(g)),degree(live)))
                y=descend(k,H,live,unknown+1-r,trace,width)
                if y is not None:
                    return out(lift(y))


def solve(n,F,*,width=5):
    F=tuple(map(frozenset,F))
    if n<0 or width<0 or any(t<0 or t.bit_length()>n or t.bit_count()>2
                              for f in F for t in f):
        raise ValueError("expected nonnegative dimensions and quadratic rows")
    trace=[]
    if ideal(n,F,5)({0}):
        return "empty",None,trace
    x=descend(n,F,{0},2,trace,width)
    return ("outside" if x is None else "verified"),x,trace


def read(clauses,**options):
    clauses=tuple(map(tuple,clauses))
    if any(len(c)!=3 or 0 in c or len(set(map(abs,c)))!=3 for c in clauses):
        return "outside",None,[]
    parsed=acquire(clauses)
    if parsed is None:
        return "outside",None,[]
    n,F,expand,_,_=parsed
    status,x,trace=solve(n,F,**options)
    if x is None:
        return status,None,trace
    word=expand(x)
    assert set(word)=={abs(l) for c in clauses for l in c}
    assert all(any(word[abs(l)]==int(l>0) for l in c) for c in clauses)
    return status,word,trace
