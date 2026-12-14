"""Keep a known test through hidden retractions and a fixed number of unknown conditions.

The support procedure uses degree four on selector bits for two conditions. Polynomial
calculus on the primary bits uses a different, fixed bound. All sets encode
Boolean polynomials by monomial support masks. Public rows are wanted zero.
"""
from itertools import combinations

from choosing_an_affine_retraction_of_mixed_public_equations import (
    degree,evaluate,indexbits,insert,normal,product_term,saturated)
from choosing_two_affine_factors_by_their_common_difference import (
    acquire,add,apply,basis,bits,column,compressed,cut,facets,factors,first,pack,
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


def sections(n,F,hidden=2):
    """Return generators that are products and a fixed complement."""
    F=thin(n,F)
    if all(factors(n,f) is not None for f in F):
        return F,[]
    B=product_basis(n,F,cap=max(3,hidden+2))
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


def projected(n,F,h):
    """Output candidate hyperplanes. F consists of independent products.

    For each small span of affine factors, compress only one binary
    projection of the difference vectors. The full space can be large.
    """
    seen=set()
    masks=set()
    labels=[[1] if degree(f)<=1 else [pack(a) for a in facets(n,f)]
            for f in F]
    for r in range(2,h+2):
        for sub in combinations(maskset(n,F),r):
            if len(basis(sub))<r:
                continue
            codes={apply(sub,u):u for u in range(1,1<<r)}
            P=tuple(sorted(codes))
            if P in seen:
                continue
            seen.add(P)
            V=compressed(n,F,transversal(n,F,P))
            if not V:
                continue
            C=[[codes.get(a,0) for a in column(F,v)] for v in V]
            def project(c,j):
                return sum(((a&j).bit_count()%2)<<i for i,a in enumerate(c))
            for j in range(1,1<<r):
                X=basis(project(c,j) for c in C)
                if len(X)>h*(1<<(r-1))+h+1:
                    continue
                for a in range(1,1<<len(X)):
                    mask=apply(X,a)
                    # A new plane can suggest a new submask of an old mask.
                    if mask not in masks:
                        masks.add(mask)
                        yield mask,r,len(V),len(X),"projection"
                    # If no moving product is in the kernel, this recovers
                    # the full difference column. Try its coordinate bits.
                    col=[]
                    for i,row in enumerate(labels):
                        if not (mask>>i)&1:
                            col.append(0)
                            continue
                        L=[codes[p] for p in row if p in codes]
                        if len(L)!=1:
                            break
                        col.append(L[0])
                    else:
                        for b in range(r):
                            short=project(col,1<<b)
                            if short and short not in masks:
                                masks.add(short)
                                yield short,r,len(V),len(X),"recovered"


def divide(F,mask):
    """Kernel basis in row coordinates, and one complementary row."""
    j=mask.bit_length()-1
    return [f^F[j] if (mask>>i)&1 else f for i,f in enumerate(F) if i!=j],F[j]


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
    R,lost=sections(n,F,unknown)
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
    if len(R)<=unknown:
        return out(choose_known(n,[],multiply(w,joint(R)),trace))
    for r in range(2,unknown+2) if width else ():
        for v,d,K,G,L in proposals(n,R,r,3 if unknown==1 else width):
            for g in G:
                k,H,lift=restrict(n,K,[g])
                live=pullback(k,multiply(w,joint(L)),lift)
                trace.append(("trial",unknown,r,v,d,tuple(sorted(g)),degree(live)))
                y=descend(k,H,live,unknown+1-r,trace,width)
                if y is not None:
                    return out(lift(y))
    for mask,r,d,size,method in projected(n,R,unknown):
        K,p=divide(R,mask)
        live=multiply(w,p^{0})
        trace.append((method,unknown,r,d,size,mask,degree(live)))
        x=descend(n,K,live,unknown-1,trace,width)
        if x is not None:
            return out(x)


def solve(n,F,*,hidden=2,width=5):
    F=tuple(map(frozenset,F))
    if n<0 or hidden<0 or width<0 or any(t<0 or t.bit_length()>n or t.bit_count()>2
                              for f in F for t in f):
        raise ValueError("expected nonnegative dimensions and quadratic rows")
    trace=[]
    if ideal(n,F,max(3,2*hidden+1))({0}):
        return "empty",None,trace
    x=descend(n,F,{0},hidden,trace,width)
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
