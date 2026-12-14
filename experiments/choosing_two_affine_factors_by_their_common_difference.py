"""Choose a factor from differences of products without naming the extra row.

All equations are wanted zero. Pins in this module are affine forms, represented
by sets of monomial masks as in reading_a_quadratic_test_on_mixed_one_guard_equations.
"""
from itertools import combinations
from reading_a_quadratic_test_on_mixed_one_guard_equations import (
    factors,units,terms,basis,values,add,restrict,differ,product_basis,propose,
    choose,acquire,separate)
from recovering_public_patterns_for_hidden_trigger_products import (
    bits,apply,solver,kernel)
from choosing_an_affine_retraction_of_mixed_public_equations import insert,saturated
from filtering_a_hidden_binary_system_by_one_more_quadratic import pullback


def thin(n,F):
    piv={}
    out=[]
    pos={t:i for i,t in enumerate(terms(n,2))}
    for f in F:
        if insert(piv,sum(1<<pos[t] for t in f)) is not None:
            out.append(f)
    return out


def products(n,F):
    R=thin(n,F)
    if all(factors(n,f) is not None for f in R):
        return R
    B=product_basis(n,R)
    if len(B)==len(R):
        return [add(R,u) for u,_ in B]


def pack(a):
    return (0 in a)+2*sum(a-{0})


def unpack(v):
    return set(bits(v>>1))^({0} if v&1 else set())


def facets(n,f):
    a,b=factors(n,f)
    return (a,b,a^b^{0}) if b!={0} else (a,)


def transversal(n,F,plane):
    # Translate while each difference is zero or in the flat.
    constraints=[]
    for f in F:
        Q=facets(n,f)
        if len(Q)==1:
            if 1 not in plane:constraints.append(pack(Q[0])>>1)
            continue
        active=[p for p in Q if pack(p) in plane]
        if len(active)<=1:
            constraints.extend(pack(g)>>1 for g in (active or list(Q)[:2]))
        else:
            # Every such factor is in plane, require directions annihilating plane.
            constraints.extend(pack(g)>>1 for g in active)
    constraints.extend(p>>1 for p in plane)
    return kernel(n,constraints)


def column(F,v):
    return [pack(differ(f,v)) for f in F]


def maskset(n,F):
    return sorted({1}|{pack(g) for f in F for g in facets(n,f)})


def dirs(n,F,r):
    S=maskset(n,F)
    done=set()
    for sub in combinations(S,r):
        plane=sub if r==1 else sub+(sub[0]^sub[1],)
        code=tuple(sorted(plane))
        if code in done:continue
        done.add(code)
        V=transversal(n,F,plane)
        if V:
            yield V,plane


def first(n,F):
    for U,a in dirs(n,F,1):
        for v in U:
            if any(column(F,v)):return v


def cut(n,F,v):
    """Rows fixed by the shift, the two covering cuts and one leftover."""
    C=column(F,v)
    _,rel=solver(C)
    K=[add(F,w) for w in rel]
    j=next(i for i,a in enumerate(C) if a)
    G=[g for g in facets(n,F[j]) if differ(g,v)]
    i=next((i for i,a in enumerate(C) if a and a!=C[j]),None)
    return K,G,None if i is None else F[i]


def triangular(n,F):
    """Recognize a guard presentation of the row span, including off promise."""
    F=products(n,F)
    if F is None:
        return False
    while F:
        v=first(n,F)
        if not v:
            return False
        _,G,_=cut(n,F,v)
        n,F,_=restrict(n,F,[G[0]])
        F=thin(n,F)
    return True


def compressed(n,F,V):
    """A basis modulo periods, since both rows and all differences are public."""
    cols=[sum(a<<((n+1)*j) for j,a in enumerate(column(F,v))) for v in V]
    piv={}
    return [v for v,c in zip(V,cols) if insert(piv,c) is not None]


def trials(n,F,power=0):
    seen=set()
    for V,plane in dirs(n,F,2):
        U=compressed(n,F,V)
        d=len(U)
        # A useful plane always has dimension at most three modulo periods.
        small=d<=3 or (power and 1<<d <= (n+1)**power)
        if not small:
            continue
        for mask in range(1,1<<d):
            v=apply(U,mask)
            code=tuple(column(F,v))
            if code not in seen and len(basis(code))==2:
                seen.add(code)
                yield v,d,plane,small


def solve(n,F,*,power=0,certify=False):
    """One greedy chain, then polynomially many pairs. Failure is outside.

    With certify=True require a verified triangular kernel before the two tests.
    Otherwise also allow opportunistic hits after checking every original row.
    """
    if n<0 or power<0:
        raise ValueError("nonnegative parameters required")
    F=list(map(frozenset,F))
    original=F
    trace=[]
    back=[]
    def result(x):
        for lift in reversed(back):
            x=lift(x)
        assert not values(original,x)
        return "verified",x,trace
    if {0} in saturated(n,F):
        return "empty",None,trace
    F=products(n,F)
    if F is None:
        data=separate(n,original)
        if data is None:
            return "outside",None,trace
        T,f,mask,method=data
        status,x,_=choose(n,T,f^{0},propose)
        trace.append((method,mask,status))
        return result(x) if x is not None else ("outside",None,trace)
    while F:
        v=first(n,F)
        if v is None:
            break
        _,G,_=cut(n,F,v)
        trace.append(("rank1",n,v,pack(G[0])))
        n,F,lift=restrict(n,F,[G[0]])
        F=thin(n,F)
        back.append(lift)
    if not F:
        return result(0)
    for v,d,plane,small in trials(n,F,power):
        K,G,t=cut(n,F,v)
        assert t is not None
        trace.append(("rank2",n,v,d,plane,small))
        for g in G:
            k,H,lift=restrict(n,K,[g])
            if certify and not triangular(k,H):
                trace.append(("rejected",pack(g)))
                break
            status,x,_=choose(k,H,pullback(k,t,lift)^{0},propose)
            trace.append(("factor",pack(g),status))
            if x is not None:
                return result(lift(x))
    return "outside",None,trace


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
