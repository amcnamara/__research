"""Choose and certify a restriction of public quadratics before finding one word.

The signed API checks the raw clauses. A refusal carries no negative claim on
arbitrary systems. The caller fixes the degree allowance before seeing the input.
"""

from closed_public_products_below_the_last_degree import indexbits,normal
from extending_the_low_evaluations_of_a_mixed_public_filter import terms
from pinning_maximal_classes_of_affinely_hidden_binary_clauses import (
    acquire,apply,bits,evaluate,insert,kernel,restrict,saturated,solver,units)
from recovering_public_patterns_for_hidden_trigger_products import (
    guesses,polars)
from surviving_public_selector_monomials import product_term


def degree(f):
    return max(map(int.bit_count,f),default=0)


def low(n,F,allowance=2):
    """Take the degree-at-most-two part of the static product space."""
    if allowance<1:
        raise ValueError("positive allowance required")
    bound = allowance+2
    ts = terms(n,bound)
    pos = {z:i for i,z in enumerate(ts)}
    span = {}
    for f in saturated(n,F):
        d = degree(f)
        if not d:
            return [{0}]
        for t in terms(n,bound-d):
            row = sum(1<<pos[z] for z in product_term(f,t))
            if insert(span,row)==0:
                return [{0}]
    return [{ts[j] for j in indexbits(f)} for i,f in span.items()
            if ts[i].bit_count()<=2]


def differ(f,v):
    """Boolean difference in direction v for a quadratic row."""
    out = set()
    for t in f:
        if t and t&v==t:
            out ^= {0}
        if t.bit_count()==2:
            for x in bits(t&v):
                out ^= {t^x}
    return out


def affine_fold(n,R,v):
    """Solve the h(v)+h(0)=1 and h times row difference conditions."""
    monomials = terms(n,2)
    m = len(monomials)
    pos = {z:i for i,z in enumerate(monomials)}
    span = {}
    def pack(f):
        return sum(1<<pos[x] for x in f)
    for f in R:
        insert(span,pack(f))
    D = [differ(f,v) for f in R]
    def column(t):
        return int(bool(t&v)) | sum(
            normal(span,pack(product_term(d,t)))<<(1+i*m)
            for i,d in enumerate(D))
    cols = [column(t) for t in [0]+units(n)]
    h = solver(cols)[0](1)
    if h is None:
        return None
    return set(bits(h>>1))^({0} if h&1 else set())


def pattern_directions(n,R,P,a):
    """Deltas that vanish on a proposed active flat, without its unknown flag."""
    H = kernel(n,P+[apply(Q,x) for x in kernel(n,P) for Q in polars(n,R)])
    anchor = solver([sum(((p&t)!=0)<<j for j,p in enumerate(P))
                     for t in units(n)])[0](a)
    if anchor is None:
        return []
    # Differences are additive on H since all polars vanish on H x H.
    _,K = solver([sum((evaluate(f,anchor^v)^evaluate(f,anchor))<<j
                      for j,f in enumerate(R)) for v in H])
    return [apply(H,c) for c in K]


def candidates(n,R):
    # Empty active flat constraints give all global period directions.
    seen = set()
    for v in pattern_directions(n,R,[],0):
        seen.add(v)
        yield v
    for P,a in guesses(n,R,{}):
        for v in pattern_directions(n,R,P,a):
            if v not in seen:
                seen.add(v)
                yield v
    # Cheap extra proposals for charts exposing a direction directly.
    for v in units(n):
        if v not in seen:
            yield v


def terminal(n,R):
    """A minimum degree term of the product of the zero indicators."""
    indicator = {0}
    for f in R:
        following = indicator.copy()
        for t in f:
            following ^= product_term(indicator,t)
        indicator = following
    if not indicator:
        return None
    return min(indicator,key=lambda t:(t.bit_count(),t))


def solve(n,F,*,allowance=2,last=1):
    """Use fixed last and allowance. Return (status, word, trace)."""
    original = tuple(map(frozenset,F))
    if n<0 or last<0 or any(t<0 or t.bit_length()>n or t.bit_count()>2
                           for f in original for t in f):
        raise ValueError("Boolean quadratics and nonnegative bounds required")
    F = original
    trace = []
    lifts = []
    while True:
        R = low(n,F,allowance)
        if {0} in R:
            return "empty",None,trace+[("contradiction",n)]
        linear = [f for f in R if degree(f)==1]
        if linear:
            view = restrict(n,R,linear)
            if view is None:
                return "empty",None,trace+[("affine contradiction",n)]
            trace.append(("affine",n,len(linear)))
        elif len(R)<=last:
            x = terminal(n,R)
            trace.append(("terminal",n,len(R)))
            if x is None:
                return "empty",None,trace
            for lift in reversed(lifts):
                x = lift(x)
            if any(evaluate(f,x) for f in original):
                raise ArithmeticError("failed original equation")
            return "verified",x,trace
        else:
            tried = 0
            for v in candidates(n,R):
                tried += 1
                h = affine_fold(n,R,v)
                if h is not None:
                    assert evaluate(h,0)^evaluate(h,v)
                    trace.append(("retract",n,len(R),tried,v,sum(h),int(0 in h)))
                    view = restrict(n,R,[h])
                    break
            else:
                return "outside",None,trace+[("no fold",n,len(R),tried)]
        old_n = n
        n,F,lift = view
        assert n<old_n
        lifts.append(lift)


def read(rows,**kw):
    rows = tuple(map(tuple,rows))
    if any(len(c)!=3 or 0 in c or len(set(map(abs,c)))!=3 for c in rows):
        return "outside",None,[]
    parsed = acquire(rows)
    if parsed is None:
        return "outside",None,[]
    n,F,expand,_,_ = parsed
    status,x,trace = solve(n,F,**kw)
    if status!="verified":
        return status,None,trace
    word = expand(x)
    if (set(word)!={abs(l) for c in rows for l in c}
            or not all(any(word[abs(l)]==int(l>0) for l in c) for c in rows)):
        return "outside",None,trace
    return status,word,trace
