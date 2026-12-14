"""Dynamic transport after separating a readout from mixed one-guard rows."""
from choosing_an_affine_retraction_of_mixed_public_equations import (
    bits,candidates,degree,differ,evaluate,insert,normal,product_term,
    restrict,saturated,solver,terms,units)
from filtering_a_hidden_binary_system_by_one_more_quadratic import pullback
from repairing_private_pairs_on_a_common_quadratic_space import (
    linear_chart,mixed,values)
from surviving_public_selector_monomials import macaulay


def forms(n,R,v):
    """Return a spanning affine list of the legal fold tests for v."""
    pos = {x:i for i,x in enumerate(terms(n,2))}
    m = len(pos)
    span = {}
    def packed(f):
        return sum(1<<pos[x] for x in f)
    for f in R:
        insert(span,packed(f))
    D = [differ(f,v) for f in R]
    def column(t):
        return int(bool(t&v)) | sum(
            normal(span,packed(product_term(d,t)))<<(1+i*m)
            for i,d in enumerate(D))
    solve,K = solver([column(t) for t in [0]+units(n)])
    a = solve(1)
    if a is not None:
        for b in [0]+K:
            x = a^b
            yield set(bits(x>>1))^({0} if x&1 else set())


def witness(n,R,q):
    """Nonzero on the unfiltered parent, given the exact low rows R."""
    pos = {x:i for i,x in enumerate(terms(n,2))}
    span = {}
    for f in R:
        insert(span,sum(1<<pos[x] for x in f))
    return bool(normal(span,sum(1<<pos[x] for x in q)))


def view(n,R,q,v):
    """Return h or None on a direction v. R must span I_2 of the base.
    q is a polynomial of degree at most two, wanted *one*. A returned form
    certifies a retraction of the base retaining some hit of q.
    """
    if degree(q)>2 or v<0 or v>>n:
        raise ValueError("quadratic target and a direction on n bits required")
    for h in forms(n,R,v):
        def reset(x):
            return x^(v if evaluate(h,x) else 0)
        if witness(n,R,pullback(n,q,reset)):
            return h
    return None



def choose(n,F,q,propose=candidates,audit=None):
    """Use one closure on the base and transport its rows along the path.

    'zero' is exact only under the initial completeness hypothesis.
    'missing' means that the proposed direction supply failed.
    """
    incoming = tuple(map(frozenset,F))
    wanted = frozenset(q)
    if degree(wanted)>2:
        raise ValueError("readout degree exceeds two")
    R = saturated(n,incoming)
    if not witness(n,R,wanted):
        return "zero",None,[]
    lifts,trace = [],[]
    while n:
        if audit:
            audit(n,R,q)
        for v in propose(n,R):
            h = view(n,R,q,v)
            if h:
                trace.append((n,v,tuple(sorted(h))))
                n,R,lift = restrict(n,R,[h])
                q = pullback(n,q,lift)
                lifts.append(lift)
                break
        else:
            return "missing",None,trace
    y = 0
    for lift in reversed(lifts):
        y = lift(y)
    assert not values(incoming,y) and evaluate(wanted,y)
    return "verified",y,trace


def chain(n,seed=37):
    """Implications and an endpoint readout. The old zero word fails."""
    F = [{x,x|2*x} for x in units(n-1)]
    q, = linear_chart(n,[{1|(1<<(n-1))}],seed)
    return mixed(n,F,seed),q


def profile(n,F,q):
    from readout_frontier import moments
    Y = [x for x in range(1<<n) if not values(F,x)]
    span = {}
    ts = terms(n,2)
    for y in Y:
        insert(span,moments(y,ts))
    A = saturated(n,F)
    static = sum(t.bit_count()<=2 for t in macaulay(n,F,3))
    truthful = len(ts)-len(span)
    assert len(A)==truthful
    count = sum(evaluate(q,y) for y in Y)
    assert bool(count)==witness(n,A,q)
    return len(Y),count,truthful,static,len(A),degree(q)



def controls():
    for n in (6,8,10):
        F,q = chain(n)
        root = list(F)
        target = set(q)
        stats = [profile(n,F,q)]
        status,x,trace = choose(n,F,q)
        for m,v,test in trace:
            h = set(test)
            # Reclose the original restricted rows only for comparison.
            d,root,lift = restrict(m,root,[h])
            target = pullback(d,target,lift)
            stats.append(profile(d,root,target))
        assert status==("missing" if n==10 else "verified")
        assert all(s[1]==1 for s in stats)
        if n==8:
            assert [s[2:5] for s in stats[:3]]==[(28,13,28),(21,11,21),(15,9,15)]
        print("first three profiles",n,status,x,len(trace),stats[:3])


if __name__=="__main__":
    controls()
