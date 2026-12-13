"""Find a public word when at most one indexed quadratic lies outside a hidden 2-CNF.

The filtered call is also valid for a given filter of any fixed degree.
A None reply is inconclusive without the stated presentation promise.
"""

from itertools import combinations
from pinning_maximal_classes_of_affinely_hidden_binary_clauses import (
    acquire,bits,evaluate,local,maximal,polar_space,preserving,restrict,
    saturated,units)
from surviving_public_selector_monomials import macaulay,order


def degree(f):
    return max((x.bit_count() for x in f),default=0)


def possible(n,low,target):
    """Target should evaluate to one. Degree-two rows already include every corner."""
    d = max(2,degree(target))
    span = macaulay(n,low,d)
    rest = set(target)
    while rest:
        x = max(rest,key=order)
        if x not in span:
            return True
        rest ^= span[x]
    return False


def pullback(n,h,lift):
    """Boolean interpolation of h after an affine restriction."""
    g = set()
    for k in range(min(n,degree(h))+1):
        for support in combinations(units(n),k):
            x = sum(support)
            if evaluate(g,x)!=evaluate(h,lift(x)):
                g.add(x)
    return g


def filtered(n,base,q):
    """Try to realize q=0 together with every base equation."""
    base = tuple(map(frozenset,base))
    q = frozenset(q)
    if n<0 or any(x<0 or x.bit_length()>n for f in base+(q,) for x in f):
        raise ValueError("variable outside range")
    if any(degree(f)>2 for f in base):
        raise ValueError("nonquadratic base")
    states = []
    charts = []
    target = q^{0}
    low = saturated(n,base)
    if not possible(n,low,target):
        return None,[("zero",n)]
    while True:
        linear = [f for f in low if degree(f)<=1]
        view = restrict(n,low,linear)
        if view is None:
            return None,states
        n,rows,lift = view
        charts.append(lift)
        target = pullback(n,target,lift)
        if not rows:
            if not target:
                return None,states
            y = min(target,key=order)
            states.append(("free",n,y))
            break
        A = preserving(n,polar_space(n,rows))
        trial = maximal(n,A)
        if not trial:
            return None,states
        U = trial[0]
        values = local(n,rows,U,all_values=True)
        if not values:
            return None,states
        words,size = values
        if not size:
            # Even if there are exponentially many local words, just one
            # arbitrary linear coordinate can be pinned inside a free class.
            words = [0,1]
        label = "clique" if size else "bit"
        for count,y in enumerate(words,1):
            pins = [set(bits(u))^({0} if y>>j&1 else set())
                    for j,u in enumerate(U if size else U[:1])]
            view = restrict(n,rows,pins)
            if view is None:
                continue
            child,short,branch = view
            h = pullback(child,target,branch)
            new = saturated(child,short)
            if possible(child,new,h):
                states.append((label,n,len(U),count,y))
                if child>=n:
                    raise ArithmeticError("no decrease")
                charts.append(branch)
                n,low,target = child,new,h
                break
        else:
            return None,states
    for lift in reversed(charts):
        y = lift(y)
    if any(evaluate(f,y) for f in base+(q,)):
        return None,states
    return y,states


def unknown(n,eqs):
    """Try every single omitted row, keeping the original polynomial clock."""
    eqs = tuple(map(frozenset,eqs))
    if not eqs:
        return 0,None,[]
    for i,q in enumerate(eqs):
        word,log = filtered(n,eqs[:i]+eqs[i+1:],q)
        if word is not None:
            return word,i,log
    return None,None,[]


def read(rows):
    rows = tuple(rows)
    parsed = acquire(rows)
    if parsed is None:
        return None,None,[]
    n,eqs,expand,_,_ = parsed
    word,i,log = unknown(n,eqs)
    if word is None:
        return None,None,[]
    candidate = expand(word)
    assert all(any(candidate[abs(x)]==int(x>0) for x in row) for row in rows)
    return candidate,i,log
