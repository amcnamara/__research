"""Recover an affine test and a legal translation even when the flag mixes.

A prior candidate is tried first. Only unrestricted Gaussian computations and a
bounded-degree product of zero indicators are needed in the additional test.
No input directions, affine forms or answers are supplied.
"""
from itertools import combinations

from choosing_an_affine_retraction_of_mixed_public_equations import (
    acquire,affine_fold,apply,bits,candidates,degree,evaluate,insert,low,
    normal,polars,product_term,restrict,solver,terminal,terms,units)
from recovering_public_patterns_for_hidden_trigger_products import (
    basis,directions,kernel)


def extensions(n,R):
    """Two contraction spaces differing by one dimension can reveal Q."""
    B = list(polars(n,R))
    spaces = {}
    for v in directions(n,R,{}):
        P = basis(apply(M,v) for M in B)
        if P:
            spaces.setdefault(tuple(kernel(n,P)),P)
    seen = set()
    for P,J in combinations(spaces.values(),2):
        Q = basis(P+J)
        if len(Q)!=1+max(len(P),len(J)):
            continue
        dual = tuple(kernel(n,Q))
        if dual in seen:
            continue
        seen.add(dual)
        # Equations cutting out the directions with contraction in Q.
        A = basis(apply(M,w) for M in B for w in dual)
        if len(basis(A+Q))>=len(A)+2:
            yield Q,A


def atoms(n,R,Q):
    """Find affine bits in <1,Q> whose one set on Y fixes every Q value."""
    pos = {t:i for i,t in enumerate(terms(n,2))}
    def pack(f):
        return sum(1<<pos[x] for x in f)
    span = {}
    for f in R:
        insert(span,pack(f))
    words = [1]+[2*p for p in Q]
    coord = [set(bits(x>>1))^({0} if x&1 else set()) for x in words]
    plain = [normal(span,pack(f)) for f in coord]
    if len(basis(plain))<len(words):
        return
    live = [(0,units(len(words)))]
    for i,p in enumerate(Q):
        matrix = []
        for f in coord:
            g = set()
            for x in bits(p):
                g ^= product_term(f,x)
            matrix.append(normal(span,pack(g)))
        following = []
        for label,B in live:
            for bit in (0,1):
                equations = [apply(matrix,b)^(apply(plain,b) if bit else 0) for b in B]
                _,rel = solver(equations)
                if rel:
                    following.append((label|(bit<<i),[apply(B,r) for r in rel]))
        live = following
        if not live:
            return
    get_anchor,_ = solver([sum(bool(p&x)<<i for i,p in enumerate(Q)) for x in units(n)])
    for label,B in live:
        a = get_anchor(label)
        for b in B:
            code = apply(words,b)
            g = set(bits(code>>1))^({0} if code&1 else set())
            if code>>1 and evaluate(g,a):
                yield g,a


def limited(n,F,bound):
    """Solve once the number of residual independent equations is bounded."""
    lifts = []
    while True:
        ts = terms(n,2)
        pos = {t:i for i,t in enumerate(ts)}
        rows = basis(sum(1<<pos[t] for t in f) for f in F)
        R = [{ts[t.bit_length()-1] for t in bits(row)} for row in rows]
        if {0} in R:
            return None
        affine = [f for f in R if degree(f)==1]
        if not affine:
            if len(R)>bound:
                return None
            y = terminal(n,R)
            if y is None:
                return None
            for lift in reversed(lifts):
                y = lift(y)
            return y
        view = restrict(n,R,affine)
        if view is None:
            return None
        n,F,lift = view
        lifts.append(lift)


def targets(labels,g):
    """The one sets of distinct labels are disjoint. Force zero or one of them."""
    rest = [f for f,_ in labels if f!=g]
    if rest:
        yield [g]+rest
        for f in rest:
            yield [g]+[p^({0} if p==f else set()) for p in rest]


def move(n,R,bound,*,resolve=True):
    old = 0
    for v in candidates(n,R):
        old += 1
        h = affine_fold(n,R,v)
        if h is not None:
            return h,("basis",n,old,v)
    oldspaces = labels = 0
    for Q,A in extensions(n,R):
        oldspaces += 1
        cells = list(atoms(n,R,Q))
        for g,a in cells:
            labels += 1
            # x=a+v solves this system iff v is a transverse shift in T
            # whose differences vanish at the one-set label.
            shifted = [f^({0} if evaluate(f,a) else set()) for f in R]
            pins = [set(bits(w))^({0} if (w&a).bit_count()%2 else set()) for w in A]
            options = [[g]]
            if resolve:
                options.extend(targets(cells,g))
            for which,condition in enumerate(options):
                view = restrict(n,shifted,pins+condition)
                if view is None:
                    continue
                k,F,lift = view
                y = limited(k,F,bound)
                if y is None:
                    continue
                v = lift(y)^a
                assert evaluate(g,0)^evaluate(g,v)
                return g,("translated",n,old,oldspaces,labels,len(Q),which,k,v)
    return None,("no move",n,old,oldspaces,labels)


def solve(n,F,*,allowance=2,last=1,shift_bound=1,resolve=True):
    """On any input 'outside' means no conclusion. All parameters are fixed."""
    F = original = tuple(map(frozenset,F))
    if min(n,last,shift_bound)<0 or any(t<0 or t.bit_length()>n or t.bit_count()>2
                                        for f in F for t in f):
        raise ValueError("expected Boolean quadratics and nonnegative bounds")
    log = []
    lifts = []
    while True:
        R = low(n,F,allowance)
        if {0} in R:
            return "empty",None,log+[("contradiction",n)]
        pins = [f for f in R if degree(f)==1]
        if pins:
            log.append(("affine",n,len(pins)))
        elif len(R)<=last:
            x = terminal(n,R)
            log.append(("terminal",n,len(R)))
            if x is None:
                return "empty",None,log
            for lift in reversed(lifts):
                x = lift(x)
            if any(evaluate(f,x) for f in original):
                raise ArithmeticError("wrong primary return")
            return "verified",x,log
        else:
            g,trial = move(n,R,shift_bound,resolve=resolve)
            if g is None:
                return "outside",None,log+[trial]
            log.append(trial+(sum(g),int(0 in g)))
            pins = [g]
        view = restrict(n,R,pins)
        if view is None:
            return "empty",None,log
        k,F,lift = view
        assert k<n
        n = k
        lifts.append(lift)


def read(rows,**kw):
    rows = tuple(map(tuple,rows))
    if any(len(c)!=3 or 0 in c or len(set(map(abs,c)))!=3 for c in rows):
        return "outside",None,[]
    parsed = acquire(rows)
    if parsed is None:
        return "outside",None,[]
    n,F,expand,_,_ = parsed
    status,x,log = solve(n,F,**kw)
    if status!="verified":
        return status,None,log
    word = expand(x)
    if (set(word)!={abs(l) for c in rows for l in c}
            or not all(any(word[abs(l)]==int(l>0) for l in c) for c in rows)):
        return "outside",None,log
    return status,word,log
