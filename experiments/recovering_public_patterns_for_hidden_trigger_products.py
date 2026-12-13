"""Find one word via the polar space of a hidden family of cross products.

Every public return is rechecked. Failure gives no unsatisfiability certificate.
Integer vectors are bit masks. Matrices are row lists, except for explicit
column lists passed to apply() and solver().
"""

from hidden_binary_literals_in_a_public_quadratic_span import common
from pinning_maximal_classes_of_affinely_hidden_binary_clauses import (
    acquire, apply, bits, commutant, decide, evaluate, insert, kernel, pack,
    polar_space, preserving, restrict, solver, transpose, units, unpack)


def basis(vectors):
    span = {}
    for v in vectors:
        insert(span,v)
    return list(span.values())


def times(X,Y):
    return [apply(Y,r) for r in X]


def algebra(n,generators):
    """Close under composition on the left. Store independent actual products."""
    span = {}
    out = []
    def add(X):
        if insert(span,pack(n,X)) is not None:
            out.append(X)
    add(units(n))
    for X in generators:
        add(X)
    for Y in out:
        for X in generators:
            add(times(X,Y))
    return out


def exterior_trace(X,r):
    """Coefficient of t^r in det(I+tX) by a sequence of Schur complements."""
    if r==1:
        return sum((a>>i)&1 for i,a in enumerate(X))&1
    poly = 1
    while X:
        b = X[0]>>1
        c = sum((row&1)<<i for i,row in enumerate(X[1:]))
        factor = 1 | ((X[0]&1)<<1)
        X = [row>>1 for row in X[1:]]
        # bD^j c with D the remaining principal submatrix.
        for i in range(2,r+1):
            factor |= ((b&c).bit_count()&1)<<i
            b = apply(X,b)
        updated = 0
        for bit in bits(factor):
            updated ^= poly*bit
        poly = updated&((2<<r)-1)
    return poly>>r


def radical(n,A):
    """Cohen, Ivanyos and Wales, Theorem 7, over the binary field."""
    B = A
    r = 1
    profile = []
    while r<=n and B:
        cols = [pack(n,X) for X in B]
        tests = [sum(exterior_trace(X,r)<<i for i,X in enumerate(B))]
        for Y in B:
            if r==1:
                mask = pack(n,transpose(n,Y))
                tests.append(sum(((m&mask).bit_count()&1)<<i for i,m in enumerate(cols)))
            else:
                tests.append(sum(exterior_trace(times(X,Y),r)<<i for i,X in enumerate(B)))
        B = [unpack(n,apply(cols,c)) for c in kernel(len(B),tests)]
        profile.append(len(B))
        r *= 2
    return B,profile


def layers(n,J):
    prev = []
    while len(prev)<n:
        perp = kernel(n,prev)
        larger = kernel(n,(apply(X,v) for X in J for v in perp))
        span = {}
        for x in prev:
            insert(span,x)
        extra = [x for x in larger if insert(span,x) is not None]
        if not extra:
            raise ArithmeticError("radical did not give an exhaustive filtration")
        yield prev,extra
        prev = prev+extra


def directions(n,F,log):
    # Use columns of each action, i.e. rows of the original form action.
    generators = [transpose(n,M) for M in preserving(n,polar_space(n,F))]
    A = algebra(n,generators)
    J,profile = radical(n,A)
    log["algebra"] = len(generators),len(A),profile
    log["layers"] = []
    cols = [transpose(n,M) for M in A]
    for prev,extra in layers(n,J):
        k = len(extra)
        coord,_ = solver(prev+extra)
        action = [transpose(k,[coord(apply(M,x))>>len(prev) for x in extra])
                  for M in cols]
        vectors = common(k,commutant(k,action))
        # Kill every possible error in lifting a vector from this layer.
        _,kill = solver([pack(n,[apply(M,x) for x in prev]) for M in cols])
        log["layers"].append((len(prev),k,len(vectors),len(kill)))
        for v in vectors:
            lift = apply(extra,v)
            images = [apply(M,lift) for M in cols]
            yield from basis(apply(images,c) for c in kill)


def polars(n,F):
    for f in F:
        cols = [0]*n
        for z in f:
            if z.bit_count()==2:
                x,y = bits(z)
                cols[x.bit_length()-1] ^= y
                cols[y.bit_length()-1] ^= x
        yield cols


def patterns(n,F,B,P,log):
    """Recover values on a candidate span even if its directions are ambiguous."""
    annihilator = kernel(n,P)
    H = kernel(n,P+[apply(Q,d) for Q in B for d in annihilator])
    coords,_ = solver(P)
    history = [len(H)]
    while H:
        k = len(H)
        # L and D_j are column lists, valued in the given equation coordinates.
        L = [sum((evaluate(f,d)^(0 in f))<<i for i,f in enumerate(F)) for d in H]
        packed = [sum(coords(apply(Q,d))<<(i*len(P)) for i,Q in enumerate(B)) for d in H]
        D = [[sum(((w>>(len(P)*i+j))&1)<<i for i in range(len(B))) for w in packed]
             for j in range(len(P))]
        allcols = [x for part in D for x in part]
        _,rels = solver(L+allcols)
        allowed = basis(c&((1<<k)-1) for c in rels)
        if len(allowed)<k:
            H = [apply(H,c) for c in allowed]
            history.append(len(H))
            continue
        section,_ = solver(allcols)
        lifts = [section(x) for x in L]
        dual = [[(v>>(k*j))&((1<<k)-1) for v in lifts] for j in range(len(P))]
        labels = {sum((apply(transpose(k,X),v)==v)<<j for j,X in enumerate(dual))
                  for v in common(k,dual)}
        log.append((len(P),history,len(labels)))
        return sorted(labels)
    log.append((len(P),history,0))
    return []


def guesses(n,F,log):
    B = list(polars(n,F))
    log["patterns"] = []
    seen = set()
    for d in directions(n,F,log):
        P = basis(apply(Q,d) for Q in B)
        key = tuple(kernel(n,P))
        if not P or key in seen:
            continue
        seen.add(key)
        for a in patterns(n,F,B,P,log["patterns"]):
            yield P,a


def solve(n,F):
    F = tuple(map(frozenset,F))
    if n<0 or any(t<0 or t.bit_length()>n or t.bit_count()>2 for f in F for t in f):
        raise ValueError("quadratic equations expected")
    log = {"trials":[]}
    for P,a in guesses(n,F,log):
        pins = [set(bits(p))^({0} if (a>>i)&1 else set()) for i,p in enumerate(P)]
        view = restrict(n,F,pins)
        if view is None:
            continue
        k,G,lift = view
        status,y,_ = decide(k,G)
        log["trials"].append((len(P),a,status))
        if status=="verified":
            x = lift(y)
            if not any(evaluate(f,x) for f in F):
                return x,log
    return None,log


def read(clauses):
    clauses = tuple(clauses)
    data = acquire(clauses)
    if data is None:
        return None,{}
    n,F,expand,_,_ = data
    x,log = solve(n,F)
    if x is None:
        return None,log
    word = expand(x)
    if set(word)!={abs(l) for c in clauses for l in c}:
        return None,log
    if not all(any(word[abs(l)]==int(l>0) for l in c) for c in clauses):
        return None,log
    log["primary"] = x
    return word,log
