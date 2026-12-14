"""Polynomial degree-preserving transfers for a supplied candidate hyperplane.

The test sends x with x[0] == source to one or more points on the other
side. A nonzero coefficient is a parity weight, not a sampling probability.
The candidate translations are an explicit list. Exhaustive lists and direct
evaluation below are only small validation controls.
"""
from itertools import combinations, product

from closed_public_products_below_the_last_degree import evaluate, indexbits, insert
from extending_the_low_evaluations_of_a_mixed_public_filter import terms, units
from surviving_public_selector_monomials import macaulay, product_term


def bit_answer(span):
    if 0 in span:
        return None
    x = 1
    for j in sorted(span):
        if (span[j]&x).bit_count()%2:
            x |= 1<<j
    return x>>1


def derivative(f,v):
    # Affine difference of a quadratic.
    out = {0} if evaluate(f,v)^(0 in f) else set()
    for t in f:
        if t.bit_count()==2:
            for i in indexbits(t&v):
                out ^= {t^(1<<i)}
    return out


def remainder(rows,f):
    free = set()
    while f:
        t = max(f,key=lambda x:(x.bit_count(),x))
        if t in rows:
            f ^= rows[t]
        else:
            f.remove(t)
            free.add(t)
    return free


def translations(n,eqs,source,shifts,degree=2,extra=2):
    """Find degree <= degree weights on the final n-1 bits by elimination.

    shifts are written on those n-1 bits. Each actual translation flips the
    leading bit as well. None denotes a refusal. Test exact static membership
    only to degree degree+2+extra.
    """
    R = tuple(map(set,eqs))
    shifts = list(shifts)
    assert source in (0,1) and all(0<=v<1<<(n-1) for v in shifts)
    assert all(t.bit_count()<=2 and 0<=t<1<<n for f in R for t in f)
    T = terms(n-1,degree)
    l = len(T)
    span = {}
    rows = macaulay(n,R,degree+2+extra)
    for j,v in enumerate(shifts):
        for f in R:
            g = derivative(f,2*v+1)
            # Multiply by the indicator of the source slice.
            g = product_term(g,1) ^ (g if not source else set())
            constraints = {}
            for k,u in enumerate(T):
                for mon in remainder(rows,product_term(g,2*u)):
                    constraints[mon] = constraints.get(mon,0)^(1<<(1+j*l+k))
            for r in constraints.values():
                insert(span,r)
    # The zero-th moment is one. The moment for a nonempty set S
    # of coordinates has degree at most |S|-1.
    for s in T:
        for k,u in enumerate(T):
            if s and u.bit_count()<s.bit_count():
                continue
            lhs = sum(1<<(1+j*l+k) for j,v in enumerate(shifts) if v&s==s)
            insert(span,lhs|int(not s and not u))
    answer = bit_answer(span)
    if answer is None:
        return None
    return {v:{u for k,u in enumerate(T) if answer>>(j*l+k)&1}
            for j,v in enumerate(shifts) if (answer>>(j*l))&((1<<l)-1)}


def ranks(n,Y):
    basis = {}
    out = [0]
    for k in range(n+1):
        for part in combinations(units(n),k):
            t = sum(part)
            insert(basis,sum(1<<j for j,y in enumerate(Y) if y&t==t))
        out.append(len(basis))
    return out


def gaps(n,Y,i):
    """Degree d defect of restriction of vanishing polynomials to each bit."""
    whole = ranks(n,Y)
    pieces = [ranks(n,[y for y in Y if y>>i&1==b]) for b in (0,1)]
    return [[whole[j]-pieces[b][j]-pieces[1-b][j-1] for j in range(1,n+2)]
            for b in (0,1)]


def quad(r):
    return {0}|{3<<(2*i) for i in range(r)}


def validate(n,F,source,coeff):
    """Small control: check all parent points and all monomials literally."""
    free = n-1
    for x in range(1<<free):
        parent = (x<<1)|source
        V = [v for v,c in coeff.items() if evaluate(c,x)]
        assert len(V)%2
        if all(not evaluate(f,parent) for f in F):
            for v in V:
                assert all(not evaluate(f,parent^(2*v+1)) for f in F)
    for t in range(1<<free):
        # Mobius transform of the error on a monomial.
        a = [int(x&t==t)^(sum(evaluate(c,x) for v,c in coeff.items()
                               if (x^v)&t==t)%2) for x in range(1<<free)]
        for bit in units(free):
            for i in range(len(a)):
                if i&bit:
                    a[i] ^= a[i^bit]
        assert all(i.bit_count()<t.bit_count() for i,c in enumerate(a) if c)


def small():
    F = [quad(3)]
    X = [x for x in range(64) if not evaluate(F[0],x)]
    assert len(X)==28
    g = gaps(6,X,0)
    assert g==[[0,0,4,0,0,0,0],[0]*7]
    V = list(range(32))
    for source in (0,1):
        assert translations(6,F,source,V,1) is None
        weights = translations(6,F,source,V)
        assert (weights is None)==bool(source)
        if weights:
            validate(6,F,source,weights)
            print("quadratic translation support",len(weights),sorted(weights))
    A = [{(1<<i)|(1<<(6+i))} for i in range(6)]+F
    Y = [x for x in range(4096) if all(not evaluate(f,x) for f in A)]
    assert len(Y)==193
    assert gaps(12,Y,0)==[[0,0,16,24,9]+[0]*8,[0,1,10,23,14]+[0]*8]
    assert gaps(12,Y,6)[0]==[0]*13
    print("rank defects on x0 and y0",gaps(12,Y,0),gaps(12,Y,6))


def controls():
    """Identify the exact universal acquisition failure at the fixed host."""
    from check_a_fixed_prime_host_on_both_public_signs import all_corners
    from fixed_prime_rows_for_an_arbitrary_public_sat_input import host, grouped_word, satisfied
    all_corners()
    # The same matrix supports eight different unique targets.
    corners = list(product((0,1),repeat=3))
    for v in corners:
        clauses = [[(i+1)*(-1 if b else 1) for i,b in enumerate(w)]
                   for w in corners if w!=v]
        M,h = host(3,clauses)
        hits = [w for w in corners if all(satisfied(r,grouped_word(3,dict(enumerate(w,1))),b)
                                         for r,b in zip(M,h))]
        assert hits==[v]
    # An odd parity pin on the at-most-one relation can move zero to
    # the first unit by a single translation.
    # Check the first failure when pins overlap instead.
    E = [{(1<<i)|(1<<j)} for i,j in combinations(range(3),2)]
    Y = [x for x in range(8) if all(not evaluate(f,x) for f in E)]
    assert Y==[0,1,2,4]
    assert [x for x in Y if x.bit_count()%2]==[1,2,4]
    # Overlap on four sites: require one on each triple, impossible.
    triples = [sum(t) for t in combinations(units(4),3)]
    X = [x for x in range(16) if x.bit_count()<=1]
    counts = [len(X)]
    for t in triples:
        X = [x for x in X if (t&x).bit_count()%2]
        counts.append(len(X))
    assert counts==[5,3,2,1,0]
    print("fixed-host singleton patterns and parity path",len(corners),counts)


if __name__=="__main__":
    small()
    controls()
