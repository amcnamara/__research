"""Recover products of unknown affine literals after input and output mixing.

Coordinates are unknown homogeneous linear forms. Their omitted constants
become literal signs when lifting each polarized edge to a Boolean equation.
"""

from acquiring_a_partial_multiplication_space_from_signed_triples import acquire
from closed_public_products_below_the_last_degree import evaluate,insert,indexbits,nullspace
from semilinear_shift_grouping import solver,two_sat
from surviving_public_selector_monomials import apply,bits
from itertools import combinations


def wedge_masks(n):
    return [a|b for a,b in combinations([1<<i for i in range(n)],2)]


def polar_space(n,eqs):
    pos = {m:i for i,m in enumerate(wedge_masks(n))}
    S = {}
    for f in eqs:
        insert(S,sum(1<<pos[x] for x in f if x in pos))
    return S


def preserving(n,S):
    """With X stored in row order, require <R,(X wedge I+I wedge X)Q>=0."""
    pairs = list(combinations(range(n),2))
    def matrix(q):
        rows = [0]*n
        for k in indexbits(q):
            i,j = pairs[k]
            rows[i] |= 1<<j
            rows[j] |= 1<<i
        return rows
    perp = [matrix(r) for r in nullspace(S,len(pairs))[1]]
    system = {}
    for q in S.values():
        Q = matrix(q)
        for R in perp:
            eq = sum(apply(Q,v)<<(n*i) for i,v in enumerate(R))
            insert(system,eq)
    return [[x>>(n*i)&((1<<n)-1) for i in range(n)]
            for x in nullspace(system,n*n)[1]]


def common(n,A):
    # Nonzero common right eigenspaces. Split by a basis of the preserver.
    live = [{}]
    for M in A:
        new = []
        for e in live:
            for b in (0,1):
                rows = e.copy()
                for j,c in enumerate(M):
                    insert(rows,c^(b<<j))
                if len(rows)<n:
                    new.append(rows)
        assert len(new)<=n
        live = new
    return [v for e in live for v in nullspace(e,n)[1]]


def product(u,v):
    f = set()
    for a in bits(u):
        for b in bits(v):
            f ^= {a|b}
    return f


def restore(n,eqs,coordinates):
    """Return a checked 2-CNF or None. Refuse any independent affine condition."""
    if len(coordinates)!=n:
        return None
    invert,kernel = solver(coordinates)
    if kernel:
        return None
    pos = {m:i for i,m in enumerate(wedge_masks(n))}
    def top(f):
        return sum(1<<pos[x] for x in f if x in pos)
    def lift(y):
        f = set()
        for j in indexbits(y):
            f ^= eqs[j]
        return f
    project,null = solver([top(f) for f in eqs])
    if any(lift(y) for y in null):
        return None
    clauses = []
    for i,j in combinations(range(n),2):
        f = product(coordinates[i],coordinates[j])
        y = project(top(f))
        if y is None:
            continue
        g = f^lift(y)
        coeff = invert(sum(g))
        if coeff&~((1<<i)|(1<<j)):
            return None
        # F = u v + a u + b v + c. The one forbidden pair must be
        # (1+b,1+a). The constant c must equal a*b for this to hold.
        a,b = (coeff>>i)&1,(coeff>>j)&1
        if (0 in g)!=(a*b):
            return None
        clauses.append(((i+1)*(2*b-1),(j+1)*(2*a-1)))
    if len(clauses)+len(null)!=len(eqs):
        return None
    return clauses


def decide(n,eqs):
    eqs = tuple(map(frozenset,eqs))
    if n<2 or any(x<0 or x.bit_length()>n or x.bit_count()>2 for f in eqs for x in f):
        return "outside",None,{}
    S = polar_space(n,eqs)
    A = preserving(n,S)
    vertices = common(n,A)
    info = dict(rank=len(S),dimension=len(A),forms=vertices)
    clauses = restore(n,eqs,vertices)
    if clauses is None:
        return "outside",None,info
    info["clauses"] = clauses
    if not two_sat(clauses,n):
        return "impossible",None,info
    pinned = list(clauses)
    values = 0
    for i in range(n):
        b = not two_sat(pinned+[(-i-1,)],n)
        pinned.append(((i+1 if b else -i-1),))
        values |= b<<i
    columns = [sum((v>>j&1)<<i for i,v in enumerate(vertices)) for j in range(n)]
    answer = solver(columns)[0](values)
    assert answer is not None and all(not evaluate(f,answer) for f in eqs)
    return "verified",answer,info


def read(rows):
    rows = tuple(rows)
    parsed = acquire(rows)
    if parsed is None:
        return "outside",None,{}
    n,eqs,expand,_,_ = parsed
    status,x,info = decide(n,eqs)
    if x is None:
        return status,None,info
    word = expand(x)
    assert all(any(word[abs(i)]==int(i>0) for i in c) for c in rows)
    return status,word,info
