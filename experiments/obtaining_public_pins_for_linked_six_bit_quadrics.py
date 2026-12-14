"""Choose weighted one-bit restrictions on a connected quadratic system.

Each input is a signed list of clauses. No coefficient chart, flag direction,
equation ordering, vertex labels or solutions are arguments of read().
"""
from itertools import combinations
from random import Random
from closed_public_products_below_the_last_degree import indexbits
from hidden_binary_literals_in_a_public_quadratic_span import product, wedge_masks
from recovering_public_patterns_for_hidden_trigger_products import (
    acquire,apply,basis,bits,common,evaluate,kernel,polars,solver,transpose,units)
from separating_one_mixed_quadratic_by_polar_minors import pfaffian
from testing_affine_identities_when_the_mixed_polar_has_rank_two import encode,linear_chart
from weighting_translations_across_public_quadratic_pins import (
    quad,translations,validate)


def add(F,mask):
    r = set()
    for j in indexbits(mask):
        r ^= F[j]
    return r


def dot(x,y):
    return (x&y).bit_count()%2


def split(n,F):
    """Recover the local forms, flag directions and actual affine flags."""
    m = len(F)
    A = pfaffian(n,F)
    edges = [add(F,s) for s in kernel(m,A)]
    H = basis(v for B in polars(n,edges) for v in B)
    K = kernel(n,H)
    r = len(A)
    if not r or len(H)!=r or n!=6*r:
        return
    # L maps the quotient of the row space into Hom(K,V*).
    reps = [F[u.bit_length()-1] for u in A]
    L = [[apply(B,d) for d in K] for B in polars(n,reps)]
    p = len(K)
    _,rels = solver([v for block in L for v in block])
    eqs = []
    for rel in rels:
        # For each Gamma, a left operator inducing Gamma must preserve
        # all linear dependencies of the columns of the L matrices.
        coeff = [(rel>>(i*p))&((1<<p)-1) for i in range(r)]
        eqs += transpose(n,[apply(block,x) for block in L for x in coeff])
    diagonal = [[(g>>(i*r))&((1<<r)-1) for i in range(r)]
                for g in kernel(r*r,eqs)]
    labels = common(r,diagonal)
    if len(labels)!=r or len(basis(labels))!=r:
        return
    main = [add(reps,v) for v in labels]
    W = [basis(apply(B,d) for d in K) for B in polars(n,main)]
    d = solver(H)[0]
    if any(len(Wi)!=5 for Wi in W) or len(basis(sum(W,[])))!=5*r:
        return
    ell = []
    for Wi in W:
        _,rel = solver(H+Wi)
        if len(rel)!=1:
            return
        ell.append(apply(H,rel[0]&((1<<r)-1)))
    if len(basis(ell))!=r:
        return
    pair = wedge_masks(n)
    def top(f):
        return sum(1<<i for i,v in enumerate(pair) if v in f)
    project,dep = solver([top(f) for f in edges])
    if dep:
        return
    signs = [None]*r
    links = []
    for i,j in combinations(range(r),2):
        q = product(ell[i],ell[j])
        z = project(top(q))
        if z is None:
            continue
        f = add(edges,z)^q
        y = d(sum(f-{0}))
        if y is None:
            return
        t,_ = solver([ell[i],ell[j]])
        flips = t(apply(H,y))
        if flips is None:
            return
        for k,b in [(i,flips>>1),(j,flips&1)]:
            if signs[k] not in (None,b):
                return
            signs[k] = b
        links.append((i,j,int((0 in f)^(flips==3))))
    if None in signs or len(links)!=len(edges):
        return
    return main,W,ell,signs,links


def domains(n,main,W,ell,signs):
    """Separate full translation spaces, including the partner of each flag."""
    sec,_ = solver(transpose(n,ell))
    origin = sec(sum(b<<i for i,b in enumerate(signs)))
    spaces = []
    for i,x in enumerate(ell):
        J = [j for j in range(len(W)) if j!=i]
        U = kernel(n,[v for j in J for v in W[j]])
        rows = [sum((evaluate(main[j],origin^v)^evaluate(main[j],origin))<<k
                    for k,v in enumerate(U)) for j in J]
        D = [apply(U,a) for a in kernel(len(U),rows)]
        if len(D)!=6 or not any(dot(v,x) for v in D):
            return
        first = next(v for v in D if dot(v,x))
        spaces.append([first]+[v^(first if dot(v,x) else 0) for v in D if v!=first])
    if len(basis(sum(spaces,[])))!=n:
        return
    return origin,spaces


def local_row(f,origin,D):
    # Small pullback on the public recovered block.
    b = evaluate(f,origin)
    out = {0} if b else set()
    z = [evaluate(f,origin^v) for v in D]
    for i,w in enumerate(z):
        if b^w:
            out.add(1<<i)
    for i,j in combinations(range(len(D)),2):
        if b^z[i]^z[j]^evaluate(f,origin^D[i]^D[j]):
            out.add((1<<i)|(1<<j))
    return out


def primary(n,F,weighted=True):
    Z = split(n,F)
    if Z is None:
        return None,"outside"
    main,W,ell,signs,links = Z
    if any(c for _,_,c in links):
        forced = {i for a,b,c in links if c for i in (a,b)}
        if any(not c and a in forced and b in forced for a,b,c in links):
            return None,"conflict"
        return None,"outside"
    data = domains(n,main,W,ell,signs)
    if data is None:
        return None,"outside"
    origin,spaces = data
    x = origin
    masses = []
    for D,f in zip(spaces,main):
        g = local_row(f,origin,D)
        if weighted:
            C = translations(6,[g],1,range(32))
            if not C:
                return None,"no transfer"
            validate(6,[g],1,C)
            masses.append(len(C))
        # With all flags inactive, each remaining five-bit graph is free
        # of exterior equations. It can be pinned to any valid point.
        y = next((v for v in range(0,64,2) if not evaluate(g,v)),None)
        if y is None:
            return None,"local failure"
        x ^= apply(D,y)
    if any(evaluate(f,x) for f in F):
        return None,"verification failure"
    return x,masses


def read(clauses,weighted=True):
    parsed = acquire(clauses)
    if parsed is None:
        return None,"outside"
    n,F,expand,_,_ = parsed
    x,log = primary(n,F,weighted)
    if x is None:
        return None,log
    word = expand(x)
    if not all(any(word[abs(i)]==int(i>0) for i in row) for row in clauses):
        return None,"failed original"
    return word,log


def system(m,bad=False):
    assert m>=3
    F = [{v<<(6*i) for v in quad(3)} for i in range(m)]
    for i,j in [(0,2)]+[(k,k+1) for k in range(m-1)]:
        a,b = 1<<(6*i),1<<(6*j)
        F.append({a,b,a|b}^({0} if not bad or (i,j) not in [(0,1),(1,2)] else set()))
    return F


def shuffled(m,seed,bad=False):
    # An invertible row change with each resulting row involving >=2
    # of the rank-six original quadrics. Distinct mixing from the inputs.
    rng = Random(seed+1009)
    F = linear_chart(6*m,system(m,bad),seed)
    from closed_public_products_below_the_last_degree import insert
    span = {}
    rows = []
    while len(span)<len(F):
        r = rng.randrange(1,1<<len(F))
        if (r&((1<<m)-1)).bit_count()>=2:
            if insert(span,r) is not None:
                rows.append(add(F,r))
    return rows


def trial(m,seed,sign,bad=False,old=False):
    F = shuffled(m,seed,bad)
    rows,_ = encode(6*m,F,sign,seed,preserve=True)
    word,log = read(rows)
    assert bool(word)!=bad and read(rows,False)[0]==word
    if bad:
        assert log=="conflict"
    if old:
        from recovering_public_patterns_for_hidden_trigger_products import read as prior
        other,report = prior(rows)
        print("prior",bool(other),len(report["trials"]),flush=True)
        assert other is None
    print("signed",m,seed,sign,len(rows),len(word or []),log,flush=True)
    return rows,word


def original(rows,word,sign,tiny=None):
    from reading_switch_witnesses_at_the_actual_public_address_rows import (
        Field,Selector,probe,short_print)
    selector = Selector(word,rows,sign)
    offset = 2*len(word)
    y = selector.variables[offset+1]
    assert selector.variables[offset:offset+2]==bytes((1-sign,sign))
    probe(Field(selector.Q),selector)
    if tiny is not None:
        short_print(tiny,sign,y)


if __name__=="__main__":
    from reading_switch_witnesses_at_the_actual_public_address_rows import packet
    tiny = packet()
    for m in (3,4,5):
        for sign in (0,1):
            rows,word = trial(m,37+sign,sign,False,m<=4)
            trial(m,37+sign,sign,True,m<=4)
            original(rows,word,sign,tiny if m==4 else None)
    for m in (6,8):
        for bad in (False,True):
            x,state = primary(6*m,shuffled(m,47,bad))
            assert (x is None)==bad
            print("mixed primary",m,bad,state,flush=True)
