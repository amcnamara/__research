"""Recover a full flag of hidden coordinate classes from one preserver."""

from hidden_binary_literals_in_a_public_quadratic_span import product
from pinning_maximal_classes_of_affinely_hidden_binary_clauses import (
    acquire, apply, bits, commutant, evaluate, insert, kernel, nullspace,
    pack, polar_space, preserving, restrict, saturated, search, solver, transpose,
    units, unpack,
)


def radical(n, algebra):
    words = [pack(n,M) for M in algebra]
    flipped = [pack(n,transpose(n,M)) for M in algebra]
    pairing = (sum(((x&y).bit_count()&1)<<i for i,x in enumerate(words)) for y in flipped)
    return [unpack(n,apply(words,v)) for v in kernel(len(words),pairing)]


def split(k, algebra):
    """Split all common eigenspaces of the center, requiring a full basis."""
    spaces = [{}]
    for M in commutant(k,algebra):
        new = []
        for rows in spaces:
            for bit in (0,1):
                child = rows.copy()
                for j,v in enumerate(M):
                    insert(child,v^(bit<<j))
                if len(child)<k:
                    new.append(child)
        if len(new)>k:
            return None
        spaces = new
    blocks = [nullspace(p,k)[1] for p in spaces]
    if sum(map(len,blocks))!=k or solver(sum(blocks,[]))[1]:
        return None
    return blocks


def flag(n, algebra):
    """U(next) is the inverse image of U(now) under the whole radical."""
    J = radical(n,algebra)
    matrices = [transpose(n,M) for M in algebra]
    old = []
    layers = []
    while len(old)<n:
        perp = kernel(n,old)
        space = kernel(n,(apply(M,r) for M in J for r in perp))
        pivots = {}
        for x in old:
            insert(pivots,x)
        section = [x for x in space if insert(pivots,x) is not None]
        k = len(section)
        if not k or len(space)!=k+len(old):
            return None
        coord,_ = solver(old+section)
        action = {}
        for T in matrices:
            image = [coord(apply(T,x)) for x in section]
            if None in image:
                return None
            row = transpose(k,[y>>len(old) for y in image])
            insert(action,pack(k,row))
        pieces = split(k,[unpack(k,v) for v in action.values()])
        if pieces is None:
            return None
        layers.append([[apply(section,z) for z in block] for block in pieces])
        old.extend(section)
    return layers,len(J)


def prefix_rows(eqs,coordinates):
    """Eliminate once with later variables more significant than earlier ones."""
    coord,dependency = solver(coordinates)
    if dependency:
        return None
    substitute = {0:{0}}
    for x in units(len(coordinates)):
        substitute[x] = set(bits(coord(x)))
    rows = {}
    for f in eqs:
        g = set()
        for u in f:
            if u not in substitute:
                a,b = bits(u)
                substitute[u] = product(coord(a),coord(b))
            g ^= substitute[u]
        while g:
            p = max(g)
            if p not in rows:
                rows[p] = g
                break
            g ^= rows[p]
    return rows


def specialize(f,used,values):
    g = set()
    bad = ((1<<used)-1)^values
    for t in f:
        if not t&bad:
            g ^= {t>>used}
    return g


def choice(k,eqs):
    if not any(v.bit_count()==2 for f in eqs for v in f):
        result = restrict(k,[],eqs)
        return result[2](0) if result is not None else None
    if len(polar_space(k,eqs)) != k*(k-1)//2:
        return None
    answers,_ = search(k,2,eqs)
    return answers[0] if answers else None


def lift_blocks(eqs,blocks):
    coordinates = sum(blocks,[])
    rows = prefix_rows(eqs,coordinates)
    if rows is None or 0 in rows:
        return None
    used = values = 0
    for part in blocks:
        k = len(part)
        new = [specialize(f,used,values) for p,f in rows.items()
               if 1<<used <= p < 1<<(used+k)]
        z = choice(k,new)
        if z is None:
            return None
        values |= z<<used
        used += k
    return solver(transpose(used,coordinates))[0](values)


def decide(n,eqs):
    eqs = list(eqs)
    closure = saturated(n,eqs)
    if {0} in closure:
        return "impossible",None,{}
    affine = [f for f in closure if all(t.bit_count()<=1 for t in f)]
    view = restrict(n,closure,affine)
    if view is None:
        return "impossible",None,{}
    m,rows,undo = view
    log = dict(remaining=m)
    if rows:
        algebra = preserving(m,polar_space(m,rows))
        result = flag(m,algebra)
        if result is None:
            return "outside",None,log
        layers,size = result
        log.update(dimension=len(algebra),radical=size,
                   layers=[list(map(len,layer)) for layer in layers])
        z = lift_blocks(rows,sum(layers,[]))
        if z is None:
            return "outside",None,log
    else:
        z = 0
    word = undo(z)
    if any(evaluate(f,word) for f in eqs):
        return "outside",None,log
    return "verified",word,log


def read(rows):
    rows = tuple(rows)
    parsed = acquire(rows)
    if parsed is None:
        return "outside",None,{}
    n,eqs,expand,_,_ = parsed
    status,z,log = decide(n,eqs)
    if z is None:
        return status,None,log
    word = expand(z)
    if any(all(word[abs(i)]!=int(i>0) for i in row) for row in rows):
        return "outside",None,log
    return status,word,log
