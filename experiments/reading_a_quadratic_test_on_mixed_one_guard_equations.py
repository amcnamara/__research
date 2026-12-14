"""Read a hidden one-guard DAG under an affine input map and any output basis.

Rows vanish. After separation the readout supplied to choose() is wanted one.
The coefficient test exposes the readout when its coset contains no product of
two affine bits. A refusal gives no negative answer on arbitrary inputs.
"""
from itertools import combinations

from closed_public_products_below_the_last_degree import indexbits,insert
from choosing_an_affine_retraction_of_mixed_public_equations import (
    acquire,degree,differ,product_term,terms)
from recovering_public_patterns_for_hidden_trigger_products import basis,kernel
from finding_a_public_retraction_from_an_enlarged_space_of_forms import (
    atoms,bits,candidates,extensions,restrict,solver,units)
from transporting_readouts_under_public_affine_retractions import choose
from repairing_private_pairs_on_a_common_quadratic_space import add,values
from separating_one_mixed_quadratic_by_polar_minors import multiply,split


def through(n,R,Q,A,a,b):
    # Seek x=a+v on b's Q-label and v in T.
    pins = [set(bits(p))^({0} if (p&anchor).bit_count()%2 else set())
            for rows,anchor in ((A,a),(Q,b)) for p in rows]
    data = restrict(n,[],pins)
    if data is not None:
        k,_,lift = data
        offset = values(R,lift(0))
        solver_,_ = solver([values(R,lift(x))^offset for x in units(k)])
        t = solver_(offset^values(R,a))
        if t is not None:
            return lift(t)^a


def propose(n,R):
    yield from candidates(n,R)
    for Q,A in extensions(n,R):
        for (_,a),(_,b) in combinations(atoms(n,R,Q),2):
            v = through(n,R,Q,A,a,b)
            if v:
                yield v


def selector_space(n,F,*,early=False,cap=4):
    """Detect a hidden hyperplane using B(s,t) f(x) f(x+s) in coefficient PC.

    A list of at most cubic initial rows suffices. After echelon insertion
    multiply each row of degree below the cap by each selector variable.
    """
    m = len(F)
    small = terms(n,3)
    if cap<3:
        raise ValueError('selector rows require degree three')
    cols = terms(m,cap)
    pos = {w:i for i,w in enumerate(cols)}
    lower = len(terms(m,cap-1))
    shift = [[1<<pos[t|a] for t in cols[:lower]] for a in units(m)]
    def product(X,z):
        p = 0
        for j in indexbits(X):
            p ^= shift[z][j]
        return p
    def emit():
        # multiply() indexes pairs by their larger index, then the smaller.
        old = units(m)+[(1<<j)|(1<<i) for j in range(m) for i in range(j)]
        base = values(F,0)
        for s in small[1:]:
            bs = values(F,s)^base
            D = basis(bs^values(F,t)^values(F,t^s) for t in units(n))
            if not D:
                continue
            pairs = basis(multiply(values(F,x),values(F,x^s),m) for x in small)
            for u in pairs:
                X = sum(1<<pos[old[j]] for j in indexbits(u))
                multiplies = [product(X,j) for j in range(m)]
                for a in D:
                    row = 0
                    for j in indexbits(a):
                        row ^= multiplies[j]
                    if row:
                        yield row
    def extend(span,initial):
        for eq in initial:
            todo = [eq]
            while todo:
                j = insert(span,todo.pop())
                if j is None or j>=lower:
                    continue
                if j==0 or (early and j<=m):
                    return span
                todo.extend(product(span[j],t) for t in range(m))
        return span
    return extend({},emit()),extend


def coefficient_mask(n,F):
    m = len(F)
    span,_ = selector_space(n,F,early=True)
    return next((a>>1 for j,a in span.items() if j<=m),None)


def factors(n,f):
    if degree(f)<=1:
        return f,{0}
    D = next(r for x in units(n) if degree(r:=differ(f,x))==1)
    t = min(D-{0})
    E = differ(f,t)
    out = set()
    for x in E:
        out ^= product_term(D,x)
    if f==out:
        return D,E


def product_finder(n,F,*,cap=4):
    """Under the triangular promise find an actual product on any affine slice.

    Pins are pairs (coefficient mask, required parity). The zero product and
    affine functions are products. Use a pin to exclude zero when necessary.
    """
    full,extend = selector_space(n,F,cap=cap)
    def find(pins=()):
        span = extend(full.copy(),((mask<<1)|bit for mask,bit in pins))
        if 0 in span:
            return None
        u = 0
        for j in range(len(F)):
            zero = extend(span.copy(),[2<<j])
            if 0 not in zero:
                span = zero
                continue
            span = extend(span,[(2<<j)|1])
            if 0 in span:
                return None
            u |= 1<<j
        pair = factors(n,add(F,u))
        if pair is not None:
            return u,pair
    return find


def product_basis(n,F,*,cap=4):
    """A basis in row-selector coordinates, with checked affine factors."""
    find = product_finder(n,F,cap=cap)
    out = []
    for _ in range(len(F)):
        for normal in kernel(len(F),[c for c,_ in out]):
            hit = find([(normal,1)])
            if hit is not None:
                out.append(hit)
                break
        else:
            break
    return out


def separate(n,F):
    quick = split(n,F)
    if quick is not None:
        return (*quick,"polar")
    mask = coefficient_mask(n,F)
    if mask is None:
        return
    j = mask.bit_length()-1
    f = F[j]
    T = [a^f if (mask>>i)&1 else a for i,a in enumerate(F) if i!=j]
    return T,f,mask,"support"


def solve(n,F):
    F = tuple(map(frozenset,F))
    data = separate(n,F)
    if data is None:
        return "outside",None,None,[]
    T,f,mask,method = data
    status,x,trace = choose(n,T,f^{0},propose)
    if x is not None:
        assert not values(F,x)
    return status,x,(mask,method),trace


def read(rows):
    rows = tuple(map(tuple,rows))
    if any(len(c)!=3 or 0 in c or len(set(map(abs,c)))!=3 for c in rows):
        return "outside",None,None,[]
    parsed = acquire(rows)
    if parsed is None:
        return "outside",None,None,[]
    n,F,expand,_,_ = parsed
    status,x,log,trace = solve(n,F)
    if x is None:
        return status,None,log,trace
    word = expand(x)
    assert set(word)=={abs(l) for c in rows for l in c}
    assert all(any(word[abs(l)]==int(l>0) for l in c) for c in rows)
    return status,word,log,trace
