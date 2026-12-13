"""A pure affine condition has zero Pfaffians. Recover its mixing by syzygies."""

from itertools import combinations

from closed_public_products_below_the_last_degree import (
    apply, indexbits, insert, normal)
from filtering_a_hidden_binary_system_by_one_more_quadratic import filtered
from pinning_maximal_classes_of_affinely_hidden_binary_clauses import units
from semilinear_shift_grouping import solver
from surviving_public_selector_monomials import product_term


def affine_split(n,eqs):
    """Assume a saturated base without affine rows plus one affine condition.

    A unique solution of the linear syzygy equations is required. A None
    result can mean either a rank mismatch or an inconclusive test.
    """
    lim = 1+n+n*(n-1)//2
    terms = [sum(z) for k in range(4) for z in combinations(units(n),k)]
    pos = {z:i for i,z in enumerate(terms)}
    def pack(f):
        return sum(1<<pos[z] for z in f)
    def unpack(x):
        return {terms[i] for i in indexbits(x)}

    span = {}
    rows = []
    for eq in eqs:
        f = set(eq)
        if any(x<0 or x.bit_count()>2 or x.bit_length()>n for x in f):
            raise ValueError("quadratic rows required")
        if insert(span,pack(f)) is not None:
            rows.append(f)
    m = len(rows)
    _,free = solver([pack(f)>>(n+1) for f in rows])
    if len(free)!=1:
        return None
    k, = free
    q = unpack(apply(list(map(pack,rows)),k))
    if not q:
        return None
    # All combinations of variable multiples whose cubic terms cancel.
    products = [pack(product_term(f,x)) for f in rows for x in units(n)]
    _,syzygies = solver([z>>lim for z in products])
    remainders = [normal(span,pack(product_term(q,x))) for x in units(n)]
    # First equation: the functional on rows takes value one on q.
    columns = [(k>>i)&1 for i in range(m)]
    rhs = 1
    for s in syzygies:
        target = normal(span,apply(products,s))
        rhs = (rhs<<lim)|target
        coeff = [0]*m
        for j in indexbits(s):
            i,h = divmod(j,n)
            coeff[i] ^= remainders[h]
        columns = [(a<<lim)|b for a,b in zip(columns,coeff,strict=True)]
    solve,free = solver(columns)
    mask = solve(rhs)
    if not mask or free:
        return None
    base = [f^q if mask>>i&1 else f for i,f in enumerate(rows)]
    return base,q,mask


def test():
    from checking_the_mixed_pfaffian_filter_on_signed_rows import (
        acquire, binary_system, evaluate, mixed, pfaffian, printed, unknown)
    for k in (2,4,6):
        n = 2*k
        T = [{(1<<i)|(1<<j)} for i in range(k) for j in range(k,n)]
        for q in (set(units(n)),{0}):
            rows = mixed(T,q)
            assert not pfaffian(n,rows)
            base,affine,mask = affine_split(n,rows)
            assert mask==(1<<len(rows))-1 and affine==q
            z,_ = filtered(n,base,affine)
            assert (z is None)==(q=={0})
            print("affine, sides, mask, solution",sorted(q),k,mask,z)
    # Either edge lift agrees on the slice x0=0. Each defines a saturated
    # one-edge system on its own. The original subspace cannot be identified.
    assert affine_split(2,[{3},{1}]) is None
    assert affine_split(2,[{1,3},{1}]) is None
    for seed in (0,1):
        T = binary_system(8,[(-i,-j) for i in range(1,5) for j in range(5,9)],37)
        rows = printed(8,mixed(T,set(units(8))),seed)
        n,eqs,expand,_,_ = acquire(rows)
        assert not pfaffian(n,eqs)
        base,q,mask = affine_split(n,eqs)
        assert mask==131071 and all(x.bit_count()<=1 for x in q)
        z,_ = filtered(n,base,q)
        assert z is not None and all(not evaluate(f,z) for f in eqs)
        word = expand(z)
        assert all(any(word[abs(i)]==int(i>0) for i in c) for c in rows)
        direct = unknown(n,eqs)[0]
        assert direct is not None
        print("affine signed, mask, unknown, decomposed",len(rows),mask,direct,z)


if __name__=="__main__":
    test()
