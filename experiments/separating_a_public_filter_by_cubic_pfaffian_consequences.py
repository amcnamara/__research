"""One fully mixed filter, using degree three in the row coefficients."""

from itertools import combinations

from checking_the_mixed_pfaffian_filter_on_signed_rows import (
    Field, Selector, acquire, binary_system, evaluate, filtered, indexbits,
    mixed, multiply, pfaffian, printed, probe, units, unknown)
from pinning_maximal_classes_of_affinely_hidden_binary_clauses import (
    decide, saturated)


def equations(n,eqs):
    """One Boolean polynomial in the row selectors per nonzero Pfaffian."""
    m = len(eqs)
    p = {(i,j):sum(1<<h for h,f in enumerate(eqs) if (1<<i)|(1<<j) in f)
         for i,j in combinations(range(n),2)}
    terms = units(m)+[(1<<i)|(1<<j) for j in range(m) for i in range(j)]
    for i,j,k,l in combinations(range(n),4):
        value = (multiply(p[i,j],p[k,l],m) ^ multiply(p[i,k],p[j,l],m) ^
                 multiply(p[i,l],p[j,k],m))
        if value:
            yield {terms[i] for i in indexbits(value)}


def masks(n,eqs):
    r = saturated(len(eqs),list(equations(n,eqs)))
    return [sum(f) for f in r if all(x.bit_count()==1 for x in f)]


def split(n,eqs):
    """Return the recovered quadratic base, one filter, and its linear mask."""
    eqs = tuple(map(frozenset,eqs))
    if any(x<0 or x.bit_length()>n or x.bit_count()>2 for f in eqs for x in f):
        raise ValueError("expected Boolean quadratics")
    found = masks(n,eqs)
    if len(found)!=1:
        return None
    b, = found
    j = b.bit_length()-1
    base = [f^eqs[j] if b>>i&1 else f for i,f in enumerate(eqs) if i!=j]
    return base,eqs[j],b


def recover(rows):
    """A returned assignment is checked. Failure can mean missing coverage."""
    rows = tuple(rows)
    data = acquire(rows)
    if data is None:
        return None,None
    n,eqs,expand,_,_ = data
    result = split(n,eqs)
    if result is None:
        return None,None
    base,q,b = result
    z,_ = filtered(n,base,q)
    if z is None:
        return None,b
    word = expand(z)
    if not all(any(word[abs(i)]==int(i>0) for i in c) for c in rows):
        raise ArithmeticError("failed source verification")
    return word,b


def five(negative=False):
    edges = [(-1,-2),(-1,-3),(-2,-4),(-3,-5)]
    extra = [(-1,-4),(-1,-5),(-2,-3)]
    q = {1,2,8}
    if negative:
        edges = [(-4,2),(-2,1),(-1,3),(-3,5)]
        extra = [(-4,1),(-1,5),(-2,3)]
        q = {0}
    for e in extra:
        q ^= binary_system(5,[e],0)[0]
    return mixed(binary_system(5,edges,0),q)


def check_signed():
    field = Field(1<<38)
    for seed in range(8):
        rows = printed(5,five(),seed)
        n,eqs,_,_,free = acquire(rows)
        assert (len(rows),n,len(eqs),free)==(131,5,5,0)
        assert not pfaffian(n,eqs)
        assert decide(n,eqs)[0]=="outside"
        assert unknown(n,eqs)[0] is None
        hits = [z for z in range(32) if all(not evaluate(f,z) for f in eqs)]
        assert len(hits)==9
        word,b = recover(rows)
        assert word is not None and b==31
        if seed<2:
            probe(field,Selector(word,rows,seed))
    rows = printed(5,five(True),0)
    n,eqs,_,_,free = acquire(rows)
    assert (len(rows),n,free)==(155,5,0)
    assert not pfaffian(n,eqs) and recover(rows)==(None,31)
    assert all(any(evaluate(f,z) for f in eqs) for z in range(32))
    print("signed 8 x 131, 9 hits, both probes, 155 with 0 hits")


def check_polar():
    cross = [{5},{6},{9},{10}]
    assert split(4,mixed(cross,{3,12})) is None
    # Copying the extra on a disjoint block immediately gives z^2=z.
    T = [{i} for i in (3,5,10,20)]
    assert pfaffian(10,T+[{i<<5 for i in g} for g in T]+[
        {9,17,6,9<<5,17<<5,6<<5}])==[256]
    # Attach leaves instead. The new Pfaffians vanish with the new variables.
    for k in (0,2,6,12):
        base = T+[{1|(1<<j)} for j in range(5,5+k)]
        eqs = mixed(base,{9,17,6})
        assert not pfaffian(5+k,eqs)
        lifted,f,b = split(5+k,eqs)
        assert b==(1<<(5+k))-1
        z,_ = filtered(5+k,lifted,f)
        assert z is not None and all(not evaluate(g,z) for g in eqs)
        print("vertices, equations, mask, hit",5+k,len(eqs),b,z)
    # Dependencies need not be removed before degree-three elimination.
    assert masks(5,five()+[five()[0],five()[0]^five()[1],set()])==[63]


if __name__=="__main__":
    check_polar()
    check_signed()
