"""Apply the joint Pfaffian consequences, with a fixed number of filters."""

from a_minimum_list_for_later_public_quadratic_conditions import (
    acquire, conjunction, evaluate, filtered)
from separating_one_mixed_quadratic_by_polar_minors import pfaffian
from semilinear_shift_grouping import solver


def decompose(n,rows,count):
    """count is a fixed upper bound on the number of exceptional conditions."""
    masks = pfaffian(n,rows)
    if not 1<=len(masks)<=count:
        return None
    def combination(z):
        g = set()
        while z:
            i = z.bit_length()-1
            g ^= rows[i]
            z ^= 1<<i
        return g
    columns = [sum(((a>>i)&1)<<j for j,a in enumerate(masks)) for i in range(len(rows))]
    solve,relations = solver(columns)
    base = [combination(t) for t in relations]
    extra = [combination(solve(1<<i)) for i in range(len(masks))]
    return base,extra,masks


def read(rows,count):
    rows = tuple(rows)
    parsed = acquire(rows)
    if parsed is None:
        return None,None
    n,eqs,expand,_,_ = parsed
    info = decompose(n,eqs,count)
    if info is None:
        return None,None
    base,extra,masks = info
    z,trace = filtered(n,base,conjunction(extra))
    if z is None or any(evaluate(f,z) for f in eqs):
        return None,(masks,trace)
    word = expand(z)
    if any(all(word[abs(i)]!=int(i>0) for i in row) for row in rows):
        return None,(masks,trace)
    return word,(masks,trace)

from a_minimum_list_for_later_public_quadratic_conditions import withhold
from checking_the_mixed_pfaffian_filter_on_signed_rows import binary_system, printed


def scrambled(seed,yes):
    def corner(i,j):
        return binary_system(8,[(-i,-j)],seed)[0]
    T = binary_system(8,[(-i,-j) for i in range(1,5) for j in range(5,9)],seed)
    a = corner(1,2)^corner(3,4)^{0}
    b = corner(5,6)^corner(7,8)^(set() if yes else {0})
    total = set()
    for f in T:
        total ^= f
    return [a^total,b^total]+[f^(a if i%2==0 else b) for i,f in enumerate(T)]


def test(compare):
    from reading_switch_witnesses_at_the_actual_public_address_rows import (
        Field, Selector, probe)
    for yes in (True,False):
        rows = printed(8,scrambled(37,yes),0)
        n,eqs,expand,_,_ = acquire(rows)
        assert n==8 and len(eqs)==18
        assert not decompose(n,eqs,1)
        words = [z for z in range(1<<n) if all(not evaluate(f,z) for f in eqs)]
        assert len(words)==(6 if yes else 0)
        word,(masks,log) = read(rows,2)
        assert len(masks)==2 and masks[0]|masks[1]==(1<<len(eqs))-1
        assert (word is not None)==yes
        print("rows, two masks, true count, log",len(rows),masks,len(words),log,flush=True)
        if yes:
            assert word in [expand(z) for z in words]
            probe(Field(1<<38),Selector(word,rows,1))
        if compare:
            z,j,_ = withhold(n,eqs,2)
            assert z is None and j is None
            print("all 172 indexed omissions declined",flush=True)


if __name__=="__main__":
    import argparse
    p = argparse.ArgumentParser()
    p.add_argument("--compare",action="store_true",help="also run every indexed omission")
    test(p.parse_args().compare)
