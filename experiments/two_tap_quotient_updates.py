"""Original CE two-tap mutations, ordinary correction identities and exact clock tails."""

from itertools import product
from random import Random

from cyclic_euler_norms import compile_cyclic, gcdbin
from cyclic_quotient_descent import binpow, divide, mul
from packing_replication_semigroups import basis


def sat_count(n, clauses):
    return sum(all(any(bool(w & (1 << (abs(v)-1))) == (v > 0) for v in clause)
                   for clause in clauses) for w in range(1 << n))


def siblings(n, clauses, easy_pins, hard_pins):
    easy = clauses+easy_pins
    hard = clauses+hard_pins
    f, ell, degree, scale = compile_cyclic(n, easy)
    g, length, d2, scale2 = compile_cyclic(n, hard)
    assert (ell, degree, scale) == (length, d2, scale2)
    changed = f ^ g
    assert changed.bit_count() == 2
    low = (changed & -changed).bit_length()-1
    high = changed.bit_length()-1
    exponent = high-low
    assert ell % exponent == 0 and low == (n+len(clauses))*exponent
    b = (1 << ell) | 1
    assert gcdbin(f,b) == 1 and not sat_count(n,easy)
    assert gcdbin(g,b).bit_length()-1 == scale*sat_count(n,hard)
    return f,g,b,ell,degree,exponent,low


def wrapped_sources():
    cases = 0
    for source in ([], [()], [(1,)], [(-1,)], [(1,),(-1,)], [(1,-1)]):
        fixed = source + [(-2,3),(2,-3),(-2,1),(-2,-1)]
        siblings(3,fixed,[(2,),(3,)],[(-2,),(-3,)])
        assert sat_count(3,fixed+[(-2,),(-3,)]) == sat_count(1,source)
        cases += 1
    return cases


def fermat_values():
    cases = 0
    rng = Random(8726)
    for degree in range(1,7):
        m = (1 << degree)-1
        for _ in range(8):
            f,delta = rng.randrange(1,64),rng.randrange(1,64)
            p = 0
            power = 1
            for _ in range(m):
                p = mul(p, f) ^ power
                power = mul(power,delta)
            assert mul(f^delta,p) == binpow(f,m,1,mul) ^ binpow(delta,m,1,mul)
            assert mul(delta,p) == binpow(f^delta,m,1,mul) ^ binpow(f,m,1,mul)
            cases += 1
    return cases


def ordinary_corrections():
    cases = []
    # Keep the CE tag degree small enough to compare full ordinary polynomials.
    for fixed,ep,hp in [([(-1,)],[(1,),(1,)],[(-1,),(-1,)]),
                        ([()],[(1,),(1,)],[(-1,),(-1,)]),
                        ([()], [(-1,),(-1,)],[(1,),(1,)])]:
        f,g,b,ell,d,step,low = siblings(1,fixed,ep,hp)
        q = (1<<d)-1
        qe,re = divide(1^binpow(f,q,1,mul),b)
        qh,rh = divide(1^binpow(g,q,1,mul),b)
        assert not re
        delta=f^g
        dp=(1 << step)|1
        E,rem=divide(b,dp)
        assert not rem
        p=0
        power=1
        for _ in range(q):
            p=mul(p,f)^power
            power=mul(power,delta)
        R,res=divide(p,E)
        assert bool(rh)==bool(res)
        T, tag_remainder=divide(1^binpow(delta,q,1,mul),E)
        assert not tag_remainder and mul(g,p)==mul(E,mul(dp,qe)^T)
        other, sparse_remainder=divide(mul(dp,qe)^T,g)
        assert bool(sparse_remainder)==bool(rh)
        if not rh:
            assert other==R
            assert qh==(qe^(R<<low))
            assert R==(((qh^qe)<<(ell-low))^mul(dp,p))
        cases.append((ell,d,not rh))
    return cases


def sums_upto(generators, limit):
    values = {0}
    for g in generators:
        for n in range(g,limit+1):
            if n-g in values:
                values.add(n)
    return values


def tail_controls():
    split_cases = 0
    for c in range(2,24):
        weights=basis(c)
        actual = {0}
        for t in range(1,4):
            slack={0}
            for w in weights:
                slack={x+y for x in slack for y in range(w*t+1)}
            for s in slack:
                # Reconstruct all three counts for each split site directly.
                left=s
                groups=[]
                for w in weights:
                    b=min(w*t,left)
                    groups += [(w*t-b,b,b)]
                    left-=b
                assert not left and sum(sum(z) for z in groups)==c*t+s
            actual.update(c*t+s for s in slack)
            split_cases += len(slack)
        assert actual=={0}|set(range(c,6*c+1))
    families=targets=0
    for coins in ([2,5],[4,7],[6,9],[7,8,11],[12,17,21]):
        original=sums_upto(coins,44)
        for k0 in range(1,45):
            c=2*k0+2
            limit=3*c
            # [c,2c] independently comes from one unit of the split patch.
            combined=sums_upto([2*g for g in coins]+list(range(c,2*c+1)),limit)
            assert max(set(range(limit+1))-combined)==c-1
            assert ((c-2 in combined)==(k0 in original))
            assert all((k&1)==0 for k in combined if k<c)
            families+=1
            targets+=limit+1
    return split_cases,families,targets


def shared_prefix():
    count = 0
    for source in ([], [()], [(1,)], [(-1,)], [(1,),(-1,)], [(1,-1)]):
        f, period, degree, scale = compile_cyclic(1, source+[(1,),(1,),(-1,),(-1,)])
        modulus = (1 << period) | 1
        assert gcdbin(f, modulus) == 1
        recovered = 0
        changes = []
        for literal in (-1, 1):
            g, new_period, new_degree, new_scale = compile_cyclic(1, source+[(literal,)]*4)
            assert (period, degree, scale) == (new_period, new_degree, new_scale)
            assert (f ^ g).bit_count() == 2
            recovered += (gcdbin(g, modulus).bit_length()-1)//scale
            changes.append(f ^ g)
            count += 1
        assert not (changes[0] & changes[1]) and recovered == sat_count(1, source)
    return count


if __name__=='__main__':
    print('fully compiled three-variable wrapper sibling pairs',wrapped_sources())
    print('fixed-prefix sibling updates',shared_prefix())
    print('formal Fermat divided differences',fermat_values())
    print('ordinary CE corrections (L, d, changed exact)',ordinary_corrections())
    print('split-slack reconstructions, conductor families, tested range',tail_controls())
