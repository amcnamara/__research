"""A clause that can query the actual first root row in six ways.

The first test verifies the six conditional samplers and both real root bits.
The second tracks the unexposed terms of the proper masked grammar.  The
third checks the support and factorization of local demands.
"""
from collections import Counter
from itertools import product
from fractions import Fraction as Fr

from choosing_one_masked_site_on_the_genuine_power_address import (
    bake, bit, value, parity, valid, reprint,
)
from checking_one_masked_site_against_all_old_restrictions import old
from charging_an_affine_bucket_on_the_genuine_signed_pair import source_for


LOW = (1, 2, 4, 3, 5, 6)


def image(A, x):
    return sum(value(q,x) << j for j,q in enumerate(A))


def prescribe(u, q, b, c):
    """A uniform three-row draw conditioned on u*A=q, for uniform b,c."""
    p = (u & -u).bit_length() - 1
    rows = [b, c]
    rows.insert(p, 0)
    rows[p] = q
    for j in range(3):
        if j != p and u >> j & 1:
            rows[p] ^= rows[j]
    return tuple(rows)


def uses_old(A):
    """The old clause is x1 OR x2 OR x3. Test its row space, not a word."""
    return {image(A, i) for i in range(8)} == set(range(8)) and max(A) < 16


def signed_score(A, u, z):
    """z is the proposed first measured bit. The all-false old corner is 0."""
    return (-1)**(z ^ parity(u & image(A,0))) if uses_old(A) else 0


def projection():
    n = 4
    rows = range(2 << n)
    T = [x for x in range(1<<n) if x & 7]
    events = 0
    even = Counter()
    for A in product(rows,repeat=3):
        effect = {image(A,x) for x in range(1<<n)} - {image(A,x) for x in T}
        assert effect == ({image(A,0)} if uses_old(A) else set())
        if effect:
            events += 1
            for x in T:
                code = image(A,x) ^ image(A,0)
                even[x] += int(parity(code)==0)
                assert code and sum((-1)**parity(u & code) for u in LOW) == -2*(1-parity(code))
    assert events == 8 * 168 and set(even.values()) == {3*events//7}
    for u in LOW:
        actual = Counter()
        maps = set()
        physical = Counter()
        for q,b,c in product(rows,repeat=3):
            A = prescribe(u,q,b,c)
            maps.add(A)
            assert signed_score(A,u,0) + signed_score(A,u,1)==0
            if not uses_old(A):
                continue
            for x in T:
                z = value(q,x)
                assert parity(image(A,x)&u) == z
                actual[x] += signed_score(A,u,z)
                if x==9:
                    physical[q] += signed_score(A,u,z)
        assert len(maps) == len(rows)**3
        assert set(actual.values()) == {-8*24}
        assert Fr(actual[9],len(maps)) == -Fr(3,512)
        for q,b in ((6,1),(12,0)):
            # These actual measured bits at 9a9e5a73d hit opposite signs.
            z = source_for(q,b,9)[2] & 1
            assert Fr(physical[q],len(rows)**2) == (-1)**z * Fr(3,32)
    print("conditional maps per term, real-use draws, even uses, gap", len(maps),
          events, even[9], Fr(actual[9],len(maps)))


def clause_signs(G, y):
    return [sum(bit(y,l)<<i for i,l in enumerate(c)) for c in G]


def residual():
    F = old()
    n, x = 4, 9
    # Formal names of the OR outputs remain independent in the affine part.
    m = len(F)
    for seed in ((6,13,27),(12,13,27),(3,11,10)):
        N,G = reprint(n,F,seed)
        classes = set()
        residual_names = sorted({abs(l) for c in G[:8*m] for l in c})
        for v in range(1<<n):
            w = bake(n,F,seed,v)
            for changed in range(1<<m):
                y = w ^ (changed << (3+n))
                assert valid(G[8*m:],y)
                classes.add(tuple(bit(y,i) for i in residual_names))
        assert len(classes)==1<<(n+m)
        a = clause_signs(G[:8*m], bake(n,F,seed,x))
        assert not any(c in (0,7) for c in a)
        assert sum(1-parity(v) for v in a)==4*m
        # Odd count cannot hold on both clauses of a complementary pair.
        assert all(a[i] ^ a[i+1] == 7 for i in range(0,len(a),2))
        moments = Counter()
        # Fix the nonconstant coefficients; flip the three offsets separately.
        for u in range(8):
            rows = tuple(r^(u>>i&1) for i,r in enumerate(seed))
            _, H = reprint(n,F,rows)
            assert H[:8*m]==G[:8*m]
            for i,code in enumerate(clause_signs(H[:8*m],bake(n,F,rows,x))):
                for term in LOW:
                    moments[i,term] += (-1)**parity(code & term)
        for i in range(8*m):
            assert all(not moments[i,t] for t in LOW[:3])
            assert sorted(moments[i,t] for t in LOW[3:]) == [-8,-8,8]
        print("masked", N,len(G), "even",4*m,"residual classes", len(classes))


def count_rank(function, bits):
    a = list(function)
    for j in range(bits):
        for i in range(1<<bits):
            if i >> j & 1:
                a[i] ^= a[i^(1<<j)]
    return max((i.bit_count() for i,b in enumerate(a) if b),default=-1)


def owner():
    # All functions on 4 bits. A single owner is a proper clause.
    n = 4
    cube = range(1<<n)
    legal = [x for x in cube if x & 7]
    minima = [17]*5
    for values in range(1,1<<len(cube)):
        t = [(values>>x)&1 for x in cube]
        d = count_rank(t,n)
        support = sum(t[x] for x in legal)
        minima[d] = min(minima[d],support)
        if support==0:
            assert d>=3
            free = [t[0], t[8]]
            assert count_rank(free,1)+3 == d
            assert all(t[x]==free[x>>3]*(not(x&7)) for x in cube)
    assert minima == [14,6,2,0,0]
    print("minimum active support on owner by degree", minima)
    # Tied-pair branch with known opposite equation. If the signed pair
    # agrees, two bits do not both vanish, so three terms suffice.
    assert all(sum((-1)**parity(code&term) for term in (1,2,3))==-1
               for code in (1,2,3))


if __name__ == "__main__":
    projection()
    residual()
    owner()
