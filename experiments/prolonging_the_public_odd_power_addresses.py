"""Independent checks of the transient dimensions for the odd-power source.

1. Binary evaluations, every valid quadratic dependence and linear algebra.
2. Characteristic-two exponents on cyclic intervals, rewriting two letters
   at a time. Multiplication by 1 is the added homogenising letter.
"""
from itertools import combinations, combinations_with_replacement
from math import comb
from random import Random

from obtaining_a_cut_by_prolonging_the_completed_address_constraints import (
    prolong,
)
from prolonging_quadratic_tests_on_the_public_address import insert
from choosing_after_projection_on_the_legal_public_fibres import free_directions
from colouring_hidden_rank_one_monomials_before_the_first_border import (
    change,
)


def multiple(x,y,mod):
    z = 0
    while y:
        if y&1:
            z ^= x
        x <<= 1
        if x>=1<<(mod.bit_length()-1):
            x ^= mod
        y >>= 1
    return z


def powers(b,w):
    """Use a verified primitive polynomial. The exponent calculation does
    not require that any particular number be primitive."""
    for modulus in range((1<<b)|1,2<<b,2):
        seen = {1}
        e = multiple(1,2,modulus)
        while e not in seen:
            seen.add(e)
            e = multiple(e,2,modulus)
        if e==1 and len(seen)==(1<<b)-1:
            break
    else:
        raise ValueError
    values = []
    for z in range(1<<b):
        p = z
        row = 0
        for i in range(1<<(w-1)):
            row |= p << (i*b)
            p = multiple(multiple(p,z,modulus),z,modulus)
        values.append(row)
    return values


def constraints(n,X):
    """Compute all affine and quadratic dependencies at once."""
    before = {}
    output = []
    columns = [(1<<len(X))-1]+[sum(((z>>i)&1)<<j for j,z in enumerate(X)) for i in range(n)]
    for i,j in combinations_with_replacement(range(n+1),2):
        if i==j and i:
            continue
        y = columns[i]&columns[j]
        mask = {(i,j)}
        while y:
            p = y.bit_length()-1
            if p not in before:
                before[p] = y,mask
                break
            u,V = before[p]
            y ^= u
            mask ^= V
        if not y:
            output.append(tuple(sorted(mask)))
    return output


def power_sum(b,x,y):
    """Keep the positive representative, even at multiples of 2^b−1."""
    return 1+(x+y-1)%((1<<b)-1) if x+y else 0


def alphabet(b,w):
    return sorted({0}|{1+((v<<i)-1)%((1<<b)-1)
                       for i in range(b) for v in range(1,1<<w,2)})


def components(b,w):
    """Merge homogeneous products by the last two letters before proceeding.
    A degree t product is already a degree t−1 class and a final letter.
    """
    letters = alphabet(b,w)
    d = len(letters)
    assert d==1+b*(1<<(w-1))
    representative = {}
    edges = []
    overlap = 0
    for i,j in combinations_with_replacement(range(d),2):
        x,y = letters[i],letters[j]
        z = power_sum(b,x,y)
        if x&y:
            overlap += 1
            assert z.bit_count()<x.bit_count()+y.bit_count()
            assert any(not u&v and u|v==z
                       for u in letters for v in [u^z] if v in letters)
        a,c = representative.setdefault(z,(i,j))
        if i!=a or j!=c:
            edges.append((a,c,i,j))
        if i!=j:
            edges.append((i,j,j,i))
    sizes = [1,d]
    images = [1,d]
    prev = [list(range(d))]
    val = letters
    while True:
        def find(j):
            while P[j]!=j:
                P[j] = P[P[j]]
                j = P[j]
            return j
        P = list(range(len(val)*d))
        for row in prev:
            for a,c,i,j in edges:
                x,y = find(row[a]*d+c),find(row[i]*d+j)
                if x!=y:
                    P[x] = y
        table = {}
        nextval = []
        following = []
        for i,x in enumerate(val):
            out = []
            for j,y in enumerate(letters):
                code = table.setdefault(find(i*d+j),len(table))
                z = power_sum(b,x,y)
                if code==len(nextval):
                    nextval.append(z)
                assert z==nextval[code]
                out.append(code)
            following.append(out)
        prev,val = following,nextval
        sizes.append(len(val))
        images.append(len(set(val)))
        assert len(val)<=d*(1<<b)
        if len({row[0] for row in prev})==len(val):
            assert images[-1]==1<<b
            return sizes,images,overlap


def compare(b,w):
    rng = Random(b*100+w)
    d = b<<(w-1)
    sizes,images,n = components(b,w)
    print("windows",b,w,d,sizes,images,n,flush=True)
    if b>=9:
        return
    X = powers(b,w)
    R = constraints(d,X)
    assert len(R)==1+d+comb(d,2)-images[2]
    assert not free_directions(d,R)
    if b<=6:
        rows = [1<<j for j in range(d)]
        for _ in range(d*d):
            i,j = rng.sample(range(d),2)
            rows[i] ^= rows[j]
        rebuilt = change(rows,rng.getrandbits(d),X)
        rels = constraints(d,rebuilt)
        assert not free_directions(d,rels)
        cost,Y = prolong(d,rels,(1+d)<<b)
        assert Y==rebuilt and cost==sizes
        print("linear",len(rels),cost,len(Y),flush=True)
    T = 1<<w
    if comb(len(X),T)<=200000:
        count = 0
        for L in combinations(X,T):
            pivots = {}
            for y in L:
                insert(pivots,1|(y<<1))
            assert len(pivots)==T
            count += 1
        print("full rank",T,count,flush=True)


if __name__=="__main__":
    for b,w in [(3,2),(4,2),(5,2),(6,2),(6,3),(7,3),(8,3),(9,3),(10,3)]:
        compare(b,w)
