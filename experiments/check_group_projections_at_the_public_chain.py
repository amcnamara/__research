"""Checks of projected parity before any multiplication tables are formed."""

from collections import Counter
from functools import reduce
from itertools import product
from operator import xor
from random import Random

from near_uniform_protected_syndromes_by_affine_sampling import Field
from projecting_active_public_chains_before_materializing_the_monomials import (
    Projection, direct_trial, draw, parity, parse, valid,
)


def clauses(vertices, pairs, tags):
    rows = []
    def block(scope,bad):
        assert len(scope) == 3
        rows.extend(tuple((1-2*((t>>i)&1))*x for i,x in enumerate(scope)) for t in bad)
    for u in range(vertices):
        block([i+1 for i,e in enumerate(pairs) if u in e], (0,3,5,6,7))
    for scope,bit in tags:
        block(scope,[x for x in range(8) if x.bit_count()%2 != bit])
    rng = Random(73)
    rng.shuffle(rows)
    return [tuple(reversed(row)) for row in rows]


def ladder(k, bit):
    pairs = [(i,i+k) for i in range(k)] + [
        (base+i, base+(i+1)%k) for base in (0,k) for i in range(k)]
    return clauses(2*k, pairs, [((1,2,3),bit)])


def tetra(bit):
    return clauses(4, [(0,1),(0,2),(1,2),(2,3),(1,3),(0,3)], [((1,2,3),bit)])


def all_words(rows):
    m = len(parse(rows)[1])
    return [x for x in range(1<<m) if valid(rows,x)]


def direct_chain(f, x, powers, origin, slope, xi, h, slots):
    coefficients = [0]*(max(powers)+1)
    for j,e in enumerate(powers):
        coefficients[e] = ((2*x+1) >> j) & 1
    p = [f.eval(coefficients,z) for z in range(f.q)]
    data = []
    for pt in f.sample(origin,slope,slots):
        live = all((p[pt[i]] & pt[i+1]).bit_count()%2 for i in range(0,len(pt)-1,2))
        data.append(p[pt[-1]] if live else 0)
    return (f.eval(data,xi) & h).bit_count()%2


def checks():
    rng = Random(31)
    yes, no = tetra(1), tetra(0)
    assert all_words(yes) == [9,18,36] and all_words(no) == []
    assert draw(no, rng.getrandbits).cell is None
    assert direct_trial(no,rng.getrandbits) is None
    n,edges,_ = parse(yes)
    assert parity(n,edges,(2,)) == {(1,)}
    assert parity(n,edges,(2,),doubled=False) == {(0,)}
    p = Projection(yes, [1,2,3,1,2,3])
    assert p.cell == (1,2)
    # A failed trial can have odd mass from three distinct choices.
    tied = Projection(yes, [1]*6)
    assert tied.cell == (1,2) and tied.direct() == 63 and not valid(yes,63)
    assert direct_trial(yes,lambda width: 0) is None
    print("lost odd label without doubling, tied invalid word", tied.direct())
    for section in range(4):
        f = Field(64)
        powers = [4*j+3 for j in range(7)] if section%2 else list(range(7))
        dimension = 3 if section<2 else 39
        ones = 0
        reads = 0
        for _ in range(50):
            origin,slope = [[rng.randrange(f.q) for _ in range(dimension)]
                            for _ in range(2)]
            xi,h = rng.randrange(f.q),rng.randrange(f.q)
            args = (powers,origin,slope,xi,h,4)
            observed = p.chain(f,*args)
            mixed = tied.chain(f,*args)
            actual = [direct_chain(f,x,*args) for x in (9,18,36)]
            assert observed == actual[0] and mixed == reduce(xor,actual)
            reads += 1
            ones += observed
        print("slot products, dimension, exponents, sampled ones",
              2*reads*4,dimension,powers[:2],ones)
    # Repeating the same mask at every front coordinate yields both signs
    # of the chain at order twenty, even when random positives are rare.
    f = Field(64)
    powers = [4*j+3 for j in range(7)]
    signs = Counter()
    for h in range(64):
        args = (powers, [2,h]*19+[1], [0]*39, 0, 1, 4)
        bit = p.chain(f,*args)
        assert bit == direct_chain(f,9,*args)
        signs[bit] += 1
    print("order twenty fixture", signs)
    assert signs == {0:32, 1:32}
    # Test literal isolated extraction after all chain-score checks.
    assert p.direct() == 9 and valid(yes,p.direct())
    for t in range(6):
        assert p.affine_product((1 << (t+1),)*20) == (9 >> t)&1
    results = Counter(direct_trial(yes,rng.getrandbits) for _ in range(80))
    assert all(x is None or valid(yes,x) for x in results)
    print("isolated or checked, outcomes", results)
    for k,bit in product((4,6),range(2)):
        data = ladder(k,bit)
        base = parse(data)[1]
        # Every pair of consecutive rungs can be replaced by its horizontal edges.
        for mask in range(1<<(k//2)):
            if (mask >> 1)&1 != bit:
                continue
            x = 0
            for i in range(0,k,2):
                x |= 3 << i if (mask >> (i//2))&1 else (1<<(k+i)) | (1<<(2*k+i))
            assert valid(data,x)
        output = direct_trial(data,rng.getrandbits)
        print("ladder", k,bit,len(base),output)
        assert output is None or valid(data,output)


if __name__ == "__main__":
    checks()
