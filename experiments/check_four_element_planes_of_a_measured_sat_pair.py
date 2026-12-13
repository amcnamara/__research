"""The local five-plane identity and a spurious two-plane Pfaffian coefficient."""
from collections import Counter
from itertools import combinations, product

from check_centroid_factors_of_refactored_sat_joins import Print, legal
from linear_couplings_of_hidden_quadratic_sat_factors import CoupledJoin
from semilinear_shift_grouping import independent, linear
from terminal_pfaffian_minors import mul, pfaffian


def g(site, state):
    a, b = state & 3, state >> 2
    return (mul(a,b) | (a << 2)) if site == 0 else ((mul(a,b) << 2) | ((a & 1) << 4))


def line(slope, offset):
    if slope == 4:
        return tuple(offset | (x << 2) for x in range(4))
    return tuple(x | ((offset ^ mul(slope,x)) << 2) for x in range(4))


def derivatives(site, plane):
    c, d, e, f = (g(site, z) for z in plane)
    assert c ^ d ^ e == f
    return (c ^ d, c ^ e)


def pf_sum(planes, constant):
    """Pfaffian for the determinant term with one mandatory offset column."""
    matrix = [[0]*6 for _ in range(6)]
    for u,v in [*planes, (constant,32)]:
        for i,j in combinations(range(6),2):
            matrix[i][j] ^= ((u>>i & v>>j) ^ (v>>i & u>>j)) & 1
            matrix[j][i] = matrix[i][j]
    return pfaffian(matrix)(63)


def parity_terms(a,b,target):
    cols = a+b
    answers = sum(linear(cols, t) == target for t in range(16))
    det = int(len(independent([*cols, target ^ 31])) == 5)
    assert det == pf_sum((a,b), target ^ 31)
    repeated = sum(len(independent([*cols[:k],*cols[k+1:],1<<i,1<<j])) == 5
                   for k,d in enumerate(cols) for i,j in combinations(range(5),2)
                   if (d>>i) & (d>>j) & 1)
    assert answers % 2 == det ^ (repeated % 2)
    return answers,det,repeated


def check_boxes():
    planes = [line(s,o) for s,o in product(range(5),range(4))]
    assert len({frozenset(p) for p in planes}) == 20
    for site in range(2):
        for z in range(16):
            ds = [derivatives(site,p) for p in planes if z in p]
            assert len(ds) == 5
            for i,j in combinations(range(5),2):
                total = sum(((a>>i & b>>j) ^ (b>>i & a>>j)) & 1 for a,b in ds)
                assert total%2 == int((i,j)==(2*site,2*site+1))
    nonzero = {(s,o):set(line(s,o)) for s,o in product(range(5),range(1,4))}
    assert all(any(len(p.intersection(line(t,0))) == 1 for t in range(5))
               for p in nonzero.values())
    census = Counter()
    for pin in range(2):
        target = 4 | (pin<<4)
        for p,q in product(planes,repeat=2):
            local = target ^ g(0,p[0]) ^ g(1,q[0])
            a,b = derivatives(0,p),derivatives(1,q)
            number,det,repeats = parity_terms(a,b,local)
            assert number == sum(g(0,x)^g(1,y)==target for x,y in product(p,q))
            census[pin,number]+=1
    print("32 slope identities, 800 translated boxes, (pin,multiplicity)",sorted(census.items()))


def counterexample():
    planes = [derivatives(i,line(s,0)) for i,s in ((0,1),(0,2),(1,1))]
    assert planes == [(5,11),(6,9),(20,12)]
    for pin in range(2):
        rhs = 4 | (pin << 4)
        terms = [parity_terms(planes[i],planes[j],rhs) for i,j in combinations(range(3),2)]
        assert terms == [(1-pin,1-pin,0),(pin,1-pin,5),(pin,pin,4)]
        pf = pf_sum(planes,rhs ^ 31)
        assert pf == sum(d for _,d,_ in terms)%2
        proper = sum(n for n,_,_ in terms[1:])%2
        unrestricted = pf ^ (sum(k for _,_,k in terms[1:])%2)
        print("pin",pin,"(size,det,repeat)",terms,"pf",pf,
              "legal parity",proper,"attempted parity",unrestricted)
        assert proper == 0 and unrestricted == 1-pin
        # Zeroing the second site's only coefficient should kill every legal monomial.
        assert pf_sum(planes[:2],rhs ^ 31)==1-pin


def signed_frames():
    p = Print(range(1,9))
    p.begin()
    for base in (1,5):
        a,b,c,d = base,base+1,base+2,base+3
        e,f,h,j = p.mul(a,c),p.mul(b,d),p.mul(a,d),p.mul(b,c)
        p.parity([e,f]+([1] if base==5 else []),int(base==5))
        p.parity([h,j,f]+([2] if base==5 else []))
    read = CoupledJoin(tuple(range(1,9)),p.blocks)
    assert read.ranks == (2,2)
    fibers = Counter()
    for k in range(read.count()):
        w = read.unrank(k)
        assert legal(p.blocks[0], w)
        x,y,u,v = [w[i]+2*w[i+1] for i in range(1,9,2)]
        assert mul(x,y)==0 and x ^ mul(u,v)==1
        fibers[w[5], int(y in (x,mul(2,x)) and v==u)]+=1
    print("actual signed triples",len(p.blocks[0]),"width",read.width,
          "(pin,in selected union)",sorted(fibers.items()))
    assert fibers[1,1]==1 and fibers[0,1]==0
    assert sum(fibers.values())==sum(g(0,x)^g(1,y) in (4,20)
                                     for x,y in product(range(16),repeat=2))


if __name__ == "__main__":
    check_boxes()
    counterexample()
    signed_frames()
