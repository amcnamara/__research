"""Exact coset intersections and the distinct-neighbor erasure budget for transverse XORs."""

from functools import lru_cache
from itertools import product
from random import Random


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


def subsets(mask):
    part = mask
    while part:
        yield part
        part = (part-1) & mask
    yield 0


def nonmaximum(domain):
    return domain ^ (1 << (domain.bit_length()-1))


def intersection_dimension(d, optional_d, e, optional_e):
    """Canonical directions vanish outside both nonmaximum supports.

    All forced coordinates in a given domain take the same bit. A connected
    block of forced coordinates has a free bit only when none is grounded.
    """
    k = nonmaximum(d) & nonmaximum(e)
    f,g = d ^ optional_d, e ^ optional_e
    assert f and g and optional_d & ~d == optional_e & ~e == 0
    groups = (f|g,) if f&g else (f,g)
    return (k & ~(f|g)).bit_count() + sum((group & ~k)==0 for group in groups)


def rank(columns):
    pivots = {}
    for column in columns:
        while column:
            i = column.bit_length()
            if i not in pivots:
                pivots[i] = column
                break
            column ^= pivots[i]
    return len(pivots)


def canonical_basis(d,o):
    return tuple(min(bit,d^bit) for bit in bits(o))


def exact_small_cubes():
    counts = [0,0,0]
    for n in range(1,6):
        charts = []
        for sites in product(range(3),repeat=n):
            d = sum(1<<i for i,s in enumerate(sites) if s)
            o = sum(1<<i for i,s in enumerate(sites) if s==2)
            if d==o:
                continue
            cube = {min(t,d^t) for t in subsets(o)}
            assert len(cube) == 1<<o.bit_count()
            charts.append((d,o,cube,canonical_basis(d,o)))
        for d,o,c,db in charts:
            for e,p,z,eb in charts:
                r = intersection_dimension(d,o,e,p)
                assert 1<<r == len(c&z)
                assert len(db)+len(eb)-rank(db+eb) == r
                counts[0] += 1
                budget = (1<<min(len(db),len(eb)))-(1<<r)
                single_cap = (1<<max(len(db),len(eb)))-1
                for x in subsets(nonmaximum(d)&nonmaximum(e)):
                    neighbors = ({x^v for v in c}|{x^v for v in z}) - {x}
                    assert len(neighbors) == single_cap+budget
                    counts[1] += 1
                    if budget:
                        assert len(neighbors)-budget == single_cap
                        assert len(neighbors)-(budget-1) > single_cap
                        counts[2] += 1
    return counts


@lru_cache(maxsize=256)
def domain(holes):
    u = len(holes)
    return sum(1<<y for y in range(8**u)
               if all(((y>>(3*i)) & 7) != h for i,h in enumerate(holes)))


@lru_cache(maxsize=128)
def xor_side(u,axes,side):
    selected = sum(1<<(3*i+b) for i,b in axes)
    return sum(1<<y for y in range(8**u) if (selected&y).bit_count()%2==side)


def check_domains(first,second,axes,*,tight=False):
    u,t = len(first),len(axes)
    d,e = domain(first),domain(second)
    different = [j for j,b in axes if (first[j]^second[j])&(1<<b)]
    assert len(different)%2
    a,b = (7**u+7**(u-t))//2,(7**u-7**(u-t))//2
    private = (7**(u-1)-7**(u-t))//2
    equalities = 0
    cases = 0
    for side in (0,1):
        arm = xor_side(u,axes,side)
        small,big = sorted((d,e),key=lambda s:(arm&s).bit_count())
        os,ob = small&arm,big&arm
        assert (os.bit_count(),ob.bit_count()) == (b,a)
        assert small & ~big & ~arm and big & ~small & ~arm
        r = intersection_dimension(small,os,big,ob)
        assert r == (arm & nonmaximum(small) & nonmaximum(big)).bit_count()
        if u==3:
            assert a+b-rank(canonical_basis(small,os)+canonical_basis(big,ob)) == r
        for j in different:
            larger_hole = (first if big==d else second)[j]
            outside = sum(bit for bit in bits(os) if (((bit.bit_length()-1)>>(3*j)) & 7)==larger_hole)
            assert outside.bit_count()==private and not outside&big
            cases += 1
        limit = (1<<b)-(1<<(b-private))
        assert (1<<b)-(1<<r) >= limit > 0
        equalities += r == b-private
    if tight:
        assert equalities >= 1
    return cases,equalities


def genuine_products():
    rng = Random(73051)
    cases,sharp,tests = 0,0,0
    for u,repetitions in ((3,180),(4,18)):
        for t in (2,3):
            axes = tuple((i,0) for i in range(t))
            for pos in range(t):
                first = (0,)*u
                second = tuple(int(i==pos) for i in range(u))
                n,equalities = check_domains(first,second,axes,tight=True)
                cases += n
                sharp += equalities
                tests += 2
            for _ in range(repetitions):
                axes = tuple((i,rng.randrange(3)) for i in rng.sample(range(u),t))
                first = tuple(rng.randrange(8) for _ in range(u))
                second = [rng.randrange(8) for _ in range(u)]
                if sum(((first[i]^second[i])>>b)&1 for i,b in axes)%2==0:
                    i,b = axes[-1]
                    second[i] ^= 1<<b
                n,equalities = check_domains(first,tuple(second),axes)
                cases += n
                sharp += equalities
                tests += 2
    return tests,cases,sharp


def and_cosets():
    d,e = domain((0,0)),domain((1,0))
    o = sum(1<<i for i in range(64) if (i & 18)==0)
    c,z = ({min(x,region^x) for x in subsets(region&o)} for region in (d,e))
    assert len(c) == len(z) == 512 and len(c&z) == 64
    for x in c&z:
        partners = sorted((c|z)-{x})
        assert len(partners) == 959
        assert len(partners[447:]) == 512 and len(partners[448:]) == 511
    # Joining two unrelated equal-size arms within one domain is a different test.
    u = (1<<8)-1
    s = {min(x,u^x) for x in subsets(3)}
    t = {min(x,u^x) for x in subsets(12)}
    assert len(s-{0}) == len(t-{0}) == 3 and len((s|t)-{0}) == 6
    return len(c&z)


if __name__ == '__main__':
    print('Small chart pairs, canonical roots, strict erasure endpoints',*exact_small_cubes())
    print('Genuine XOR arms, private cylinders, sharp intersection bounds',*genuine_products())
    print('AND roots retaining detection after 447 distinct erasures',and_cosets())
