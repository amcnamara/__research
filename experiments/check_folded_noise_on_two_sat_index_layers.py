"""Exact energy and proper-record checks for the positive-noise two-layer count."""

from fractions import Fraction as F
from itertools import product
from random import Random

from identifying_left_queries_from_opposite_folded_banks import consistent


def spin(s,x):
    return -1 if (s & x).bit_count() % 2 else 1


def exact_energies():
    rng = Random(781006)
    tested = 0
    for size in range(2,6):
        n = 2**size
        domain = n-1
        def odd_word():
            half = [rng.randrange(-1,2) for _ in range(n//2)]
            return half+[-v for v in reversed(half)]
        a,b = odd_word(),odd_word()
        def transform(values):
            return [F(sum(v*spin(s,x) for x,v in enumerate(values)),2*n) for s in range(n)]
        symmetric = transform([x+y for x,y in zip(a,b,strict=True)])
        opposite = transform([x-y for x,y in zip(a,b,strict=True)])
        assert all(not symmetric[s] and not opposite[s] for s in range(n) if s.bit_count()%2 == 0)
        for mask in range(1,domain):
            sub = [t for t in range(n) if not t & ~mask]
            k = mask.bit_count()
            for e in (F(0),F(1,2**25),F(1,8),F(1,4),F(1,2)):
                direct = sum(e**(k-t.bit_count())*(1-e)**t.bit_count() *
                             sum((a[x]-b[x^t])**2+(b[x]-a[x^t])**2 for x in range(n)) for t in sub)/(8*n)
                spectral = F(0)
                floor = F(0)
                for s in range(n):
                    z = (2*e-1)**(s&mask).bit_count()
                    spectral += ((1-z)*symmetric[s]**2+(1+z)*opposite[s]**2)/2
                    floor += e*((symmetric[s]**2 if s&mask else 0)+opposite[s]**2)
                assert direct == spectral and direct >= floor
                tested += 1
    return tested


def noiseless_folded_triangle():
    # Four old seven-corner factors. The public left question sees one bit in each.
    optional = [0,0,0]
    for point in product(range(1,8),repeat=4):
        label = sum(x << (3*j) for j,x in enumerate(point))
        projected = sum((x&1) << j for j,x in enumerate(point))
        optional[projected%3] |= 1 << label
    domain = sum(optional)
    assert domain.bit_count() == 7**4 and all(t.bit_count() >= 3**4 for t in optional)
    character = sum(t & -t for t in optional)
    word = 0
    edges = []
    for t in optional:
        other = word ^ domain ^ t
        a,b = (min(x,x^domain) for x in (word,other))
        assert a != b and not (word^other^domain) & (domain^t)
        edges.append((a,b,int((a!=word) ^ (b!=other))))
        word ^= t
    assert word == domain and consistent(edges,sorted({a for a,_,_ in edges} | {b for _,b,_ in edges})) is None
    roots = sorted({a for a,_,_ in edges} | {b for _,b,_ in edges})
    for layers in (2,3):
        sites = tuple((a,i) for a in roots for i in range(layers))
        raw = [((a,i),(b,j),h) for a,b,h in edges for i in range(layers) for j in range(layers) if i!=j]
        assert (consistent(raw,sites) is not None) == (layers==2)
        if layers == 2:
            section = {(a,i):((a&character).bit_count()+i)%2 for a,i in sites}
            assert all((section[a]^section[b]) == 1^h for a,b,h in raw)
    for e in (F(0),F(1,2**25),F(1,4),F(1,2)):
        for t in optional:
            assert (character&t).bit_count() == 1
            assert (1+(2*e-1)**(character&t).bit_count())/2 == e
    # Opposite layer values at a folded collision expend the full unit of energy.
    assert F((1-(-1))**2+(-1-1)**2,8) == 1
    return tuple(t.bit_count() for t in optional)


if __name__ == '__main__':
    print('Exact crossed-coordinate/Fourier energies',exact_energies(),
          'genuine three-arm optional sizes',noiseless_folded_triangle(),flush=True)
