"""Exact energy and proper-record checks for the positive-noise two-layer count."""

from fractions import Fraction as F
from itertools import product
from math import comb
from random import Random
from types import SimpleNamespace

from identifying_left_queries_from_opposite_folded_banks import bank_scopes,consistent
from reading_old_sat_counts_directly_on_three_index_layers import extend_indexed_word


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


def partial_section_price(known):
    """Exact conditional upper price with 60 distinct slots and independent row reversals."""
    samples = 0
    total = F(0)
    for a in range(16):
        for b in range(16):
            singles = known-2*(a+b)
            if not 0 <= singles <= 30-a-b:
                continue
            mass = comb(15,a)*comb(15,b)*comb(30-a-b,singles)*2**singles
            active = [F(comb(15-a,t)*3**(15-a-t),4**(15-a)) for t in range(16-a)]
            other = [F(0) for _ in range(16)]
            for i in range(b+1):
                for j in range(16-b):
                    other[i+j] += F(comb(b,i)*comb(15-b,j)*3**(15-b-j),2**b*4**(15-b))
            assert sum(active) == sum(other) == 1
            total += mass*sum(sum(active[t:])*sum(other[t:]) for t in range(1,16))
            samples += mass
    assert samples == comb(60,known)
    return total/samples


def reference_extension():
    """One observed pair selects the arm, a three-pair key extends it onto four gauged colors."""
    def placed(pairs):
        arms = [set(),set()]
        for x,y in ((1,2),(2,3),(3,1)):
            for i,j in pairs:
                for s,t in ((i,j),(j,i)):
                    a,b = 10*s+x,10*t+y
                    gauge = ((3*x+s)//2) ^ ((3*y+t)//2)
                    for bit in (0,1):
                        arms[bit].add((*sorted((a,b)),(1^gauge^bit)&1))
        return tuple(map(frozenset,arms))
    one = placed(((0,1),))
    triangle = placed(((0,1),(0,2),(1,2)))
    full = placed(((0,1),(0,2),(1,2),(0,3)))
    banks,scopes = bank_scopes([one])
    sites,_,_ = scopes[0]
    side = tuple(map(frozenset,banks[0])).index(one[0])
    word = extend_indexed_word(SimpleNamespace(extended={triangle:full}),banks,scopes,[(side,)],reference_sites=sites)
    all_pairs = placed(tuple((i,j) for i in range(4) for j in range(i+1,4)))
    assert len(word)==12 and all((word[a]^word[b]) == 1^h for a,b,h in all_pairs[0])
    bad = tuple(frozenset(e for e in arm if e[0] != 1) for arm in triangle)
    try:
        extend_indexed_word(SimpleNamespace(extended={bad:full}),banks,scopes,[(side,)],reference_sites=sites)
    except ValueError as err:
        assert 'no full physical extension' in str(err)
    else:
        raise AssertionError("a mismatched measured reference bank was accepted")
    return len(all_pairs[0])


if __name__ == '__main__':
    print('Exact crossed-coordinate/Fourier energies',exact_energies(),
          'genuine three-arm optional sizes',noiseless_folded_triangle(),flush=True)
    prices = tuple(partial_section_price(k) for k in (11,12))
    assert prices[1] == F(190951137062950295813529,67896487532719432007680)
    assert prices[1] < F(45,16) < prices[0]
    print('Coherent partial-section upper prices at eleven and twelve of sixty colors',prices,flush=True)
    print('Signed reference word checks on all four colors',reference_extension(),flush=True)
