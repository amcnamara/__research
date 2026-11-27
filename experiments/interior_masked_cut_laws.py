"""Controls for the positive radius and the six-event Gaussian obstruction."""
from fractions import Fraction
from math import atan, cos, pi, sqrt


def source_region():
    triples = [(0, 1, 2), (3, 4, 5), (0, 2, 4), (1, 3, 5), (1, 2, 5)]
    colors = (0, 0, 1, 1, 2)
    signs = (2, 3, 6, 4, 7)
    target = [Fraction(1,8)+Fraction(s,24) for s in (-1,1,0,-1,1)]
    counts = [Fraction(0) for _ in triples]
    mass = 0
    for c in range(3):
        for w in range(64):
            pat = [sum(((w>>site)&1)<<i for i, site in enumerate(tr)) for tr in triples]
            weight = Fraction(1,3*64)
            for j in range(len(triples)):
                if c == colors[j]:
                    weight *= 1+24*(target[j]-Fraction(1,8))*(-1)**((pat[j]^signs[j]).bit_count())
            assert weight >= 0
            for j in range(len(triples)):
                counts[j] += weight*(pat[j]==signs[j])
            mass += weight
    assert counts == target and mass==1
    return counts


def matching_region():
    tests=0
    for n in range(2,12):
        even = n if n%2==0 else n+1
        r = even-1
        counts = {}
        for center in range(r):
            pairs=[(center,r)] + [((center+i)%r,(center-i)%r) for i in range(1,(r+1)//2)]
            pairs = [tuple(sorted(p)) for p in pairs if max(p)<n]
            assert len({i for p in pairs for i in p})==2*len(pairs)
            for p in pairs:
                counts[p] = 1+counts.get(p,0)
        assert len(counts)==n*(n-1)//2 and set(counts.values())=={1}
        assert Fraction(n*n//4,len(counts))-Fraction(1,2)==Fraction(1,2*r)
        tests += len(counts)
    return tests


def gaussian_test():
    limit=4*atan(1-1/sqrt(2))/pi
    for j in range(1001):
        w=j/1000
        a=cos(pi*(1+w)/4)
        c=cos(pi*w/2)
        assert (1+c-8*a*a>=0)==(w>=limit)
        if w<=0.1:
            assert (4*a*a-1)/(pi*(1+4*a)**2)>0.01
    return limit


if __name__=='__main__':
    print('Exact source losses:', source_region())
    print('Round-robin pair checks:', matching_region())
    print('Six-site Gaussian threshold (1001 weights):', gaussian_test())
