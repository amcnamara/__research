"""Exact joint loss of two possibly dense affine response rules on disjoint stars."""

from fractions import Fraction
from itertools import product
from math import comb, lcm
from random import Random


def sign(bitmask):
    return (-1)**(bitmask.bit_count() & 1)


def local_words(length, nonempty=False):
    for side in (0,1):
        for r in range(int(nonempty),1 << length):
            # Low bank is c*r, high bank is (1-c)*r; the side is unobserved.
            yield r if side else r << length, side, r.bit_count()


def fourier_tables(length, u):
    nonempty = u is None
    words = list(local_words(length,nonempty))
    nmask = 1 << (2*length)
    a, b = [], []
    for mask in range(nmask):
        avalue = bvalue = 0
        for banks,side,weight in words:
            wrong = Fraction(0) if nonempty else u**weight
            chi = sign(mask & banks)
            avalue += (1+wrong)*chi
            bvalue += (1-wrong)*chi*(-1)**side
        a.append(avalue / (2*len(words)))
        b.append(bvalue / (2*len(words)))
    optimum = (Fraction(1,2)+Fraction(2**length,4*((1 << length)-1)) if nonempty
               else Fraction(3,4)+((1+u)/2)**(length-1)/4)
    assert max(map(abs,a)) == a[0] and a[0]+max(map(abs,b)) == optimum
    # A subset of the two tested outputs contributes one factor per block.
    # For singleton subsets the mask is one entire possibly nonlocal rule;
    # for the pair it is the XOR of the two rules.
    spaces = [[a[0]*a[0]]]
    for left,right in ((b,a),(a,b),(b,b)):
        spaces.append([left[m & (nmask-1)]*right[m >> (2*length)] for m in range(nmask*nmask)])
    return spaces


def score(tables, r0, r1):
    m0,c0 = r0
    m1,c1 = r1
    a,b,c,d = tables
    return a[0]+(-1)**c0*b[m0]+(-1)**c1*c[m1]+(-1)**(c0^c1)*d[m0^m1]


def direct(length, u, r0, r1):
    words = list(local_words(length,u is None))
    value = 0
    for (a,x,k),(b,y,j) in product(words,repeat=2):
        banks = a | b << (2*length)
        fails = [((m & banks).bit_count() ^ offset ^ side) & 1 for (m,offset),side in ((r0,x),(r1,y))]
        value += int(not any(fails)) if u is None else u**(k*fails[0]+j*fails[1])
    return Fraction(value,len(words)**2)


def scan(length, tables):
    den = lcm(*(c.denominator for row in tables for c in row))
    a,b,c,d = [[int(v*den) for v in row] for row in tables]
    low = high = None
    for i,bi in enumerate(b):
        for j,cj in enumerate(c):
            cross = d[i^j]
            vals = (bi+cj+cross, bi-cj-cross, -bi+cj-cross, -bi-cj+cross)
            curlo,curhi = min(vals),max(vals)
            low = curlo if low is None else min(low,curlo)
            high = curhi if high is None else max(high,curhi)
    best = ((1,0),(1 << (2*length),0))
    return Fraction(a[0]+low,den), Fraction(a[0]+high,den), score(tables,*best)


def inverse(matrix):
    n = len(matrix)
    rows = [row[:] + [Fraction(i == j) for j in range(n)] for i,row in enumerate(matrix)]
    for i in range(n):
        pivot = next(j for j in range(i,n) if rows[j][i])
        rows[i],rows[pivot] = rows[pivot],rows[i]
        rows[i] = [a/rows[i][i] for a in rows[i]]
        for j in range(n):
            if i != j:
                v = rows[j][i]
                rows[j] = [a-v*b for a,b in zip(rows[j],rows[i])]
    return [row[n:] for row in rows]


def bernstein_control(length):
    # With two blocks the transform has degree at most 2L. Check all its
    # Bernstein coefficients exactly, which certifies the entire interval.
    degree = 2*length
    grid = [Fraction(j,degree) for j in range(degree+1)]
    weights = inverse([[comb(degree,k)*u**k*(1-u)**(degree-k) for k in range(degree+1)] for u in grid])
    values = [fourier_tables(length,u) for u in grid]
    for coeffs in weights:
        converted = [[sum(c*v[s][i] for c,v in zip(coeffs,values)) for i in range(len(values[0][s]))]
                     for s in range(4)]
        _,highest,achieved = scan(length,converted)
        assert highest == achieved
    return len(weights)


def exact_affine(length):
    rng = Random(83+length)
    bits = 4*length
    checks = 0
    extrema = {}
    for u in (Fraction(0),Fraction(1,2),Fraction(1),None):
        tables = fourier_tables(length,u)
        lowest,highest,best = scan(length,tables)
        assert highest == best
        expected = (Fraction(1,2)+Fraction(2**length,4*((1 << length)-1))
                    if u is None else Fraction(3,4)+((1+u)/2)**(length-1)/4)
        assert highest == expected**2
        extrema[u] = lowest,highest
        rules = [((1,0),(1 << (2*length),0)), (((1<<bits)-1,1),((1<<bits)-1,0))]
        rules += [tuple((rng.randrange(1 << bits),rng.randrange(2)) for _ in range(2)) for _ in range(28)]
        for r0,r1 in rules:
            assert score(tables,r0,r1) == direct(length,u,r0,r1)
            checks += 1
    return extrema,checks


def nonlinear_control(length,degree):
    # Each local step is one arbitrary degree-d polynomial on both banks.
    # Mixed monomials vanish on legal banks; the two arm restrictions are
    # arbitrary ANFs of degree d having the same value at their common zero.
    supports = [s for s in range(1,1 << length) if s.bit_count() <= degree]
    profiles = []
    for coefficients in range(1 << len(supports)):
        wrong = sum(sum(((r & s) == s) and (coefficients >> j & 1)
                        for j,s in enumerate(supports)) % 2 for r in range(1,1 << length))
        profiles.append(wrong)
    n = (1 << length)-1
    # Maximize jointly over both arm polynomials and either common constant.
    max_success = max(max(n+a-b,n-a+b) for a,b in product(profiles,repeat=2))
    optimum = 1-Fraction((1 << (length-degree))-1,2*n)
    assert Fraction(max_success,2*n) == optimum
    assert 1-Fraction(sum((r & ((1 << degree)-1)) == 0 for r in range(1,1 << length)),2*n) == optimum
    return optimum


if __name__ == "__main__":
    for size in (1,2):
        bounds,checks = exact_affine(size)
        coefficients = bernstein_control(size)
        print(f"L={size}: {1 << (8*size+2)} affine map pairs, {checks} direct comparisons, "
              f"{coefficients} exact Bernstein maxima.")
        for u, extrema in bounds.items():
            print(f"  {'conditional all correct' if u is None else 'u='+str(u)}: [{extrema[0]}, {extrema[1]}]")
    print("Degree 0/1/2/3 conditional optima at L=3:",
          [str(nonlinear_control(3,d)) for d in range(4)])
