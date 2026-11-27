"""Check right-basis-invariant Fourier bound and ternary correlation numerically."""
from fractions import Fraction
from itertools import product
from random import Random


def column_wedge(x,n,j):
    span = frozenset({0})
    for i in range(j):
        col = (x >> (i*n)) & ((1 << n)-1)
        if col in span:
            return None
        span |= {v ^ col for v in span}
    return span


def walsh(a):
    a = a.copy()
    h = 1
    while h < len(a):
        for i in range(0,len(a),2*h):
            for j in range(i,i+h):
                a[j],a[j+h] = a[j]+a[j+h],a[j]-a[j+h]
        h *= 2
    return a


def main():
    rng = Random(596)
    tested = 0
    for n,j in ((2,1),(3,2),(3,3),(4,2)):
        m = 1 << (n*j)
        orbit = [column_wedge(x,n,j) for x in range(m)]
        keys = list(dict.fromkeys(orbit))
        for _ in range(12):
            fs = []
            for _ in range(3):
                signs = {k:rng.choice((-1,1)) for k in keys}
                fs.append([signs[k] for k in orbit])
            coeffs = list(map(walsh,fs))
            for coeff in coeffs:
                assert max(abs(z) for z in coeff[1:])**2 * ((1 << j)-1) <= m*m
            direct = Fraction(sum(fs[0][x]*fs[1][y]*fs[2][x^y] for x,y in product(range(m),repeat=2)),m*m)
            transformed = Fraction(sum(a*b*c for a,b,c in zip(*coeffs)),m**3)
            independent = Fraction(coeffs[0][0]*coeffs[1][0]*coeffs[2][0],m**3)
            assert direct == transformed
            assert (direct-independent)**2 * ((1 << j)-1) <= 1
            tested += 1
    print(f'{tested} exact ternary correlations and {3*tested} orbit-Fourier bounds confirmed')


if __name__ == '__main__':
    main()
