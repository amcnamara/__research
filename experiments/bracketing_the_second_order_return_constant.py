"""Independent rational enclosure for the second log-moment coefficient.

Only rational arithmetic. The proof of the unique stationary point is in
the associated support-constrained variational calculation.
"""
from fractions import Fraction as Q
from math import comb, isqrt


def atan(inv, pairs=12):
    # atan(1/inv), two alternating partial sums.
    s = sum(Q((-1)**i, (2*i+1)*inv**(2*i+1)) for i in range(2*pairs))
    return s, s+Q(1, (4*pairs+1)*inv**(4*pairs+1))


def pi():
    a, b = atan(5)
    c, d = atan(239)
    return 16*a-4*d, 16*b-4*c


def root(x):
    scale = 10**25
    n = isqrt(x.numerator*scale**2 // x.denominator)
    return Q(n, scale), Q(n+1, scale)


def elliptic(t, n=175):
    # K(m)/(pi/2) and d/dm of that normalized function, both increasing.
    m = (1+t)/2
    assert 0 < m < 1 and t > 0 and 4*t*t < 3
    v = [Q(comb(2*i, i)**2, 16**i)*m**i for i in range(n)]
    a = sum(v)
    b = sum(i*x for i, x in enumerate(v))/m
    return (a, a+m**n/(1-m)), (b, b+m**(n-1)*(n-(n-1)*m)/(1-m)**2)


def coefficient(interval):
    left, right = interval
    (a, b), (da, _) = elliptic(left)
    (c, d), (_, dd) = elliptic(right)
    # Positive and negative derivatives of the objective.
    assert (3-4*left**2)*da > 4*left*b
    assert (3-4*right**2)*dd < 4*right*c
    e, f = pi()
    lo = 4*root(3-4*right**2)[0]*(e*a)**2
    hi = 4*root(3-4*left**2)[1]*(f*d)**2
    assert lo < hi
    return lo, hi


def log2(n=20):
    # log(2) = 2 atanh(1/3).
    lo = sum(Q(2, (2*i+1)*3**(2*i+1)) for i in range(n))
    return lo, lo + Q(18, 8*(2*n+1)*3**(2*n+1))


def main():
    t = Q(41944305104209505, 10**17)
    lo, hi = coefficient((t, t+Q(1, 10**17)))
    assert Q('105.9015057680877') < lo < hi < Q('105.9015057680878')
    print("105.9015057680877 < C2 < 105.9015057680878")
    l, u = log2()
    assert Q("25.4403488123767") < lo*l*l/2 < hi*u*u/2 < Q("25.4403488123768")
    print("25.4403488123767 < C2 ln(2)^2/2 < 25.4403488123768")
    a, b = pi()
    assert Q('111.6618') < root(Q(128))[0]*a*a < root(Q(128))[1]*b*b < Q('111.6619')
    print("111.6618 < sqrt(128) pi^2 < 111.6619")


if __name__ == '__main__':
    main()
