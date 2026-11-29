"""Exact controls for the rounded row-query boundary on disjoint eight-symbol clauses."""

from fractions import Fraction as F
from math import ceil, comb, isqrt

from raw_bit_degree_for_independent_or_clauses import walsh_transform


def binomial_cdf(n, cutoff, probability):
    if cutoff < 0:
        return F(0)
    if cutoff >= n:
        return F(1)
    a, b = probability.numerator, probability.denominator-probability.numerator
    total = sum(comb(n,j)*a**j*b**(cutoff-j) for j in range(cutoff+1))
    return F(total*b**(n-cutoff), (a+b)**n)


def literal_projections():
    checks = 0
    for m in (1,2,3):
        size = 8**m
        occupied = [sum(bool((x >> (3*j)) & 7) for j in range(m)) for x in range(size)]
        for f,s in ((1,2),(17,20),(2,3)):
            # Integer amplitudes f on the forbidden word and s on each other site value.
            amplitude = [f**(m-h)*s**h for h in occupied]
            spectrum = walsh_transform(amplitude)
            norm = sum(x*x for x in amplitude)
            loss_bias = F(f*f, f*f+7*s*s)
            degree_bias = F(7*(s-f)**2, 8*(f*f+7*s*s))
            for t in range(m+1):
                truncated = [value if h <= t else 0 for value,h in zip(spectrum,occupied)]
                a = F(sum(c*c for c in truncated), size*norm)
                assert a == binomial_cdf(m,t,degree_bias)
                output = walsh_transform(truncated)
                for cutoff in range(m+1):
                    accepted = [i for i,h in enumerate(occupied) if m-h <= cutoff]
                    b = F(sum(amplitude[i]**2 for i in accepted),norm)
                    assert b == binomial_cdf(m,cutoff,loss_bias)
                    mass = F(sum(output[i]**2 for i in accepted),size**2*norm)
                    assert mass >= max(0,a+b-1)**2/4
                    checks += 1
    return checks


def boundary_controls():
    gamma = F(3,32)
    scale = 10**7
    root = isqrt(609*scale**2)
    # Outward rational bounds on delta=(25-sqrt(609))/128.
    lo,hi = (F(25*scale-root-j,128*scale) for j in (1,0))
    results = []
    for n,deficit in ((2048,0),(4097,1),(8192,3)):
        reserve = max(ceil((deficit+3)/lo),ceil(3/gamma))
        m = n-reserve
        assert int(lo*n) == int(hi*n) and m > 0
        t = int(lo*n)-deficit
        cutoff = ceil(gamma*n)-1
        assert 32*cutoff < 3*n <= 32*(cutoff+1)
        assert t >= ceil(hi*m)+1 and cutoff >= ceil(gamma*m)+1
        # Larger failure bias lowers a binomial lower tail, so a is a certified lower bound.
        a = binomial_cdf(m,t,hi)
        b = binomial_cdf(m,cutoff,gamma)
        assert a > F(1,2) and b > F(1,2)
        floor = (a+b-1)**2/4
        assert 0 < F(7,8)**reserve*floor <= floor
        results.append((n,deficit,reserve,t,cutoff,int(10**6*floor)))
    return results


if __name__ == "__main__":
    print("Literal row-Walsh projection checks", literal_projections())
    print("Boundary tuples (n, deficit, reserve, queries, last passing loss,")
    print("projected pass lower bound in millionths before reserve)", boundary_controls())
