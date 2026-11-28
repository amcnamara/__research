"""Certify the truncated commutator and finite passing probabilities by rational arithmetic."""

from fractions import Fraction as F
from math import comb

from polynomial_tilts_for_independent_clauses import first_passing_degree, minimum_interval


def commutator_controls():
    # In the unnormalized elementary symmetric basis, H=8J and G=R-R*
    # have integer entries. The missing raising step contributes only at d.
    count = 0
    for n in range(1, 25):
        for d in range(n+1):
            def action(v, skew):
                out = [0]*(d+1)
                for j, value in enumerate(v):
                    if not skew:
                        out[j] += (n+6*j)*value
                    if j < d:
                        out[j+1] += (1 if skew else -1)*(j+1)*value
                    if j:
                        out[j-1] -= 7*(n-j+1)*value
                return out

            for site in range(d+1):
                e = [int(j == site) for j in range(d+1)]
                he = action(e,False)
                hg = action(action(e,True),False)
                gh = action(he,True)
                for j in range(d+1):
                    boundary = 14*(d+1)*(n-d)*int(j == d)
                    assert hg[j]-gh[j] == (64*j-8*n+boundary)*e[j]-6*he[j]
                count += 1
    return count


def times(left, right):
    products = [x*y for x in left for y in right]
    return min(products), max(products)


def squared(interval):
    a, b = interval
    return (0 if a <= 0 <= b else min(a*a,b*b), max(a*a,b*b))


def eigen_coefficients(n, d, lo, hi):
    # Set the constant coefficient to one and use the first d eigen-equations.
    previous = (0,0)
    coefficients = [(F(1),F(1))]
    for j in range(d):
        diagonal = (n+6*j-8*hi, n+6*j-8*lo)
        a, b = times(diagonal, coefficients[-1])
        following = ((a-j*previous[1])/(7*(n-j)), (b-j*previous[0])/(7*(n-j)))
        previous = coefficients[-1]
        coefficients.append(following)
    return coefficients


def moment_intervals(n, coefficients, eigenvalue):
    totals = [F(0),F(0)]
    passing = [F(0),F(0)]
    variance = [F(0),F(0)]
    for k in range(n+1):
        lo = hi = F(0)
        for j, pair in enumerate(coefficients):
            # Coefficient of z^j in (1-7z)^k(1+z)^(n-k).
            entry = sum(comb(k,i)*comb(n-k,j-i)*(-7)**i
                        for i in range(max(0,j-n+k), min(j,k)+1))
            a, b = sorted((entry*pair[0],entry*pair[1]))
            lo += a
            hi += b
        weight = comb(n,k)*7**(n-k)
        distance = squared((k-eigenvalue[1],k-eigenvalue[0]))
        for endpoint, value in enumerate(squared((lo,hi))):
            totals[endpoint] += weight*value
            variance[endpoint] += weight*value*distance[endpoint]
            if 32*k < 3*n:
                passing[endpoint] += weight*value
    return [(mass[0]/totals[1],mass[1]/totals[0]) for mass in (passing,variance)]


def check_variance(n, d, coefficients, eigenvalue, variance):
    levels = [tuple(comb(n,j)*7**j*x for x in squared(c)) for j,c in enumerate(coefficients)]
    normal = tuple(map(sum, zip(*levels)))
    m = [sum(j*level[h] for j,level in enumerate(levels))/normal[1-h] for h in (0,1)]
    identity = [(F(n,8)+F(3,4)*eigenvalue[h]-m[1-h])/2 for h in (0,1)]
    b2 = F(7,64)*(d+1)*(n-d)
    boundary = [b2*levels[-1][h]/normal[1-h] for h in (0,1)]
    intervals = (variance, identity, boundary)
    assert max(lo for lo,_ in intervals) <= min(hi for _,hi in intervals)
    assert max(hi for _,hi in intervals)-min(lo for lo,_ in intervals) < F(1,10**12)


def finite_passages():
    report = []
    for n in (1, 32, 88, 256, 1024):
        d = first_passing_degree(n)
        lo, hi = minimum_interval(n,d,F(1, 1 << 100))
        assert hi < F(3*n,32)
        coefs = eigen_coefficients(n,d,lo,hi)
        (a, b), variance = moment_intervals(n,coefs,(lo,hi))
        check_variance(n,d,coefs,(lo,hi),variance)
        assert b-a < F(1, 10**12)
        # The independent event sum also certifies the analytic lower bound.
        bound = (F(n,8)+F(3,4)*hi-d)/(2*F(3,32)*n*n)
        assert 0 < a <= b and a >= bound
        report.append((n,d,int(10**6*a),min(10**6,int(10**6*b)+1)))
    return report


if __name__ == "__main__":
    print("Integer commutator columns", commutator_controls())
    print("Strict passage brackets in millionths (n, degree, lower, upper)", finite_passages())
