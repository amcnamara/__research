"""Exact full-matrix comparisons for the bounded-occurrence left response."""

from fractions import Fraction as F
from itertools import product
from math import comb, prod


def choose(n, k):
    return comb(n,k) if 0 <= k <= n else 0


def krawtchouk(n, degree, size):
    return sum((-1)**i * choose(size,i) * choose(n-size,degree-i)
               for i in range(degree+1))


def full_matrix(votes, radius, threshold):
    n = len(votes)
    kept = [s for s in range(1 << n) if s.bit_count() <= radius]
    good = [word for word in range(1 << n)
            if sum(v*(-1)**((word >> i) & 1) for i,v in enumerate(votes)) >= threshold]
    coefficients = [sum((-1)**((w&s).bit_count()%2) for w in good) for s in range(1 << n)]
    return [[coefficients[s^t] for t in kept] for s in kept]


def spin_matrices(votes, radius, threshold):
    weights = sorted(set(map(abs,votes)))
    sizes = [sum(abs(v) == w for v in votes) for w in weights]
    for js in product(*(range(n//2+1) for n in sizes)):
        residual = [n-2*j for n,j in zip(sizes,js)]
        indices = list(product(*(range(n+1) for n in residual)))
        kept = [x for x in indices if sum(x)+sum(js) <= radius]
        if not kept:
            continue
        accepted = [t for t in indices if sum(w*(n-2*i) for w,n,i in zip(weights,residual,t)) >= threshold]
        # Integer Gram in the unnormalized weight-indicator basis, scaled by
        # 2^n exactly as in the original full syndrome projector.
        def kernel(x,t):
            return prod(krawtchouk(m,j,i) for m,i,j in zip(residual,x,t))
        mat = [[4**sum(js)*sum(kernel(x,t)*kernel(t,y) for t in accepted)
                for y in kept] for x in kept]
        multiplicity = prod(choose(n,j)-choose(n,j-1) for n,j in zip(sizes,js))
        yield multiplicity, mat


def char_poly(mat):
    # Newton identities for the monic characteristic polynomial, high degree first.
    n = len(mat)
    power = [[int(i == j) for j in range(n)] for i in range(n)]
    cols = list(zip(*mat))
    coeff = [1]
    traces = [None]
    for k in range(1,n+1):
        power = [[sum(x*y for x,y in zip(row,col)) for col in cols] for row in power]
        traces.append(sum(power[i][i] for i in range(n)))
        term = -sum(coeff[k-j]*traces[j] for j in range(1,k+1))
        assert term % k == 0
        coeff.append(term//k)
    return coeff


def multiply(a,b):
    out = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            out[i+j] += x*y
    return out


def compare(votes, radius, threshold):
    actual = char_poly(full_matrix(votes,radius,threshold))
    blocks = [1]
    for multiplicity,mat in spin_matrices(votes,radius,threshold):
        piece = char_poly(mat)
        for _ in range(multiplicity):
            blocks = multiply(blocks,piece)
    assert actual == blocks


def matrix_controls():
    checks = 0
    for votes in [(1,1), (0,1,-1), (1,2,-2,1), (2,-1,0,1), (-2,2,2,-1,-1)]:
        for radius in range(min(3,len(votes))+1):
            for threshold in [-1,1,2,sum(map(abs,votes)),sum(map(abs,votes))+1]:
                compare(votes,radius,threshold)
                checks += 1
    mat = full_matrix([1,1], 1, 2)
    assert mat == [[1]*3 for _ in range(3)] and F(sum(mat[0]),4) == F(3,4)
    return checks


def raw_controls():
    # Every block has three forbidden rows of weight two.
    blocks = [(0,0,1,1,0,0),(0,2,3,0,1,0),(1,0,2,0,0,1),(1,1,3,1,1,0)]
    checks = 0
    for y in range(16):
        def raw(x):
            return sum(((x >> i & 1)^f) + ((y >> j & 1)^g) + ((y >> k & 1)^h) == 2
                       for i,j,k,f,g,h in blocks)
        constant = raw(0)+raw(3)
        votes = [raw(1 << i)-raw(0) for i in range(2)]
        for x in range(4):
            signed = sum(v*(-1)**(x >> i & 1) for i,v in enumerate(votes))
            assert 2*raw(x) == constant-signed
            checks += 1
        for cutoff in range(3):
            compare(votes,1,constant-2*cutoff)
    return checks


def gauge_controls():
    # Rectangular native incidence with a nontrivial homogeneous sign gauge.
    nleft,nright = 2,3
    rows = [(0,0,1,1),(0,1,2,-1),(1,0,2,-1)]
    checks = 0
    def votes(y):
        return [sum(s*(-1)**(((y >> j) ^ (y >> k)) & 1)
                    for i,j,k,s in rows if i == color) for color in range(nleft)]
    homogeneous = [(a,y) for a in range(1 << nleft) for y in range(1 << nright)
                   if all(not (((a >> i) ^ (y >> j) ^ (y >> k)) & 1) for i,j,k,_ in rows)]
    def tie_sign(y,color):
        _,j,k,s = next(e for e in rows if e[0] == color)
        return s*(-1)**(((y >> j) ^ (y >> k)) & 1)
    def signed_amplitude(z,y):
        g = votes(y)
        # An arbitrary deterministic unsigned vector controlled by the magnitudes.
        base = 1 + (z+3)*(sum((i+1)*abs(v) for i,v in enumerate(g)))
        phases = [(1 if v > 0 else -1) if v else tie_sign(y,i) for i,v in enumerate(g)]
        return base*prod(s for i,s in enumerate(phases) if z >> i & 1)
    for z in range(1 << nleft):
        for y in range(1 << nright):
            for a,dy in homogeneous:
                assert signed_amplitude(z,y^dy) == signed_amplitude(z,y)*(-1)**((a&z).bit_count()%2)
                checks += 1
        for right_syndrome in range(1 << nright):
            if any(((z&a).bit_count()+(right_syndrome&dy).bit_count()) % 2 for a,dy in homogeneous):
                assert sum(signed_amplitude(z,y)*(-1)**((y&right_syndrome).bit_count()%2)
                           for y in range(1 << nright)) == 0
    return checks


def penalty_controls():
    checks = 0
    # Rational eigenvalue cases ensure that score and occupation are checked
    # before any numerical diagonalization. Also verify the exact trace and
    # determinant of the exponential Chernoff factors at exp(s/2)=2.
    for g,penalty,root in [(6,5,13),(-6,5,13),(2,3,5),(-12,7,25),(0,5,5),(7,0,14)]:
        p = (1-F(penalty,root))/2
        x = F(2*g, root)
        assert 4*p*(1-p) == x*x
        value = g*x-penalty*p
        assert value == F(root-penalty,2) and value*(value+penalty) == g*g
        a = (F(2)**g + F(2)**(-g))/2
        b = (F(2)**g - F(2)**(-g))/2
        atten = F(2)**(-penalty)
        # exp(s g X/2) exp(-s penalty number/2) = [[a,b*h],[b,a*h]].
        trace = (a*a+b*b)*(1+atten*atten)
        determinant = (a*a-b*b)**2 * atten*atten
        assert determinant == atten*atten
        cos_g = (F(2)**(2*g) + F(2)**(-2*g))/2
        cos_p = (F(2)**penalty + F(2)**(-penalty))/2
        assert trace == 2*atten*cos_g*cos_p
        checks += 1
    return checks


if __name__ == '__main__':
    print("Exact spin characteristic-polynomial comparisons:", matrix_controls())
    print("Original Not-2 raw-count comparisons:", raw_controls())
    print("Native syndrome covariance identities:", gauge_controls())
    print("Product optimum and Chernoff factor identities:", penalty_controls())
