"""Positive transfer estimates for defects in both stitched Fano printers.

The all-perfect event includes the zero word. On an m-block ring its rate is
log2(lambda(M)/lambda(G)), where G keeps all eight perfect words. A one-cell
observable with insertion F has limiting mean l_M F r_M / (lambda(M) l_M r_M).
Tiny insertions get their own binary scale before any addition to ordinary
weights. No rare event is estimated by subtracting close partition functions.
"""

from dataclasses import dataclass
from fractions import Fraction as F
from math import isqrt

from stitched_fano_source_transfer import StitchedSourceLaw, at_scale, fano_source


@dataclass(frozen=True)
class Bounds:
    lo: F
    hi: F

    def __add__(self, other):
        return Bounds(self.lo+other.lo, self.hi+other.hi)

    def __mul__(self, other):
        assert self.lo >= 0 and other.lo >= 0
        return Bounds(self.lo*other.lo, self.hi*other.hi)

    def __truediv__(self, other):
        assert self.lo >= 0 and other.lo > 0
        return Bounds(self.lo/other.hi, self.hi/other.lo)


def constant(x):
    return Bounds(F(x), F(x))


def floor_log2(x):
    n, d = x.numerator, x.denominator
    if n <= 0:
        raise ValueError("positive rational required for a binary exponent")
    shift = n.bit_length()-d.bit_length()
    below = n < (d << shift) if shift >= 0 else (n << -shift) < d
    return shift-int(below)


@dataclass(frozen=True)
class Scaled:
    value: Bounds
    shift: int

    def log_grid(self, denominator=256):
        """Integer endpoints for denominator*log2(quantity), with no floating point."""
        lower = floor_log2(self.value.lo**denominator)
        upper = floor_log2(self.value.hi**denominator)+1
        return lower+self.shift*denominator, upper+self.shift*denominator


def sum_matrix(family, engines, observable):
    """Positive local contractions, before quantization to any matrix-wide scale."""
    matrices = []
    for engine in engines:
        ar = engine.math
        matrices.append([[ar.total(ar.times(engine.cell[x,j], (observable[x], 0))
                                   for x in family.words[i] if observable[x])
                          for j in (0, 1)] for i in (0, 1)])
    return matrices


def normalise(pair, precision, scale=None):
    if scale is None:
        scale = max(e+m.bit_length() for row in pair[1] for m,e in row if m)
    grid = scale-precision
    def interval(i, j):
        return Bounds(*(F(at_scale(mat[i][j], grid, bool(up)), 1 << precision)
                        for up, mat in enumerate(pair)))
    return [[interval(i,j) for j in (0, 1)] for i in (0, 1)], scale


def sqrt_interval(x, precision):
    rooted = isqrt((x.numerator << (2*precision))//x.denominator)
    return Bounds(F(rooted, 1 << precision), F(rooted+1, 1 << precision))


class Perron:
    def __init__(self, matrix, precision):
        (a,b), (c,d) = matrix
        # h=lambda-a is increasing in d-a, b and c. This shift is order one
        # on both registered printers. The subtractions here involve no rare masses.
        def h(z, bc):
            root = sqrt_interval(z*z+4*bc, precision)
            return Bounds((z+root.lo)/2, (z+root.hi)/2)
        self.h = Bounds(h(d.lo-a.hi,b.lo*c.lo).lo, h(d.hi-a.lo,b.hi*c.hi).hi)
        assert self.h.lo > 0
        self.left = (c,self.h)
        self.right = (b,self.h)
        self.eigenvalue = a+self.h
        self.second = Bounds(a.lo+d.lo-self.eigenvalue.hi, a.hi+d.hi-self.eigenvalue.lo)


def bilinear(left, matrix, right):
    return sum((left[i]*matrix[i][j]*right[j] for i in (0,1) for j in (0,1)), constant(0))


def dot(left, right):
    return left[0]*right[0]+left[1]*right[1]


def reports(decorated, repetitions=1024, precision=128):
    scopes, rows = fano_source()
    family = StitchedSourceLaw(rows, 1, repetitions, decorated)
    engines = family.bounds(precision+32)
    masks = [sum(1 << (v-1) for v in scope) for scope in scopes]
    good = {x for x in range(128) if all((x & mask).bit_count()%2 == 0 for mask in masks)}
    preferred = good-{0}
    assert len(preferred) == 7
    d8 = [min((x ^ word).bit_count() for word in good) for x in range(128)]
    assert max(d8) == 3
    total, scale = normalise(sum_matrix(family, engines, [1]*128), precision)
    M = Perron(total, precision)
    assert M.second.lo > 0 and 3*M.second.hi < M.eigenvalue.lo

    def observable(values):
        matrix, shift = normalise(sum_matrix(family, engines, values), precision)
        mean = bilinear(M.left, matrix, M.right)/(M.eigenvalue*dot(M.left, M.right))
        trace_term = (matrix[0][0]+matrix[1][1])/M.eigenvalue
        # For m blocks, r=lambda_2/lambda in (0,1/3) and
        # mean_m = ((1-r**(m-1))*mean + r**(m-1)*trace_term)/(1+r**m).
        # This is a positive formula. Every insertion used here has trace_term
        # <= mean, so mean_m <= mean for all m and >= (3/5)*mean for m >= 2.
        assert trace_term.hi < mean.lo
        if values == [int(x == 0) for x in range(128)]:
            r = M.second/M.eigenvalue
            assert 2*trace_term.lo > (1+r.hi)*mean.hi  # Also mean_1 > mean/2.
        return Scaled(mean, shift-scale)

    def rate(keep):
        G, _ = normalise(sum_matrix(family, engines, [int(x in keep) for x in range(128)]),
                         precision, scale)
        K = Perron(G, precision)
        assert K.second.lo > 0
        E, shift = normalise(sum_matrix(family, engines, [int(x not in keep) for x in range(128)]),
                             precision)
        # Exact positive identity: l_M (M-G) r_G = (lambda_M-lambda_G) l_M r_G.
        s = bilinear(M.left, E, K.right)/(K.eigenvalue*dot(M.left, K.right))
        power = shift-scale
        assert floor_log2(s.hi)+power < -precision
        # s/(1+s) <= ln(1+s) <= s. The two rational bounds on ln 2
        # follow from 2*atanh(1/3), with an explicit positive remainder.
        log2_lo = sum(F(2, (2*j+1)*3**(2*j+1)) for j in range(12))
        log2_hi = log2_lo + F(9, 4*25*3**25)
        bound = s*Bounds(1-F(1, 1 << precision), F(1))/Bounds(log2_lo, log2_hi)
        return Scaled(bound,power)

    defect_distance = observable(d8)
    zero = observable([int(x == 0) for x in range(128)])
    bad = observable([int(x not in good) for x in range(128)])
    # The signed 1-Lipschitz potential vanishes on the seven preferred words,
    # is -2/3 at zero and lies in [0,4] elsewhere. Costly subtraction is
    # unnecessary because even four times the entire defect mass is tiny here.
    base_gain = zero.value*constant(F(2,3))
    assert floor_log2(4*bad.value.hi/base_gain.lo)+bad.shift-zero.shift < -precision
    gain = Scaled(base_gain*Bounds(1-F(1, 1 << precision), F(1)), zero.shift)
    return {"all_eight_rate": rate(good), "distance_to_eight": defect_distance,
            "imperfect_density": bad, "zero_density": zero, "signed_gain": gain,
            "seven_only_rate": rate(preferred)}


def check_transfer():
    # Exact, nonsymmetric example with independent small-integer eigenvalues.
    M = [[3,2],[1,4]]
    G = [[2,1],[1,2]]
    E = [[M[i][j]-G[i][j] for j in range(2)] for i in range(2)]
    intervals = lambda rows: [[constant(x) for x in row] for row in rows]
    full, good = Perron(intervals(M), 64), Perron(intervals(G), 64)
    delta = bilinear(full.left, intervals(E), good.right)/dot(full.left,good.right)
    assert delta.lo <= 2 <= delta.hi
    def multiply(a, b):
        return [[sum(a[i][h]*b[h][j] for h in range(2)) for j in range(2)] for i in range(2)]
    P = [[1,0],[0,1]]
    r = F(2,5)
    mean = F(2,5)
    for m in range(1,17):
        insert = multiply(E,P)
        P = multiply(M,P)
        actual = F(insert[0][0]+insert[1][1], P[0][0]+P[1][1])
        trace_term = F(E[0][0]+E[1][1],5)
        assert actual == ((1-r**(m-1))*mean+r**(m-1)*trace_term)/(1+r**m)


if __name__ == "__main__":
    check_transfer()
    for decorated in (False, True):
        for name, result in reports(decorated).items():
            lower, upper = result.log_grid()
            assert upper-lower == 1
            print(f"{'decorated' if decorated else 'bare'} {name}: "
                  f"{lower}/256 <= log2(value) < {upper}/256")
