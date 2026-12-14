"""Check the two certified clocks on three checks sharing one site.

Use a rational characteristic polynomial and outward-rounded dyadic
projectors. The conclusion applies to the two specific witness clocks.
"""

from fractions import Fraction as F
from itertools import permutations
from math import comb, prod

from certifying_a_common_clock_for_touching_sat_checks import (
    COLD, HOT, I, STEPS, box, clocks, mat, pulse,
)


K = range(4)


def polynomial(h):
    # det(tI-H) by permutations, interpolated at five integers.
    def d(t):
        v = F()
        for p in permutations(K):
            s = sum(p[i] > p[j] for i in K for j in K if i < j)
            v += (-1)**s*prod(t*(i == p[i])-h[i][p[i]] for i in K)
        return v

    q = [d(i) for i in range(5)]
    assert q[0] == 0
    def ev(t):
        return sum(v*prod((F(t)-j)/(i-j) for j in range(5) if i != j)
                   for i, v in enumerate(q))

    roots = [box(0)]
    for k in range(1, 4):
        a, b = F(59*k-1), F(59*k+2)
        sign = (-1)**(3-k)
        assert sign*ev(a) < 0 < sign*ev(b)
        for _ in range(275):
            mid = (a+b)/2
            if sign*ev(mid) > 0:
                b = mid
            else:
                a = mid
        assert a < b and sign*ev(a) <= 0 < sign*ev(b)
        roots.append(type(roots[0])(box(a).a, box(b).b))
    return roots


def data(w):
    p = [comb(3, i)*w**i/(1+w)**3 for i in K]
    assert sum(p) == 1
    g = [box(v).root() for v in p]
    h = [[F() for j in K] for i in K]
    for i in K:
        if i:
            h[i][i-1] -= 59*i/(1+w)
        if i < 3:
            h[i][i+1] -= 59*(3-i)*w/(1+w)
        h[i][3-i] -= w**(3-i)/(w**i+w**(3-i))
        h[i][i] = -sum(h[i])
        assert sum(h[i]) == 0
    assert all(p[i]*h[i][j] == p[j]*h[j][i] for i in K for j in K)
    H = [[g[i]*box(h[i][j])/g[j] for j in K] for i in K]
    energy = polynomial(h)
    basis = []
    for i, e in enumerate(energy):
        proj = [[box(int(j == k)) for k in K] for j in K]
        for t, v in enumerate(energy):
            if t == i:
                continue
            s = 1 if t < i else -1
            proj = mat(proj, [[s*(H[j][k]-v*int(j == k))/(s*(e-v)) for k in K] for j in K])
        basis.append(proj)
    return energy, basis, g


def run():
    baths = [data(w) for w in (COLD, HOT)]
    mark = [1, (1+I)/box(2).root(), I, (I-1)/box(2).root()]
    initial = [[z*c] for z, c in zip(mark, baths[1][2])]
    for hot, times in enumerate(clocks()):
        def transfer(lo, hi):
            if hi == lo+1:
                energy, basis, _ = baths[hot ^ (lo % 2)]
                phases = [pulse(-t*(times[lo]/2)) for t in energy]
                return [[sum((z*z)*p[i][j] for z, p in zip(phases, basis))
                         for j in K] for i in K]
            mid = (lo+hi)//2
            return mat(transfer(mid, hi), transfer(lo, mid))

        overlap = mat([baths[hot][2]], mat(transfer(0, STEPS), initial))[0][0]
        real, imag = (overlap.coord(i) for i in (False, True))
        miss2 = 1-real*real-imag*imag
        # Six corrected times in a 2^-90 cube. Every background pulse is unitary.
        err = F(2*178*6, 2**90)
        bound = F(4014 if not hot else 3848, 100000)
        assert (miss2-box(bound-F(1, 100000))-box(err)).a > 0
        assert (box(bound+F(1, 100000))-miss2-box(err)).a > 0
        print('first hot, squared miss at center, absolute perturbation bound',
              bool(hot), float(miss2.midpoint()), float(err))


if __name__ == '__main__':
    run()
