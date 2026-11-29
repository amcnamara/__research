"""A full-support two-row private-label target with a certified one-query optimum."""

from fractions import Fraction as F
from itertools import product


TARGET = tuple(F(a, 256) for a in (225, 15, 15, 1))


def sign(mask, value):
    return 1-2*((mask & value).bit_count() % 2)


def candidate(r):
    # Two-bit errors are ordered 00, 01, 10, 11. The missing mixed Fourier entry vanishes.
    amplitude = (2+r, F(1), F(1), -r)
    assert sum(sign(3, e)*a for e, a in enumerate(amplitude)) == 0
    norm = sum(a*a for a in amplitude)
    return amplitude, tuple(a*a/norm for a in amplitude)


def derivative_sign(r):
    s = F(1, 15)
    return (r-1)/(r+2)**3 + 2*(r+1)*s**2 - (r+3)*s**4/r**3


def rational_certificate():
    lo, hi = F(7044, 10000), F(7045, 10000)
    assert derivative_sign(lo) < 0 < derivative_sign(hi)
    # At any stationary point in this bracket, at most one diagonal weight
    # (P/Q)^2 exceeds 1. The stationary symmetric eigenvector therefore attains
    # the top eigenvalue of the compression to all degree-one amplitudes.
    norm_hi = (2+hi)**2 + 2 + hi**2
    assert TARGET[1]*norm_hi < 1 and TARGET[3]*norm_hi < lo**2
    r = F(704451932, 10**9)
    _, q = candidate(r)
    g = tuple(p/v for p, v in zip(TARGET, q))
    primal = sum(p*v for p, v in zip(TARGET, g))
    upper_eigenvalue = primal+F(1, 10**14)
    # Columns 1, chi_1, chi_2 have squared norm 4 in counting measure.
    matrix = [[4*upper_eigenvalue*(i == j)-sum(v*v*sign(i ^ j, e) for e,v in enumerate(g))
               for j in (0, 1, 2)] for i in (0, 1, 2)]
    (a, b, c), (_, d, e), (_, _, f) = matrix
    minors = (a, a*d-b*b, a*(d*f-e*e)-b*(b*f-e*c)+c*(b*e-d*c))
    assert all(v > 0 for v in minors)
    dual = 2*primal-upper_eigenvalue
    assert F(1103782214428, 10**12) < dual <= primal < F(1103782214429, 10**12)
    zero_cap = 4*sum(p*p for p in TARGET)
    assert zero_cap == F(12769,4096) and 1 < dual <= primal < zero_cap
    return q, dual, primal


def positive_joint_law():
    # Each private label z is fair. The first raw bit equals z with chance 15/16.
    # Both other raw bits are independent fair bits, so each two-row error has 64 lifts.
    r = F(704451932, 10**9)
    f, q = candidate(r)
    target_mass = proposed_mass = raw_cost = F(0)
    atoms = blocks = 0
    for z, zz in product(range(2), repeat=2):
        table = {}
        for y, yy in product(range(8), repeat=2):
            err, err2 = (y & 1) ^ z, (yy & 1) ^ zz
            e = err + 2*err2
            p_native = F(1 if err else 15, 128)*F(1 if err2 else 15, 128)
            proposal = q[e]/64
            assert p_native == TARGET[e]/64 and p_native > 0 and proposal > 0
            table[y, yy] = f[e]
            target_mass += p_native
            proposed_mass += proposal
            raw_cost += p_native**2/proposal
            atoms += 1
        for m, mm in product(range(1,8), repeat=2):
            assert sum(v*sign(m,y)*sign(mm,yy) for (y,yy),v in table.items()) == 0
            blocks += 1
    assert target_mass == proposed_mass == 1
    assert raw_cost == sum(p*p/v for p,v in zip(TARGET,q))
    return atoms, blocks


def nonsymmetric_support():
    # Fix two identical private labels. The event asks if the first raw bits differ.
    # The symmetric degree-one basis includes arbitrary dependence on the other raw bits.
    gram = [[0]*8 for _ in range(8)]
    mass = hit = 0
    for y, yy in product(range(8), repeat=2):
        phi = [1, *(sign(m, y)+sign(m, yy) for m in range(1, 8))]
        ch = sign(1,y)*sign(1,yy)
        for i,j in product(range(8), repeat=2):
            gram[i][j] += ch*phi[i]*phi[j]
        anti = sign(1,y)-sign(1,yy)
        mass += anti**2
        hit += (ch == -1)*anti**2
    assert gram == [[128*int(i == j == 1) for j in range(8)] for i in range(8)]
    assert hit == mass > 0
    return F(1,2), F(hit,mass)


def finite_deficit_checks():
    # The two equal raw halves have target odds 1:16; 4 and 1 are their sqrt weights.
    a, bound = F(7, 10), F(10017, 10000)
    low, high = F(7653, 10000), F(10692, 10000)
    assert all(a*d*d < bound for d in (low, high))
    assert sum((1-a)*d*d/(2*(bound-a*d*d)) for d in (low,high)) <= 1
    mean = (low+16*high)/17
    kappa = 1-F((1+4)**2, 2*(1+16))
    mgf = 1+kappa*(1/a-1)
    assert mean**2 <= (low**2+16*high**2)/17 <= bound*mgf
    for deficit in range(12):
        cap = 11-deficit
        assert (mean**2/bound)**40 * a**cap > (1/a)**deficit
    return kappa, 12


if __name__ == "__main__":
    _, lower, upper = rational_certificate()
    print("One-query rational primal-dual bracket inside (1.103782214428, 1.103782214429); gap", upper-lower)
    print("Positive complete atoms and forbidden two-row amplitudes", positive_joint_law())
    print("Best symmetric and unrestricted one-query hit probabilities", nonsymmetric_support())
    print("Finite positive tilt and near-critical budget checks", finite_deficit_checks())
