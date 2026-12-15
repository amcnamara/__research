"""Simultaneous row/column bounds from an opposite shift, and silent controls.

Run with NumPy, alongside checking_the_two_strip_identity_with_a_singular_receiver.
The matrix integrals are numerical tests. The estimates in the note use Plancherel.
"""
from math import ceil, cos, exp, log, pi, sin, sqrt
import numpy as np

from checking_the_two_strip_identity_with_a_singular_receiver import (
    blocks, channel, dag, fixture, op, records,
)


def grid(n, L, parts):
    x, a = np.polynomial.legendre.leggauss(n)
    b = (x[None, :] + np.arange(1-parts, parts, 2)[:, None]).ravel()
    return (b * L/parts, np.tile(a*L/parts, parts))


def kernel(T, L):
    # The squaring is analytic. Absolute values are only imposed on the faces.
    s, a = grid(24, L, max(4, ceil(2*L)))
    h = np.exp(-4*(T[:, None]-s)**2) @ (2/sqrt(pi)*a*np.cos(pi*s/(2*L)))
    return h*h/L


def density_test():
    for L in (1.5, 3., 8., 16.):
        t, a = grid(18, L+4, 4*ceil(L+4))
        x = 2*pi*L
        main = kernel(t, L).real
        mass = a @ main
        face = a @ abs(kernel(t+.25j, L))
        cost = a @ (np.cosh(2*pi*t)*main)
        d = pi**2/(32*L**2)
        h = exp(pi*pi/4)*np.sinh(x)/(x*(1+4*L**2))
        assert 1-d < mass < face < 1 and cost < h
        # Independent Fourier quadrature of the two masses.
        v, w = grid(24, 28., 12*ceil(L))
        transform = sqrt(L/(2*pi)) * (np.sinc(.5+L*v/pi) + np.sinc(.5-L*v/pi))
        spectrum = transform**2 * np.exp(-v*v/8)
        assert abs(w@spectrum - mass) < 2e-11
        assert abs(w@(spectrum*np.cosh(v/2))-face) < 2e-11
        print("L", L, "center and edge", mass, face, "scaled loss", (1-mass)/d,
              "tilted mass / cap", cost/h)


def integrate(psi, gates, eps, n, L):
    data, C = records(psi, gates)
    W = gates[2] @ gates[1] @ gates[0]
    t, a = grid(n, L+4, 20)
    maps = []
    wrong = []
    face_norms = []
    for side in (0, 1, -1):
        z = t + .25j*side
        weights = a*kernel(z, L)
        acc = np.zeros((8, 8), complex)
        rect = np.zeros_like(acc)
        rows = np.zeros((2, 2), complex)
        cols = np.zeros((2, 2), complex)
        if side == -1:
            rows = np.zeros((4, 4), complex)
            cols = np.zeros((4, 4), complex)
        for v, w in zip(z, weights):
            times = (.25j+v, .25j-v)
            T = channel(gates, data, *times, eps)
            acc += w*T
            rect += abs(w)*T
            if side:
                A, B = blocks(data, gates, times, eps)
                if side == 1:
                    rows += abs(w)*sum(x@dag(x) for x in A)
                    cols += abs(w)*sum(dag(y)@y for y in B)
                else:
                    rows += abs(w)*sum(y@dag(y) for y in B)
                    cols += abs(w)*sum(dag(x)@x for x in A)
        if side:
            mass = np.sum(abs(weights))
            assert mass < 1
            assert op(rows - mass*np.eye(len(rows))) < 4e-10
            assert op(cols - mass*np.eye(len(cols))) < 4e-10
            face_norms.append(sqrt(op(rows)*op(cols)))
        maps.append(acc)
        wrong.append(rect)
    gap = max(op(m-maps[0]) for m in maps[1:])
    bad = min(op(m-maps[0]) for m in wrong[1:])
    # The diagonal derivative uses the actual input against regularized marginals.
    D = 0
    for record in data:
        for s, r in zip((1, -1, -1, 1), record):
            e = np.linalg.eigvalsh(r)
            D += s*(e@np.log((1-eps)*e + eps/len(e)))
    x = 2*pi*L
    d = pi**2/(32*L**2)
    h = exp(pi*pi/4)*np.sinh(x)/(x*(1+4*L**2))
    loss = 1-np.vdot(W@psi, maps[0]@psi).real
    center = 1-np.vdot(W@psi, channel(gates, data, .25j, .25j, eps)@psi).real
    assert center <= D/pi + 5e-12
    assert loss < d + 2*h*D/pi
    assert gap < 5e-10 and bad > .001
    print("three sends", "C", C, "derivative", D, "center", center,
          "loss", loss, "edge", max(face_norms), "gap", gap, "wrong phase", bad)
    return maps[0], loss, C


def direct():
    psi, gates = fixture()
    assert op(gates[1]@gates[0]-gates[0]@gates[1]) > .5
    # Same isometric gates, increasingly weak reference and singular data.
    for j, eps, n in ((0, 1e-3, 20), (13, 1e-9, 40)):
        trial = psi.copy()
        trial[:, 1] *= 2.**-j
        trial /= np.linalg.norm(trial)
        T, loss, C = integrate(trial, gates, eps, n, 2.)
        if j:
            assert 0 < C < 1e-5 and loss < .08
        # Check the two matching corners of the trace-unit Hermitian test.
        rho = trial@dag(trial)
        W = gates[1] @ gates[0]
        Z = np.zeros_like(T)
        M = np.block([[Z, rho @ dag(W)], [W @ rho, Z]])/2
        K = np.block([[Z, dag(T)], [T, Z]])
        assert abs(np.linalg.norm(M, ord="nuc")-1) < 1e-12
        assert abs(np.trace(M @ K)-(1-loss)) < 1e-12


def catalyst(d, m):
    # Both sides carry their tag coherently. On 0 return the original layers.
    # On 1 convert a rank d**k pair into a rank d**(k-1) pair times rank d.
    # The input at k=0 takes a separate port orthogonal to the target.
    widths = [d**k for k in range(m+1)]
    amp = np.sqrt(2/(m+2))*np.sin(pi*np.arange(1, m+2)/(m+2))
    eta = np.repeat(amp/np.sqrt(widths), widths)
    offsets = np.cumsum([0]+widths)
    r = len(eta)
    assert abs(eta@eta-1) < 1e-12
    # Store diagonal bipartite amplitudes by one index. Tags make the two maps
    # orthogonal even on superpositions, retaining the untouched tag reference.
    perm = [d*r]
    for k in range(1, m+1):
        perm.extend(d*offsets[k-1]+v for v in range(widths[k]))
    assert len(set(perm)) == r and min(perm) >= 0 and max(perm) == d*r
    true = np.zeros((2, d*r+1))
    got = np.zeros_like(true)
    true[0, :d*r:d] = eta
    got[0, :d*r:d] = eta
    true[1, :d*r] = np.repeat(eta/sqrt(d), d)
    got[1, perm] = eta
    err = np.linalg.norm(true-got)/sqrt(2)
    assert abs(err*err - (1-cos(pi/(m+2)))) < 1e-12
    # Use an available output index for the flat comparison instead.
    perm[0] = d*offsets[m]
    assert len(set(perm)) == r and max(perm) < d*r
    flat = np.full(r, 1/sqrt(r))
    assert abs(flat @ (np.repeat(flat/sqrt(d), d)[perm]) - 1/sqrt(d)) < 1e-12
    print("d, depth, rank", d, m, r, "error", err, "flat floor", sqrt(1-1/sqrt(d)))


def calibrate():
    # Natural logarithm of the reciprocal information. Cancel the exponential
    # factors symbolically before evaluating to avoid floating point overflow.
    for bits in (32, 64, 128, 256, 1024, 4096):
        x = bits*log(2)
        delta = pi**4/(8*x*x) + 2*log(2)*exp(pi*pi/4)*(1-exp(-2*x))/(pi*x*(1+(x/pi)**2))
        n = ceil(2/delta)
        bound = sqrt(4*delta*(1+log(n))+8/n)
        # Also sum just the odd powers before bounding the tail by 4/n.
        front = sum((2/pi*(1/j+1/(j+2)))**2*min(2, j*delta)
                    for j in range(1, n+1, 2))
        sharper = sqrt(2*front + 8/n)
        assert sharper < bound
        print("C=2^-", bits, "loss cap", delta, "vector bounds", bound, sharper)
        if bits == 256:
            assert bound < .13
        if bits == 4096:
            assert bound < .01
    # Rare actual qubit delivery. On an active flag the untouched reference
    # has no correlation with Bob before delivery. Any silent strategy leaves
    # I/2 tensor rho_B, whose overlap squared with the Bell test is exactly 1/4.
    bell = np.eye(2).ravel()/sqrt(2)
    for s in (0, .01, .4, 1):
        u = np.array([1, 1j])/sqrt(2)
        rho = (1-s)*np.outer(u, u.conj()) + s*np.eye(2)/2
        assert abs(np.vdot(bell, np.kron(np.eye(2)/2, rho)@bell)-.25) < 1e-12
    for p in (1, .25, 2**-10):
        assert abs(2-2*((1-p)+p/2) - p) < 1e-12
    print("active no-message overlap at most", .5, "half-information per active", 1)


if __name__ == "__main__":
    density_test()
    direct()
    catalyst(2, 4)
    catalyst(2, 13)
    catalyst(3, 8)
    calibrate()
