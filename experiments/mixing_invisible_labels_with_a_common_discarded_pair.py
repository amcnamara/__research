"""Controls for a single shared Schmidt budget and a common free final state.

All vector errors compare pure states with the complete referee retained.
Python 3 and NumPy, run from the repository root.
"""
from fractions import Fraction
from math import comb, factorial, log, pi, sqrt

import numpy as np
from numpy.linalg import norm

from returning_a_shared_pair_after_matching_log_moments import dyadic, match


def direct():
    # Input label amplitudes sqrt(1/5), sqrt(4/5). The two auxiliaries have
    # ranks 2 and 8. Output rank one at each label. Referee rays can overlap.
    p = np.array([.2, .8])
    b, a = np.sqrt(p), np.sqrt([.1]*10)
    for k in (10, 14, 17):
        d, h = 2**k, (k+1)*log(2)
        x = np.arange(1, d+1)
        v = np.sin(pi*np.log(x)/log(d))/np.sqrt(x)
        v /= norm(v)
        reports = []
        for u in b, a:
            # Common prior b times v, common output u times v.
            errors = [match(v, np.kron(np.ones(i)/sqrt(i), b), u) for i in (2, 8)]
            e = sqrt(p @ np.square(errors))
            reports.append(h*e/pi)
        # Direct projection onto the game target. Equal labels are recovered
        # and the referee overlaps each ray with itself. Amplitudes add.
        actual = np.zeros(16*d)
        for w, n in zip(p, (2, 8)):
            x = np.sort(np.kron(np.kron(np.ones(n)/sqrt(n), b), v))[::-1]
            actual[:len(x)] += w*x
        assert abs(norm(actual)-sqrt(actual@actual)) < 2e-14
        score = actual@actual
        assert score >= (1-e*e/2)**2-1e-13
        assert abs(np.sort(np.kron(a, v))[::-1]@actual[:10*d]-(1-e*e/2)) < 1e-13
        print("rank", 2*d, "scaled clean and free", *("%.9f" % z for z in reports),
              "win %.10f" % score)
    assert 1.665 < reports[0] < 1.666 and .535 < reports[1] < .536
    print("predicted limits", sqrt(7.4)*log(2), .8*log(2))
    # When rays coincide the two labels merge. Then a and b literally switch
    # sides, so the nonzero fixed-label expression ceases to apply.
    assert match([1.], np.kron(a, b), np.kron(b, a)) == 0


def mix(p, laws):
    return [(l+j, m/(1 << j)) for j, u in zip(p, laws) for l, m in u]


def product(u, w):
    return [(i+j, a*b) for i, a in u for j, b in w]


def moments(u, r):
    assert sum(m for _, m in u) == 1
    return [sum(m*l**j for l, m in u) for j in range(r+1)]


def center():
    # Exact log2 moments. One common bit of entanglement is consumed even
    # when the first varying cumulant is of arbitrarily high order.
    unit = [(0, Fraction(1))]
    bit = [(1, Fraction(1))]
    p = (1, 2, 2)
    for r in range(1, 25):
        u, w = dyadic(r)
        alpha = [product(bit, v) for v in (u, w, unit)]
        beta = [w, u, unit]
        a, b = mix(p, alpha), mix(p, beta)
        d = Fraction((-1)**r*factorial(r), 2**(r-1))
        for i, c in enumerate((d, -d, 0)):
            x = moments(product(alpha[i], b), r)
            y = moments(product(beta[i], a), r)
            assert x[:-1] == y[:-1] and x[-1]-y[-1] == c-d/4
            # The lower-bound completion replaces just this beta factor.
            z = [beta[j] if j != i else alpha[j] for j in range(3)]
            s = moments(product(product(z[0], z[1]), z[2]), r)
            if i == 0:
                first = s
            assert s[:-1] == first[:-1] and s[-1]-first[-1] == c-d
    print("24 exact centered orders, three labels of unequal weights")


def adj(a):
    return a.conj().T


def join(xs):
    out = np.zeros(tuple(map(sum, zip(*(x.shape for x in xs)))), complex)
    i, j = 0, 0
    for x in xs:
        m, n = x.shape
        out[i:i+m, j:j+n] = x
        i, j = i+m, j+n
    return out


def unitary(g, t):
    a, u = np.linalg.eigh(g)
    return (u*np.exp(1j*t*a)) @ adj(u)


def functional(a, f):
    d, u = np.linalg.eigh(a)
    assert min(d) > 0
    return (u*f(d)) @ adj(u)


def check_phases():
    for time in (0., .2, 1., 100.):
        x = np.r_[0., 2.**np.arange(-480, 1, 4), .9999999]
        phase = np.exp(2j*time*np.log(x, where=x>0, out=np.zeros_like(x))) * (x>0)
        lhs = x[:, None] * np.abs(phase[:, None]-phase)
        assert np.max(lhs-(2+2*time)*np.abs(x[:, None]-x)) < 2e-14


def model(q, laws, c, t):
    # Two full-rank, noncommuting reduced referee states on the same qubit.
    # Rows of x are Alice. Columns are Bob and referee. The zero summand
    # is unused local padding. We evaluate every power before any rotation.
    w = [np.diag(np.sqrt([.2, .8])),
         np.diag(np.sqrt([.45, .55])) @ np.array([[1, 1j], [1j, 1]])/sqrt(2)]
    assert norm(np.diff([adj(b) @ b for b in w], axis=0)) > .4
    rho = [adj(b) @ b for b in w]
    assert norm(rho[0] @ rho[1]-rho[1] @ rho[0]) > .02
    x = [np.kron(np.diag(np.sqrt(p*v)), b) for p, v, b in zip(q, laws, w)]
    a = [b@adj(b) for b in w]
    h = [b@c@adj(b) for b in w]
    vs, powers = [], []
    for u, v in [(h, t), (a, -t)]:
        z = [functional(b, lambda d: d**(1j*v)) for b in u]
        vs.append(z)
        powers.append(join([np.kron(np.diag((p*l)**(1j*v)), e)
                             for p, l, e in zip(q, laws, z)]+[np.zeros((2, 2))]))
    k = [u@v for u, v in zip(*vs)]
    poly_nodes = np.concatenate([np.linalg.eigvals(b) for b in k])
    coeff = np.linalg.solve(np.vander(poly_nodes, increasing=True), [1., 1., 0., 0.])
    n = sum(map(len, laws))
    X = join(x+[np.zeros((2, 2))])
    P = np.diag([1.]*(2*len(laws[0]))+[0.]*(2*len(laws[1])+2))
    A = X@adj(X)
    C = X @ np.kron(np.eye(n+1), c) @ adj(X)
    assert norm(powers[0] @ C @ adj(powers[0])-C) < 2e-14
    assert norm(powers[1] @ A @ adj(powers[1])-A) < 2e-14
    return X, P, powers, coeff


def recover(vs, coeff):
    k = vs[0]@vs[1]
    p = adj(k)@k
    out = coeff[0]*p
    for a in coeff[1:]:
        p = p@k
        out += a*p
    return out


def collision():
    # If the referee rays approach one another, swapping physical labels
    # can map the two input ranks to the matching target ranks.
    for angle in (0., .005, .05, .5):
        rays = np.array([[1., 0.], [np.cos(angle), np.sin(angle)]])
        sources = [np.diag(np.r_[1., 0., 0., 0., 0.]), np.diag(np.r_[0., .5, .5, .5, .5])]
        X = np.einsum("lab,lr->abr", sources, rays)/sqrt(2)
        Y = np.einsum("lab,lr->abr", sources, rays[::-1])/sqrt(2)
        # Y is expressed after matching the output summand of equal rank.
        assert abs(norm(X-Y)-2*np.sin(angle/2)) < 1e-14
        assert abs(np.vdot(X, Y)**2-np.cos(angle)**2) < 1e-14
        print("swapped ranks, angle", angle, "error %.8f" % norm(X-Y))


def rotated():
    rng = np.random.default_rng(1719)
    c = np.array([[1., .2j], [-.2j, 2.]])
    q = [.3, .7]
    t = 2.
    leak, quad, rel = [], [], []
    for tail in (1/16, 2.**-24, 2.**-80):
        # Input contains an extra factor with probabilities .75, .25.
        # It is absorbed by the common final pair on the output side.
        s = np.array([1-tail, tail])
        et = np.kron([.75, .25], s)
        laws = [np.kron(a, et) for a in ([1.], [.8, .2])]
        X, P, vs, co = model(q, laws, c, t)
        assert norm(recover(vs, co)-P) < 2e-11
        n = len(X)
        a = X@adj(X)

        def rot(t, m):
            g = rng.normal(size=(m, m))+1j*rng.normal(size=(m, m))
            return unitary((g+adj(g))/sqrt(4*m), t)

        for scale in (.1, .01, .001, .0001, .00001):
            for _ in range(4):
                U = rot(scale, n)
                V = np.kron(rot(scale, n//2), np.eye(2))
                Y = U @ X @ adj(V)
                Q = U @ P @ adj(U)
                aligned = [U @ v @ adj(U) for v in vs]
                assert norm(recover(aligned, co)-Q) < 3e-11
                e = norm(X-Y)
                rel.append(norm((P-Q)@X)/e)
                for x, y in zip(vs, aligned):
                    assert norm((x-y)@X) <= 20*e
                # Log test evaluated in the exact eigenbases, extending by zero.
                lam = a.diagonal().real
                z = -np.log(lam, out=np.zeros_like(lam), where=lam>0)/7
                f = np.diag(lam*np.cos(z))
                df = np.diag(np.where(lam > 0, np.cos(z)+np.sin(z)/7, 0))
                g = U @ f @ adj(U)
                leakage = abs(np.trace((P-Q)@g))
                assert leakage <= norm((P-Q)@Y)**2 + 1e-14
                leak.append(leakage/e**2)
                first = 2*np.vdot(P@df@X, Y-X).real
                residue = abs(np.trace(P@(g-f)).real-first)
                quad.append(residue/e**2)
    print("rotations", len(rel), "max weighted gap, leakage, Taylor ratios",
          *("%.7g" % max(w) for w in (rel, leak, quad)))
    assert max(rel) < 2 and max(quad) < 3 and max(leak) < 1


if __name__ == "__main__":
    check_phases()
    direct()
    center()
    rotated()
    collision()
