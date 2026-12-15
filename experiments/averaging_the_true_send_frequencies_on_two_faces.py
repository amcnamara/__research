"""Independent spectral evaluation with coherent repeated use of one variable.

The matrices act on three live qubits. The separate reference columns never
enter any gate. All arithmetic here is numerical, including the limit tests.
"""
from itertools import product
from math import cosh, log, pi, sin, sinh, sqrt, tan, tanh

import numpy as np

from checking_the_two_strip_identity_with_a_singular_receiver import (
    I, R, channel, dag, fixture, op, records)


def spec(a):
    val, columns = np.linalg.eigh(a)
    for p, v in zip(val, columns.T):
        assert p > -1e-13
        yield (float(p) if p > 1e-13 else 0.), np.outer(v, v.conj())


def pair(small, big, eps, canonical, left):
    # Each term on the sender is (P_a x I) P_am. For the receiver reverse
    # the projector order as well as the local wire order.
    for (a, u), (b, v) in product(spec(small), spec(big)):
        M = np.kron(u, I) @ v if left else v @ np.kron(I, u)
        if not a and b:
            assert op(M) < 1e-12
            continue
        if eps:
            x, y = a*(1-eps)+eps/2, b*(1-eps)+eps/4
        elif a and b:
            x, y = a, b
        elif not a and not b and canonical:
            x, y = 2, 1
        else:
            continue
        yield log(x/y), M


def spectra(records, eps=0., canonical=False):
    parts = []
    for i, (a, am, mb, b) in enumerate(records):
        S = pair(a, am, eps, canonical, True)
        D = pair(b, mb, eps, canonical, False)
        freq, coeff = [], []
        for (f, x), (g, y) in product(S, D):
            z = np.kron(I, y) @ np.kron(x, I)
            freq.append(f+g)
            coeff.append(R @ z @ R if i % 2 else z)
        parts.append((np.asarray(freq), np.stack(coeff)))
    return parts


def transform(w, L):
    # The even function g has removable value 1 at zero.
    def g(x):
        return np.divide(x, np.tanh(x), out=np.ones_like(x), where=x != 0)
    return (.5*(g(.5*w+L)+g(.5*w-L))-g(.5*w))/(L/tanh(L)-1)


def average(parts, gates, law, independent=False):
    # The first and last sends have the SAME Fourier variable. Combine
    # their frequencies before multiplying by the transform.
    (x, A), (y, B), (z, D) = parts
    middle = gates[1] @ np.einsum('i,ikl->kl', law(y), B) @ gates[0]
    joint = (np.outer(law(z), law(x)) if independent
             else law(z[:, None]+x[None, :]))
    return gates[2] @ np.einsum('ab,aij,jk,bkl->il', joint, D, middle, A,
                                 optimize=True)


def evaluate(part, t):
    f, c = part
    return (np.exp(1j*np.outer(t, f)) @ c.reshape(len(f), -1)).reshape(-1, 8, 8)


def quadrature(L, upper):
    m = 64
    z = np.arange(-7*m, 7*m+1)/m + (.5j if upper else 0j)
    h = np.divide(np.sin(L*z), np.sinh(pi*z),
                  out=np.full_like(z, L/pi), where=z != 0)
    c = (pi/(m*(L/tanh(L)-1)))*h*h
    mass = (cosh(L)-L/sinh(L))/(L/tanh(L)-1) if upper else 1
    assert abs(abs(c).sum()-mass) < 1e-11
    return z, c


def contours(parts, gates, L):
    for u, v in product((0, 1), repeat=2):
        z, a = quadrature(L, u)
        w, b = quadrature(L, v)
        mid = np.einsum('t,tij->ij', b, evaluate(parts[1], w))
        t = evaluate(parts[2], z) @ gates[1] @ mid @ gates[0] @ evaluate(parts[0], z)
        yield gates[2] @ np.einsum('t,tij->ij', a, t)


def coefficient(L):
    x = 1.4
    for _ in range(8):
        x -= (tan(x)-4*x)/(tan(x)**2-3)
    y = x/(sqrt(3)*L)
    A = 2*pi*(4/3)*sin(x)**2/((L/tanh(L)-1)*sin(2*pi*y))
    return y, A, 4*log(2)*A*A*tan(pi*y)/pi


def scalar_tests(W, psi, c, parts, gates, L, T):
    # Lower-edge Poisson average. This is a subprobability kernel.
    y, A, mult = coefficient(L)

    def lower(x):
        return np.divide(np.sinh((.5-y)*x), np.sinh(.5*x),
                         out=np.full_like(x, 1-2*y), where=x != 0)

    def dot(U):
        return np.vdot(W @ psi, U @ psi).real

    loss = np.linalg.norm((T-W) @ psi)**2
    f = 1-dot(T)
    h = 1-dot(average(parts, gates, lambda x: np.exp(-x*y)))
    p = (1-2*y)**2-dot(average(parts, gates, lower))
    assert loss <= 2*f+1e-10 and f <= A*A*p+1e-10
    assert p <= h+1e-10 and h <= tan(pi*y)/pi*(2*log(2)*c)+1e-10
    assert loss <= mult*c+1e-10
    return loss


def run(psi, gates, L):
    data, c = records(psi, gates)
    W = gates[2] @ gates[1] @ gates[0]
    vals = []
    for eps, canonical in ((1e-5, True), (0., True), (0., False)):
        parts = spectra(data, eps, canonical)
        if eps:
            z, w = .17+.39j, -.5+.1j
            a, b, d = [evaluate(p, [t])[0] for p, t in zip(parts, [z, w, z])]
            assert op(gates[2] @ d @ gates[1] @ b @ gates[0] @ a
                      - channel(gates, data, z, w, eps)) < 1e-9
        law = lambda x: transform(x, L)
        T = average(parts, gates, law)
        vals.append(T)
        assert op(T) < 1+1e-11
        delta = max(op(T-S) for S in contours(parts, gates, L))
        assert delta < 2e-9
        if not eps:
            zero = average(parts, gates, np.ones_like)
            assert np.linalg.norm((W-zero) @ psi) < 1e-10
            deriv = []
            for j in (-1, 1):
                h = 1e-5
                t = average(parts, gates, lambda x: np.exp(-x*j*h))
                deriv.append(1-np.vdot(W @ psi, t @ psi).real)
            assert abs((deriv[1]-deriv[0])/(2*h)-2*log(2)*c) < 1e-8
            loss = scalar_tests(W, psi, c, parts, gates, L, T)
            err = op(T-average(parts, gates, law, independent=True))
            if c > 0 and L == 4:
                assert err > .15
            print('L', L, 'null fill', canonical, 'contour %.3g loss %.8f separate %.6f'
                  % (delta, loss, err))
    return vals


def flags():
    # A and B are flags, M the left-hand quantum memory. The old
    # independent fair flags pass with the given four probabilities.
    retain = np.array([.5, 1., 0., .25])
    mu = retain/retain.sum()
    advice = np.array([[1, 0], [1, 1], [0, 1], [1, 1j]], complex)
    advice /= np.linalg.norm(advice, axis=1)[:, None]
    psi = np.zeros((8, 4), complex)
    J = []
    for w, (a, b) in enumerate(product(range(2), repeat=2)):
        embedding = np.eye(8)[:, [4*a+b, 4*a+2+b]]
        psi[:, w] = sqrt(mu[w])*(embedding @ advice[w])
        J.append(embedding)
    assert np.isclose(np.linalg.norm(psi), 1)
    _, gates = fixture()
    schedules = [gates, [dag(gates[0]), dag(gates[1]), np.eye(8)]]
    # In GF(4) all nonzero elements cube to one. Each of the two characters
    # on these values occurs twice for the uniform full question.
    signs = np.array([[1, 1, 1, 1], [1, -1, -1, -1]])
    X = np.array([[0, 1], [1, 0]], complex)
    Y = np.array([[0, -1j], [1j, 0]], complex)
    Z = np.diag([1, -1])
    obs = [np.kron(X, np.kron(Y, Z)), np.kron(Y, np.kron(X, X))]
    blocks = []
    L = 4
    for k, (sch, O) in enumerate(zip(schedules, obs)):
        data, cost = records(psi, sch)
        assert np.linalg.matrix_rank(data[0][1]) == 3
        parts = spectra(data)
        T = average(parts, sch, lambda x: transform(x, L))
        contours_out = list(contours(parts, sch, L))
        U, V = contours_out[2], contours_out[1]
        assert max(op(A-T) for A in contours_out) < 1e-9
        A = dag(V) @ O @ U
        assert op(A-dag(T) @ O @ T) < 1e-9
        blocks.append(A)
        W = sch[2] @ sch[1] @ sch[0]
        signed = psi @ np.diag(signs[k])
        exact = np.vdot(W @ signed, O @ W @ psi)
        test = sum(mu[w]*signs[k, w]*np.vdot(E @ u, A @ E @ u)
                   for w, (E, u) in enumerate(zip(J, advice)))
        error = np.linalg.norm((T-W) @ psi)
        assert abs(test-np.vdot(signed, A @ psi)) < 1e-10
        assert abs(test-exact) <= 2*error and error**2 <= cost*coefficient(L)[2]
    # A fresh flag projection is necessary inside each ordered product.
    sigma = np.array([[.75, .1j], [-.1j, .25]])
    pairs = np.zeros((2, 2), complex)
    stale = 0
    direct = 0
    for w, E in enumerate(J):
        P, Q = [signs[k, w]*dag(E) @ B @ E for k, B in enumerate(blocks)]
        direct += mu[w]*np.trace(sigma @ (P+Q) @ (P+Q))/4
        for i, j in product(range(2), repeat=2):
            pairs[i, j] += mu[w]*np.trace(sigma @ (P, Q)[i] @ (P, Q)[j])
        Z0 = sum(signs[k, w]*A for k, A in enumerate(blocks))/2
        stale += mu[w]*np.trace(sigma @ dag(E) @ Z0 @ Z0 @ E)
    assert abs(pairs.mean()-direct) < 1e-10 and op(pairs-dag(pairs)) < 1e-9
    print('flags', retain.mean(), 'ordered', pairs[0, 1], 'moment', direct.real, 'stale', stale.real)
    assert abs(pairs[0, 1].imag) > 1e-6 and abs(stale-direct) > .01


if __name__ == '__main__':
    state, gates = fixture()
    for width in (4, 8, 12):
        B = (cosh(width)-width/sinh(width))/(width/tanh(width)-1)
        y, A, m = coefficient(width)
        u = np.linspace(.0001, 1.0, 10000)
        numer = np.sin(u*width)**2*(1+(sin(pi*y)/np.sinh(pi*u))**2)
        exact = 2*pi*numer.max()/((width/tanh(width)-1)*sin(2*pi*y))
        assert exact <= A
        print("width", width, "upper mass %.9f ratio %.9f bound %.9f cost %.9f" %
              (B, exact, A, m))
        smoothed, limit, support = run(state, gates, width)
        assert op(limit-support) < 1e-12
    state = np.eye(8, dtype=complex)[:, :1]
    _, limit, support = run(state, [np.eye(8)]*3, 6)
    print('different null completions', op(limit-support))
    assert op(limit-support) > .96
    flags()
