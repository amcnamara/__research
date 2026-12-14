"""Density matrices for an uneven positive Gibbs path and an attenuated readout."""
from math import sqrt, exp, cosh, sinh, log, atan, atan2, pi
from itertools import product
import numpy as np


def state(E, beta):
    w = np.exp(-beta*(E-min(E)))
    return np.sqrt(w/w.sum())


def adj(A):
    return A.T.conj()


def pure(v):
    return np.outer(v, v.conj())


def norm(A):
    return float(abs(np.linalg.eigvalsh(A)).sum())


def create(E, beta, event):
    # Bit flips on three bits, otherwise neighbors on a ring with lazy Metropolis rule. Build a
    # complete row loader by reflections on the work basis at each site.
    n = len(E)
    p = np.zeros((n, n))
    for i in range(n):
        moves = tuple(i ^ b for b in (1, 2, 4)) if n == 8 else ((i-1) % n, (i+1) % n)
        for j in moves:
            p[i, j] = min(1, exp(-beta*(E[j]-E[i])))/(2*len(moves))
        p[i, i] = 1-p[i].sum()
    psi = state(E, beta)
    flow = sum(psi[i]**2*p[i, j] for i, j in product(range(n), repeat=2) if event[i] and not event[j])
    inject = np.eye(n*n)[:, ::n]
    load = np.eye(n*n)
    for i, row in enumerate(p):
        v = np.eye(n)[0]-np.sqrt(row)
        if v@v:
            u = slice(i*n, i*n+n)
            load[u, u] -= 2*pure(v)/(v@v)
    assert np.allclose((load@inject).reshape(n, n, n).sum(axis=2), np.sqrt(p))
    swap = np.eye(n*n).reshape(n, n, n*n).swapaxes(0, 1).reshape(n*n, n*n)
    U = load.T@swap@load@(2*inject@inject.T-np.eye(n*n))
    assert np.max(abs(U.T@U-np.eye(n*n))) < 1e-12
    return U, inject, flow


def control(U, eta):
    # Two controls, three signed directions and a nonunit yes effect.
    H = np.array([[1, 1], [1, -1]])/sqrt(2)
    V = np.diag([1, 1j, -1j, 1])@np.kron(H, H)
    d = len(U)
    I = np.eye(d)
    M = np.kron(V, I)
    for gates in ((U, I, U.T, I), (I, U, I, U.T), (I, U.T, U, I)):
        D = np.zeros_like(M)
        for i, W in enumerate(gates):
            D[i*d:(i+1)*d, i*d:(i+1)*d] = W
        M = np.kron(V, I)@D@M
    # Project onto two orthogonal controls; attenuate before discarding.
    K = M[:, :d].reshape(4, d, d)
    R = np.array([[3, 4, 0, 0], [0, 0, 4, -3]])/5
    Y = np.tensordot(R, K, axes=1)
    Y[0] *= sqrt(eta)
    Y[1] *= sqrt(eta/2)
    assert np.linalg.eigvalsh(sum(adj(k)@k for k in Y)).max() <= 1+1e-12
    return Y


def step(E, A, m, b0, b1, eta):
    U, L, flow = create(E, b1, A)
    psi = state(E, b1)
    before = state(E, b0)
    mid = state(E, (b1+b0)/2)
    p, p0, pm = [v@(A*v) for v in (psi, before, mid)]
    r = p-pm
    d = sqrt(p*(1-p))
    t = r/d
    a = psi@before
    cur = psi@(E*psi)
    old = before@(E*before)
    s = b1-b0
    assert 0 < s <= 1/m+1e-12
    assert abs(p-2*pm+p0) <= s*(old-cur)/2+1e-12
    assert a >= 1/cosh(m*s/4)-1e-12 and abs(t) <= sinh(m*s/4)+1e-12
    D = L@((A-p)*psi)
    goal = L@psi
    u = L@before
    assert abs(np.linalg.norm(U@D-D)**2-2*flow) < 1e-12
    assert abs(D@u+r*a) < 1e-12
    Y = control(U, eta)
    rho = sum(k@pure(u)@adj(k) for k in Y)
    prob = np.trace(rho).real
    error = norm(rho-a*a*pure(goal))
    leak = prob-np.trace(L.T@rho@L).real
    h = goal@rho@goal
    hybrid = 3*sqrt(2*flow)
    assert abs(D@rho@goal+r*h) <= hybrid+1e-12
    assert abs(r)*a*a <= error+hybrid+1e-12
    Z = np.array([goal, D/d]).T
    witness = Z@np.array([[2*t, 1-t*t], [1-t*t, -2*t]])@Z.T
    assert abs(np.trace(witness@rho)) <= 2*(1+t*t)*hybrid/d+1e-10
    assert 2*abs(r)*a*a <= d*(1+t*t)*error+2*(1+t*t)*hybrid+1e-10
    cond = norm(rho/prob-pure(goal)) if prob > 0 else None
    projected = np.array([D@k@u+r*(goal@k@u) for k in Y])
    assert np.linalg.norm(projected) <= hybrid+1e-12
    return Y, a, error, (p-p0, r, prob, error, cond, leak, flow, hybrid, float(np.linalg.eigvalsh(rho)[-2]))


def sector(E, mask, b0, b1):
    e = E[mask]
    old = state(e, b0)
    new = state(e, b1)
    loss = -log(new@old)
    cap = (b1-b0)*(old@(e*old)-new@(e*new))/4
    assert -2e-14 <= loss <= cap+2e-14
    return loss


def angle(E, A, b):
    v = state(E, b)
    return atan2(np.linalg.norm(A*v), np.linalg.norm((1-A)*v))


def path(E, A, m, grid, eta):
    # Propagate all yes outcomes on retained work and compare to the
    # per-step sum on fresh exact inputs. Do not normalize after a step.
    insert = np.eye(len(E)**2)[:, ::len(E)]
    running = pure(insert@state(E, grid[0]))
    target_prob = 1.
    total = weighted = charged = loss = 0.
    lam = m*max(np.diff(grid))
    for i, (lo, hi) in enumerate(zip(grid, grid[1:])):
        Y, a, err, stats = step(E, A, m, lo, hi, eta)
        p = angle(E, A, hi)
        d = np.sin(p)*np.cos(p)
        delta1 = sector(E, A == 1, lo, hi)
        delta0 = sector(E, A == 0, lo, hi)
        old = angle(E, A, lo)
        prev = state(E, lo)
        new = state(E, hi)
        tilted = atan2((A*prev)@new/np.sin(p), ((1-A)*prev)@new/np.cos(p))
        assert abs(tilted-old) <= abs(delta1-delta0)/2+1e-12
        assert abs(atan(stats[1]/d)-(p-tilted)) < 1e-10
        loss += (delta1+delta0)/2
        charge = err+2*stats[7]/d
        assert charge >= 2*abs(p-tilted)/cosh(lam/4)**4-1e-11
        charged += charge
        total += err
        weighted += target_prob*err
        target_prob *= a*a
        running = sum(k@running@adj(k) for k in Y)
        discrepancy = norm(running-target_prob*pure(insert@new))
        assert discrepancy <= weighted+1e-11
    assert loss <= lam/4+1e-11
    travel = abs(angle(E, A, grid[-1])-angle(E, A, grid[0]))
    assert charged >= 2*(travel-lam/4)/cosh(lam/4)**4-1e-10
    print('path', len(grid)-1, 'lambda, tilt loss, sum, weighted, final, ideal, actual',
          *(f'{x:.9g}' for x in (lam, loss, total, weighted, discrepancy, target_prob, running.trace().real)))


def frozen(splits):
    # Two sectors of energies 0 and m with multiplicities 1 and 2^40.
    # Identity walk. beta runs from 0 to 80 log(2)/m.
    grid = np.linspace(0, 80*log(2), splits+1)
    phi = np.arctan(np.exp((grid-40*log(2))/2))
    lam = max(np.diff(grid))
    assert lam <= 1
    total = 0.
    for delta in np.diff(phi):
        a, b = np.cos(delta), np.sin(delta)
        t = b/a
        c = (1-t*t)/(1+t*t)**2

        def err(rate):
            return norm(rate*pure(np.array([a, -b]))-np.diag([a*a, 0.]))
        best = err(c)
        assert abs(best-2*t*a*a/(1+t*t)) < 1e-13
        assert best <= min(err(0.), err(1.), err(.75))+1e-13
        total += best
    travel = phi[-1]-phi[0]
    assert 2*travel/cosh(lam/4)**4-1e-9 <= total <= 2*travel+1e-9
    print('frozen', splits, 'sum, twice travel, pi', total, 2*travel, pi)
    return total


def main():
    E = np.array([0., 18., 20., 1., 17., 19.])
    A = np.array([1., 1., 0., 0., 0., 1.])
    grid = [1.25, 1.26, 1.30, 1.3125, 1.3375, 1.38]
    for pair in zip(grid, grid[1:]):
        stats = [step(E, A, 20, *pair, eta)[3] for eta in (1, .01, 0)]
        normal, thin, abort = stats
        assert abs(normal[4]-thin[4]) < 1e-11 and thin[3] > normal[3]
        assert abort[2] == 0 and abort[4] is None
        if pair[0] == grid[0]:
            for v in stats:
                print('first', 'prob, error, conditional, work, flow, disturbance, second eigenvalue',
                      *(f'{x:.8g}' if x is not None else '-' for x in v[2:]))
    path(E, A, 20, grid, 1.)
    rows = ((3, 0), (3, 1), (7, 0), (5, 1), (5, 0), (3, 0),
            (2, 0), (1, 0), (7, 0), (5, 1), (6, 1), (4, 1))
    fails = np.array([[(u & x).bit_count() % 2 != b for u, b in rows] for x in range(8)])
    E = fails.sum(axis=1).astype(float)
    A = (fails[:, :3].sum(axis=1) <= 1).astype(float)
    cuts = [(A*state(E, b))@state(E, b) for b in (0, .6, 3)]
    assert cuts[1] > cuts[0] > cuts[2]
    print('nonmonotone', *(f'{p:.9g}' for p in cuts))
    path(E, A, 12, np.cumsum([0.]+[1/30, 1/12, 1/30, 1/20, 1/24]*12+[1/20]*2), 1.)
    a, b, c = (frozen(k) for k in (56, 560, 5600))
    assert a < b < c and pi-c < 3e-5


if __name__ == '__main__':
    main()
