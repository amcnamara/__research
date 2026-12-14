"""Two uses of the public eighth-root score, with all outcomes retained.

Check obstruction scalars exactly and small physical densities numerically.
"""

from fractions import Fraction as F
from math import comb, isqrt, pi, sqrt

import numpy as np

from fresh_walk_work_and_classical_native_sat_passage import (
    COLD, HOT, EPS, root, sectors,
)
from which_record_survives_a_second_signed_sat_walk import (
    PAY, directions, loaded, problem,
)


def exact():
    a, b = HOT, COLD

    def nonsquare(q):
        assert isqrt(q.numerator)**2 != q.numerator

    def norm(w, x, lower):
        y = root(2*w*x)+(EPS if lower else 0)
        return root((w+x-y)/((1+x)*(1+w)))+(0 if lower else EPS)

    def mod(q):
        return q.numerator*pow(q.denominator, -1, 89) % 89

    def phase(W, f, i):
        z = (1+i)*pow(64, -1, 89) % 89
        d = (1-f*z)*pow(1+W*f*z, -1, 89) % 89
        D = (W-1)*(2*d*d-W*d**4)+(60*(1+W*W)-4*W)*d**3
        return d, D % 89

    assert 64**2 % 89 == 2 and 55**2 % 89 == 88
    assert 62**2 % 89 == mod(a/b)
    nonsquare(a/b)
    nonsquare(2*a/b)
    for w, f in ((a, 1), (b, 62)):
        gap = norm(w, a, True)-norm(w, b, False)
        assert gap > F(36, 10**6)
        nonsquare(900-118*w/(1+w*w))
        W = mod(w)
        d, D = phase(W, f, 55)
        e, E = phase(W, f, -55)
        obstruction = (e**89*D**30-d**89*E**30) % 89
        assert d*D*e*E*obstruction
        print('axis', w, 'cold gap >', f'{float(gap)-1e-15:.12g}',
              'mod 89', W, d, D, e, E, obstruction)


def double_check():
    # Four explicit syndrome directions. Each of 59 private spins
    # redraws one coordinate and the central spin toggles both.
    for weight in (HOT, COLD):
        w = float(weight)
        g, e = np.array([[1, sqrt(w)], [sqrt(w), -1]])/sqrt(1+w)
        gg = np.kron(g, g)
        b = np.column_stack(((np.kron(g, e)+np.kron(e, g))/sqrt(2), np.kron(e, e)))
        h = np.zeros((4, 4))
        for bit, count in ((1, 59), (2, 59), (3, 1)):
            for i in range(4):
                j = i ^ bit
                if j > i:
                    v = np.zeros(4)
                    v[i], v[j] = gg[j], -gg[i]
                    h += count*np.outer(v, v)/(v@v)
        center = np.array([sqrt(2*w), w-1])/sqrt(1+w*w)
        M = np.diag([59, 118])+np.outer(center, center)
        assert np.max(abs(h@b-b@M)) < 1e-12
        assert np.linalg.norm(h@gg) < 1e-12
        lam = 89+np.array([-1, 1])*sqrt(900-118*w/(1+w*w))
        assert np.max(abs(lam-np.linalg.eigvalsh(M))) < 1e-12
        first = np.array([1, sqrt(float(HOT))*np.exp(1j*pi/4)])
        d = (e@first)/(g@first)/sqrt(w)
        D = (w-1)*(2*d**2-w*d**4)+(60*(1+w*w)-4*w)*d**3
        z = b.T@np.kron(first, first)/(g@first)**2
        det = np.linalg.det(np.column_stack((z, M@z)))
        assert abs(det-sqrt(2)*w**1.5*D/(1+w*w)) < 1e-12
        print('double check', weight, 'energies', *lam)


def baths(h, damage, first, second):
    mu, _, phase = problem(h, damage, float(HOT))
    _, p, _ = problem(h, damage, float(first))
    nu, q, _ = problem(h, damage, float(second))
    return mu, p, phase, nu, q


def compressed(h, damage, t, r, first, second):
    mu, p, phase, nu, q = baths(h, damage, first, second)
    a, b, clean = loaded(p, (np.sqrt(mu)*phase)[:, None], h, 0, t)
    direct, failed = directions(p, h, 0, a, b, clean)
    ans = {}
    for name, start in [('move', direct), ('clean', clean), ('failed', failed)]:
        for sign in (-1, 0, 1, None):
            if sign is None:
                # Dephase the entire site word. Uniform free word gives
                # a binomial mixture of the Fourier character weights.
                vec = np.diag(np.sqrt((abs(start)**2).sum(axis=1)))
                weights = [comb(h, k)*2.**(-h) for k in range(h+1)]
            else:
                vec = start*(phase**sign)[:, None]
                weights = [1.]
            mass = weights[0]*np.linalg.norm(np.sqrt(nu)@vec)**2
            ans[sign, name] = row = np.r_[mass, np.zeros(4)]
            for k, alpha in enumerate(weights):
                arc, _ = directions(q, h, k, *loaded(q, vec, h, k, r))
                row[1:] += alpha*(abs(arc)**2).sum(axis=1)
            assert abs(row[1:].sum()-np.linalg.norm(start)**2) < 1e-10
    assert abs(ans[1, 'move'][1:].sum()-1) < 1e-10
    assert abs(ans[1, 'clean'][1:].sum()+ans[1, 'failed'][1:].sum()-1) < 1e-10
    return ans


def full(h, damage, t, r, first, second):
    mu, p, phase, nu, q = baths(h, damage, first, second)
    x = np.arange(4 << h)
    y = x[:, None] ^ np.array([0, 1, 2]+[3^(4 << i) for i in range(h)])

    def walk(vec, rates, length):
        d = np.sqrt(rates[(x % 4)[:, None], y % 4]/np.array([1]*3+[h]*h))
        z = d[:, :, None]*vec[:, None, :]
        for _ in range(length):
            z = 2*d[:, :, None]*np.einsum('ij,ijk->ik', d, z)[:, None, :]-z
            z = z[y, np.arange(h+3)]
        return z, d

    loaded0 = (np.sqrt(mu[x % 4]*2.**(-h))*phase[x % 4])[:, None]
    dirs, u = walk(loaded0, p, t)
    dirs = dirs[:, :, 0]
    u[:, 0] += 1
    released = 2*u*((u*dirs).sum(axis=1)/(u*u).sum(axis=1))[:, None]-dirs
    ans = {}
    for name, start in [('move', dirs), ('clean', released[:, :1]), ('failed', released[:, 1:])]:
        for sign in (-1, 0, 1, None):
            if sign is None:
                vec = np.diag(np.linalg.norm(start, axis=1))
            else:
                vec = (phase[x % 4]**sign)[:, None]*start
            ground = np.linalg.norm(np.sqrt(nu[x % 4]*2.**(-h))@vec)**2
            z, _ = walk(vec, q, r)
            site = (abs(z)**2).sum(axis=(1, 2)).reshape(-1, 4)
            assert np.max(abs(site-site[0])) < 1e-11
            ans[sign, name] = np.r_[ground, site.sum(axis=0)]
    return ans


def report(h, damage, t, r, first, second, pay):
    mu, p, phase, _, q = baths(h, damage, first, second)
    before, _ = directions(p, h, 0, *loaded(p, (np.sqrt(mu)*phase)[:, None], h, 0, t))
    print('case', h, damage, t, r, first, second, 'initial, first, ordinary',
          mu@pay, (abs(before)**2).sum(axis=1)@pay,
          mu@np.linalg.matrix_power(p, t)@np.linalg.matrix_power(q, r)@pay)
    for key, row in compressed(h, damage, t, r, first, second).items():
        print(*key, *(f'{v:.13g}' for v in
                      (row[1:].sum(), row[0], row[1], row[1:]@pay)))


def main():
    exact()
    double_check()
    n, error = 0, 0.
    for h, damage in ((1, None), (2, 31), (3, 0)):
        for w in (HOT, COLD):
            for v in (HOT, COLD):
                args = h, damage, 9, 14, w, v
                small = compressed(*args)
                for key, row in full(*args).items():
                    error = max(error, np.max(abs(row-small[key])))
                    n += 1
    assert error < 1e-11
    print('complete record comparisons', n, 'error < 1e-11')
    print('mark, release, mass, ground, first sector, scored')
    report(1, None, 9, 14, HOT, HOT, np.eye(4)[0])
    for decorated in (False, True):
        assert np.array_equal(PAY, sectors(decorated))
    for d in (0, 31):
        for w in (HOT, COLD):
            report(59, d, 61, 122, HOT, w, PAY)


if __name__ == '__main__':
    main()
