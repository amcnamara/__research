"""Free reductions and low-degree masking on a common ordered product.

Requires Python 3, NumPy and mpmath. The angles in the two tests differ.
No norm bound is inferred from the numerical tests.
"""

import mpmath as mp
import numpy as np


def matrix(rng, n):
    z = rng.normal(size=(n, n))+1j*rng.normal(size=(n, n))
    return np.linalg.qr(z)[0]


def flip(rng, n):
    u = matrix(rng, n)
    return (u*np.where(np.arange(n) % 2, -1, 1))@u.conj().T


def adj(a):
    return a.conj().T


def reduce_word(letter, word):
    return word[1:] if word.startswith(letter) else letter+word


def hadamard(n):
    return np.array([[(-1)**(y & x).bit_count() for x in range(n)] for y in range(n)])


def controls(rng, letters, n):
    # Real angles on a controller with independent eigenspaces.
    out = []
    for a in letters:
        tilt = rng.uniform(-1.4, 1.4, n)
        basis = matrix(rng, n)
        out.append((a, (basis*np.cos(tilt))@adj(basis),
                    (basis*(-1j*np.sin(tilt)))@adj(basis)))
    return out


def free(commands, n):
    terms = {'': np.eye(n)}
    for a, stay, move in commands:
        more = {}
        for w, f in terms.items():
            g = reduce_word(a, w)
            more[w] = more.get(w, 0)+stay@f
            more[g] = more.get(g, 0)+move@f
        terms = more
    first = sum(adj(v)@v for v in terms.values())
    second = sum(v@adj(v) for v in terms.values())
    assert np.linalg.norm(first-np.eye(n)) < 1.e-12
    assert np.linalg.norm(second-np.eye(n)) < 1.e-12
    return terms


def product(word, d, n):
    r = np.eye(n)
    for a in word:
        r = r@d[a]
    return r


def joint_test():
    rng = np.random.default_rng(2008)
    a, b, count = 3, 4, 16
    v = rng.normal(size=(a, b))+1j*rng.normal(size=(a, b))
    v /= np.linalg.norm(v)
    assert np.linalg.matrix_rank(v) == a
    left, right = flip(rng, b), flip(rng, b)
    masks = [flip(rng, b) for _ in range(count)]
    common = [flip(rng, b) for _ in range(count)]
    corr = np.empty((count, count))
    err = 0
    letters = 'aabbcaabc'
    for t in range(count):
        out = flip(rng, a)
        cmds = controls(rng, letters, a)
        terms = free(cmds, a)
        # A[i,j] = F_i^* O F_j. Measure the norm on the prior.
        x = np.stack([adj(adj(f)@out@g)@v
                      for f in terms.values() for g in terms.values()])
        assert abs(np.linalg.norm(x)-1) < 1.e-11
        for s in range(count):
            d = dict(a=left, b=right, c=masks[s])
            vec = v.ravel()
            for letter, hold, change in cmds:
                vec = (np.kron(hold, np.eye(b))+np.kron(change, d[letter]))@vec
            direct = np.vdot(vec, np.kron(out, common[s])@vec)
            q = [product(w, d, b) for w in terms]
            y = np.stack([v@(adj(f)@common[s]@g).T for f in q for g in q])
            assert abs(np.linalg.norm(y)-len(q)) < 1.e-11
            err = max(err, abs(np.vdot(x, y)-direct))
            corr[t, s] = direct.real
    value = abs(np.mean(corr*hadamard(count)))
    assert err < 1.e-11
    print("joint, paths, reduced, signed corr, max error", count**2, 2**len(letters),
          len(terms), round(value, 8), f"{err:.3g}")
    # The lower comparison uses these controller coefficients on the entire
    # correlated memory. Factor the memory incorrectly as a negative control.
    od = np.kron(out, common[-1])
    f, g = v@adj(v), v.T@v.conj()
    approx = np.kron(f, g)
    for letter, hold, change in cmds:
        op = np.kron(hold, np.eye(b))+np.kron(change, d[letter])
        approx = op@approx@adj(op)
    lost = abs(np.trace(approx@od)-corr[-1, -1])
    print('same local states, absolute score change', round(lost, 8))
    assert lost > 1.e-4


def scaled_test(k, j, theta, t):
    # Commuting extremal direction at t=1 or noncommuting driven qubit.
    # The entries of the propagator are finite Fourier sums in z, so
    # use the exact coefficient recurrence of exp(h(w)), no quadrature.
    a = mp.cosh(theta)
    w0 = mp.exp(-theta)
    def scalar(u):
        # h(w)=-k*a*(1-w²)/(1+w²)+i*u*2*a*w/(1+w²).
        h = [-k*a]+[2*a*(1j*u if l % 2 else k)*(-1)**((l+1)//2-1)
                    for l in range(1, j+1)]
        coeff = [mp.exp(-k*a)]
        for l in range(1, j+1):
            coeff.append(mp.fsum(p*h[p]*coeff[l-p] for p in range(1, l+1))/l)
        return coeff
    if t == 1:
        freq = {k: mp.eye(2)}
    else:
        # Interleave real rotations with equal Z exposures on the probe.
        freq = {0: mp.eye(2)}
        for r in range(t):
            phi = mp.mpf((47*r+11) % 37)/26
            energy = mp.matrix([[mp.cos(phi), -mp.sin(phi)],
                                [mp.sin(phi), mp.cos(phi)]])
            next_f = {}
            for u, op in freq.items():
                m = energy*op
                for z, part in enumerate([mp.matrix([[m[0,0], m[0,1]], [0, 0]]),
                                          mp.matrix([[0, 0], [m[1,0], m[1,1]]])]):
                    f = u+(1-2*z)*(mp.mpf(k)/t)
                    next_f[f] = next_f.get(f, mp.zeros(2))+part
            freq = next_f
    exact = sum((mp.exp(1j*u)*v for u, v in freq.items()), mp.zeros(2))
    assert mp.norm(exact.H*exact-mp.eye(2)) < mp.mpf('1.e-40')
    rec = [mp.zeros(2) for _ in range(j+1)]
    for u, v in freq.items():
        for l, z in enumerate(scalar(u)):
            rec[l] += z*v

    def spectral(m):
        a1, a2 = mp.norm(m)**2, abs(mp.det(m))**2
        return mp.sqrt((a1+mp.sqrt(max(0, a1*a1-4*a2)))/2)
    v = sum((z*(w0**l) for l, z in enumerate(rec)), mp.zeros(2))
    err = spectral(exact-mp.exp(k*mp.sinh(theta))*v)
    bound = mp.exp(k*mp.sinh(theta)-(j+1)*theta)/(1-w0)
    peak = max(map(spectral, rec))
    assert err < bound and peak <= 1
    print("exposure, uses, degree, peak, error and cap", k, t, j, round(float(peak), 6),
          mp.nstr(err, 6), mp.nstr(bound, 6))


if __name__ == '__main__':
    joint_test()
    mp.mp.dps = 120
    for size, deg, uses in [(8, 19, 1), (8, 19, 16), (48, 72, 8), (128, 159, 1)]:
        scaled_test(size, deg, mp.acosh(mp.mpf(deg+1)/size), uses)
