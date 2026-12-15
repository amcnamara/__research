"""Contract both questions before tracing the spectral registers. Run with NumPy."""

from itertools import product
from math import pi

import numpy as np


def vector(t):
    return np.exp(2j * pi * t)


def window(w, sine):
    if sine:
        return np.sqrt(2 / w) * np.sin(pi * (np.arange(w) + .5) / w)
    return np.full(w, 1 / np.sqrt(w))


def reports(u, a):
    blocks = np.array([np.linalg.matrix_power(u, k) for k in range(len(a))])
    single = np.fft.fft(a[:, None, None] * blocks, axis=0) / np.sqrt(len(a))
    return np.array([np.kron(x, y) for x, y in product(single, repeat=2)])


def contract(w, sine, wrong):
    rng = np.random.default_rng(461)

    def unitary():
        return np.linalg.qr(rng.normal(size=(4, 4)) + 1j*rng.normal(size=(4, 4)))[0]

    lam = vector(np.array([.03, .03, .41, .78]))
    q, first = unitary(), unitary()
    second = first @ (q * lam) @ q.conj().T
    u = first.conj().T @ second
    assert np.linalg.norm(u-u.T) > .1
    a = window(w, sine)
    alice, bob = reports(u, a), reports(u.conj() if wrong else u.T, a)
    slot = np.arange(16).reshape(4, 4).T.flatten()
    k = np.arange(w)
    laws = []
    for z in (lam, lam.conj() if wrong else lam):
        p = abs(np.fft.fft(a[:, None] * z**k[:, None], axis=0))**2 / w
        laws.append(np.kron(p, p))

    # Split the cancelling phase between players. Each uses their own report.
    phases = vector((k[None, :] - k[:, None]) / w).ravel()
    x = np.exp(-.5j * np.angle(1 - phases))
    y = x.copy()
    # The sign observable with (0,1) entry x has zero diagonal.
    mass = None
    scores = []
    for gate, z in ((first, np.ones(4)), (second, lam)):
        base = np.kron(first.conj().T @ gate, np.eye(4)) / np.sqrt(32)
        placed = np.stack([base, base[np.ix_(slot, slot)]])
        # Keep the two matched positions. Bob acts by right transpose.
        post = (alice[:, None, None] @ placed) @ bob[None, :, None].swapaxes(-1, -2)
        gram = np.einsum("abrkl,abskl->abrs", post.conj(), post)
        d = np.array(list(product(z, repeat=2)))
        target = np.einsum("aj,bj,jr,js->abrs", *laws, d.conj(), d) / 32
        assert abs(gram-target).max() < 2e-14
        dist = np.trace(gram, axis1=2, axis2=3).real
        assert abs(dist.sum()-1) < 2e-13
        # Alice alone cancels, or the two sides independently take half the phase.
        choices = np.array([np.outer(x**2, np.ones_like(y)), np.outer(x, y)])
        scores.append(2 * (gram[..., 0, 1] * choices).real)
        if gate is first:
            mass = dist
            diag = gram.diagonal(axis1=2, axis2=3)
        else:
            assert abs(mass-dist).max() < 2e-14
            # A premature measurement leaves only these entries.
            assert abs(diag - gram.diagonal(axis1=2, axis2=3)).max() < 2e-14
    bias = (scores[0] - scores[1])/2
    assert abs(bias[0].trace() - bias[1].trace()) < 1e-14
    ideal = abs(lam[:, None] - lam).mean() / 2
    naive = mass.sum(axis=1) @ (abs(1 - phases)/2)
    total = bias.sum(axis=(1, 2))
    assert all(abs(total - ideal) > .001) and abs(total[1] - naive) > .02
    print("reports", w, sine, wrong, "disagree %.9f ideal %.9f reported %.9f" %
          (1 - mass.trace(), ideal, naive))
    for i, name in enumerate(("Alice", "split")):
        print(name, "bias %.9f unequal %.9f" % (total[i], total[i]-bias[i].trace()))
    return total


def check_window():
    tests = 0
    for w in (2, 4, 8, 16, 32, 64, 128, 256):
        k = np.arange(w)
        a = window(w, True)
        lo = np.cos(pi / w)
        assert abs(a @ a - 1) < 1e-14
        for theta in np.arange(8*w) / (8*w):
            law = abs(np.fft.fft(a * vector(theta*k)))**2 / w
            d = abs((k/w - theta + .5) % 1 - .5)
            harmonic = law @ vector(d).real
            assert abs(harmonic - lo - a[0]**2*(1+vector(theta*w).real)) < 3e-14
            assert law @ d <= pi / (4*w) + 1e-14
            tests += 1
    print("pointwise circular moments", tests)


def shifted(w, b, r, m):
    # The whole hidden spectrum. Retain one shift across all slots and both sides.
    n = 32 * max(w, b)
    grid = np.arange(n)
    reports = np.arange(w)*n // w
    a = window(w, True)
    hit = abs(np.fft.fft(np.pad(a, (0, n - w))))**2 / w
    law = hit[(reports[None, :] - grid[:, None]) % n]
    assert np.max(abs(law.sum(axis=1) - 1)) < 1e-12
    fail = []
    for shift in range(r):
        tags = ((grid*b*r - n*shift) // (n*r)) % b
        correct = np.sum(law * (tags[:, None] == tags[reports][None, :]), axis=1)
        boundaries = np.flatnonzero(tags != np.roll(tags, 1))
        assert len(boundaries) == b
        assert min(2 - correct[boundaries] - correct[boundaries-1]) >= .8
        fail.append(1 - np.mean(correct**2)**m)
    lo = .4*(1-(1-2*b/n)**m)
    hi = 2*m*(b*pi/(4*w) + 1/r)
    assert min(fail) > lo and np.mean(fail) < hi
    print("grid", n, "positions", m, "shifts", r, "lower %.8f failure %.8f upper %.8f" %
          (lo, np.mean(fail), hi))


def private_boundaries(m, b, r, w):
    # One pair around each of the m heaviest shifts, even with tiny bin spacing.
    mass = (np.arange(r) + 1.)**-1
    mass /= mass.sum()
    bound = .2*mass[:m].sum()
    delta = 1 / (128 * max(b, w))
    reports = np.arange(w)/w
    success = 0.
    for shift in range(r):
        centre = shift/(r*b)
        tags = np.floor((reports - centre)*b) % b
        hit = []
        for side in (-1, 1):
            law = abs(np.fft.fft(window(w, True) *
                                  vector((centre+side*delta)*np.arange(w))))**2 / w
            hit.append(law[tags == (b-1 if side < 0 else 0)].sum())
        assert sum(hit) < 1.2
        if shift < m:
            # Even granting success on every other hidden label.
            success += mass[shift]*(1-(1-np.mean(hit))/m)**m
        else:
            success += mass[shift]
    assert 1-success >= bound
    print("heavy shifts", m, r, "failure at least %.9f threshold %.9f" %
          (1-success, bound))


if __name__ == "__main__":
    for taper in (False, True):
        honest = contract(8, taper, False)
        hostile = contract(8, taper, True)
        assert abs(honest[0] - hostile[0]) < 1e-12 and hostile[1] < honest[1] - .06
    check_window()
    for width in (8, 16, 32, 64, 128):
        shifted(width, 4, 32, 4)
    private_boundaries(8, 4, 64, 128)
