"""A selective flag law, including the actual reference, at a two-way cut."""
from math import log2
from itertools import product

import numpy as np


def entropy(p):
    return -sum(x * log2(x) for x in np.ravel(p) if x > 1e-13)


def binary(p):
    return entropy([p, 1-p])


def conditional_mi(mu, t, phase, forward):
    """Contract the four entropies on sparse pure amplitudes. No law factorization."""
    amplitudes = []
    for u, v in zip(*np.nonzero(mu)):
        for bit in (0, 1):
            prob = mu[u, v] * (t[u] if bit else 1-t[u])
            amplitude = np.sqrt(prob) * (phase[u, v] if bit and not forward else 1)
            # Unsent flag and coin, other flag, message, purifying reference.
            amplitudes.append(((2*u+bit, v, (u+1)*bit, (u, v)), amplitude))

    def across(*part):
        fibers, rows = {}, {}
        for key, z in amplitudes:
            row = tuple(key[i] for i in part)
            col = tuple(x for i, x in enumerate(key) if i not in part)
            fibers.setdefault(col, []).append((rows.setdefault(row, len(rows)), z))
        mat = np.zeros((len(rows), len(rows)))
        for block in fibers.values():
            for (i, x), (j, y) in product(block, repeat=2):
                mat[i, j] += x*y
        assert abs(np.trace(mat)-1) < 1e-12
        return entropy(np.linalg.eigvalsh(mat))

    receiver = int(forward)
    return (across(2, receiver)+across(3, receiver)
            - across(receiver)-across(2, 3, receiver))


def oracle(mu, t, phase):
    # The classical message conditional law includes one common vacuum symbol.
    px, py = mu.sum(axis=1), mu.sum(axis=0)
    mv = np.vstack(((1-t) @ mu, t[:, None]*mu))
    price = entropy(mv)-entropy(py)-sum(w*binary(z) for w, z in zip(px, t))
    extra = 0.
    for w, z, row in zip(px, t, mu*phase):
        if w:
            m = sum(row)/w
            lam = (1-np.sqrt(max(0., 1-4*z*(1-z)*(1-m*m))))/2
            extra += w*binary(lam)
    return price, price+extra


def cube(x, q):
    def times(t, u):
        a = 0
        while t:
            if t & 1:
                a ^= u
            t >>= 1
            u <<= 1
            if u >= q:
                u ^= q | 3
        return a
    return times(x, times(x, x))


def signs(x, y, q):
    return np.array([[[(-1)**((a & cube(i ^ j, q)).bit_count()) for j in y]
                      for i in x] for a in range(q)])


def matrix_test(mu, prob, tables, x, y):
    """Two product weights, then the tensorizing one-sided comparison."""
    d = 1/prob
    left, right = mu.shape
    m, n = len(set(x)), len(set(y))
    joint = len({i ^ j for i in x for j in y})
    px, py = mu.sum(axis=1), mu.sum(axis=0)
    z = (px+1/left)[:, None]*(py+1/right)[None, :]/4
    plain, mixed = [], []
    for out, mass in ((plain, 1/(left*right)), (mixed, z)):
        w = tables*mu/np.sqrt(mass)
        gram = w @ w.transpose(0, 2, 1)
        out.append(np.mean((gram**2).sum(axis=(1, 2))))
    assert plain[0] <= d**3*(1/m+1/n+1/joint) + 1e-10
    assert mixed[0] <= 4*d**2*(1/m+1/n)+8*d**3/joint + 1e-10
    cond = tables*mu/np.sqrt(np.where(py == 0, 1., py))
    b = abs(cond @ cond.transpose(0, 2, 1)).sum(axis=(1, 2))
    assert b.mean() <= d*(1/m+np.sqrt(2/n))+1e-10
    assert np.all(abs((tables*mu).sum(axis=(1, 2)))**2 <= b+1e-12)
    return np.array([plain[0], mixed[0], b.mean()])


def challenge():
    checks = masks = 0
    for x, y, q in (([0, 1], [0, 2], 4),
                    ([0, 1], [0, 2, 4, 6], 8),
                    ([0, 1], [0, 1, 2, 3], 4)):
        tables = signs(x, y, q)
        for key in range(1, 1 << (2*len(y))):
            f = (key >> np.arange(2*len(y)) & 1).reshape(2, -1)
            mu = f/f.sum()
            matrix_test(mu, f.mean(), tables, x, y)
            masks += 1
            for t in (np.array([.25, .25]), np.array([0., .5])):
                out = conditional_mi(mu, t, tables[0], True)
                for a, phase in enumerate(tables):
                    back = conditional_mi(mu, t, phase, False)
                    pred = oracle(mu, t, phase)
                    assert np.max(abs(np.array(pred)-[out, back])) < 1e-11
                    checks += 1
                    if q == 4 and len(y) == 2 and a == 1 and key in (9, 11, 15):
                        print("retained", key, "coin", t, "unhalved %.9f %.9f" %
                              (out, back))
    print("binary filters", masks, "two-way charges", checks)


def collisions():
    # Coincident images, extra null flags and nonintegral acceptance.
    x = [u ^ (u >> 2)*5 for u in range(8)]
    y = [v & 3 for v in range(8)]
    tables = signs(x, y, 8)
    for i in range(31):
        f = np.fromfunction(lambda a, b: ((a*b+i*a+3*b+7) % 19)/18, (8, 8))
        mu = f/f.sum()
        matrix_test(mu, f.mean(), tables, x, y)
        t = np.arange(8)/14
        out = conditional_mi(mu, t, tables[0], True)
        for phase in tables:
            back = conditional_mi(mu, t, phase, False)
            assert np.max(abs(np.array(oracle(mu, t, phase))-[out, back])) < 1e-10
    # On a single surviving point the raw norm can exceed one. For a rectangle
    # of one active left label, the fourth trace grows quadratically in 1/p.
    f = np.zeros((8, 8))
    f[2, :] = 1
    raw, mix, one = matrix_test(f/f.sum(), f.mean(), tables, x, y)
    assert np.allclose([raw, mix, one], [64, (16/9)**2, 1])
    print("31 fractional filters and a thin row", raw, mix, one)


def inactive():
    # Second copy has the same conditional law. Guess the active phase by
    # a local sign and multiply each answer by its idle bit sign.
    mu = np.array([[1, 1], [0, 1]])/3
    phase = signs([0, 1], [0, 2], 4)[1]
    product_mu = mu.sum(axis=1)[:, None]*mu.sum(axis=0)
    def score(idle):
        return sum(mu[u, v]*idle[s, t]*phase[u, v]*(-1)**(u+s+t)
                   for u, v, s, t in product(range(2), repeat=4))
    assert abs(score(mu)-1/9) < 1e-13 and abs(score(product_mu)+1/27) < 1e-13
    print("idle joint vs independent %.9f %.9f" % (score(mu), score(product_mu)))


if __name__ == "__main__":
    challenge()
    collisions()
    inactive()
