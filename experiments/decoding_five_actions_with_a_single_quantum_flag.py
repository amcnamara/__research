"""One measurement, the reverse channel and all ordered estimator products.

Q is a single copy of the system containing the opposite word reference.
Nothing here gives the physical receiver access to that reference.
"""
from itertools import combinations
from math import sqrt
import numpy as np
from symmetric_prefixes_and_the_omitted_cubic_parity import C, field

K = 32
tol = 1e-8


def adj(a):
    return np.swapaxes(a.conj(), -1, -2)


def ent(p):
    p = p[p > 1.e-13]
    assert abs(p.sum()-1) < 1.e-9
    return -p @ np.log2(p)


def mean_entropy(rows):
    return np.mean([ent(p) for p in np.linalg.eigvalsh(rows)])


def norm2(rho, t):
    return np.trace(rho @ adj(t) @ t, axis1=-2, axis2=-1).real


def estimator(sigma, d):
    lam, v = np.linalg.eigh(sigma)
    den = lam[:, None] + lam[None, :]
    assert den.min() > -1.e-12
    a = 2*(adj(v) @ d @ v)
    t = v @ np.divide(a, den, out=np.zeros_like(a), where=den > 1.e-13) @ adj(v)
    assert abs(t-adj(t)).max() < tol
    assert abs(np.linalg.eigvalsh(t)).max() < 1+tol
    assert abs(sigma@t+t@sigma-2*d).max() < tol
    return t


def cmi_and_products(rho, d, t, i, label):
    # The 155 distinct two-dimensional subspaces have three bases up to order.
    planes = {tuple(sorted((b, c, b ^ c))) for b, c in combinations(range(1, K), 2)}
    assert len(planes) == 155
    delta, residual, err, comm = 0., 0., 0., 0.
    s = d[0]
    for x, y, z in sorted(planes):
        joint = mean_entropy(s[None]) - mean_entropy(
            np.stack([s+u*d[x]+v*d[y]+u*v*d[z] for u in (1, -1) for v in (1, -1)]))
        for start in [(x, y, z), (x, z, y)]:
            loss, prod, defect = 0., 0., 0.
            for shift in range(3):
                a, b, c = start[shift:]+start[:shift]
                debt = joint-i[a]-i[b]
                assert debt >= -tol
                delta = max(delta, debt)
                # Compare b and c when given a, using the same true cq law.
                cap = max(joint-i[a]-i[b], joint-i[a]-i[c], 0.)
                l = np.mean(norm2(rho, t[b]-C[a, :, None, None]*t[c]))
                assert l <= 16*sqrt(np.log(2)*cap)+tol, label
                cross = t[b] @ t[c]
                e = norm2(s, cross-t[a])
                loss += l
                prod += e
                defect += norm2(s, t[c])-norm2(s, cross)
                comm = max(comm, norm2(s, cross-adj(cross)))
                err = max(err, l)
                residual = max(residual, e)
            assert defect >= -tol and abs(loss-prod-defect) < tol
    assert residual <= 3*err+tol
    return delta, residual, comm


def analyze(rho, label):
    dim = rho.shape[1]
    eye = np.eye(dim)
    d = np.einsum("ax,xij->aij", C/K, rho)
    s = d[0]
    h = mean_entropy(s[None])
    chi = h - mean_entropy(rho)
    i = [0.] + [h-mean_entropy(np.stack((s+v, s-v))) for v in d[1:]]
    t = estimator(s, d)
    delta, residual, comm = cmi_and_products(rho, d, t, i, label)
    lam, vectors = np.linalg.eigh(t[1])
    g = vectors[:, abs(lam) >= .5]
    p = g @ adj(g)
    # G occupies the missing zero character. Retain the failure effect.
    t[0] = p
    l = np.einsum("xa,aij->xij", C/K, t)
    effects = adj(l) @ l
    total = effects.sum(axis=0)
    assert np.linalg.eigvalsh(eye-total).min() > -tol
    accept = np.einsum("xij,yji->xy", rho, effects).real
    assert accept.min() >= -tol
    good = np.trace(accept)/K
    wrong = accept.sum()/K-good
    prob = np.trace(s@p).real
    block = p @ rho @ p
    m = np.trace(block, axis1=1, axis2=2).real
    tau = (eye-p) @ s @ (eye-p)
    recon = np.stack([tau + prob*(b/w if w > 1.e-13 else eye/dim)
                      for b, w in zip(block, m)])
    back = .5*abs(np.linalg.eigvalsh(rho-recon)).sum(axis=1).max()
    cost = np.mean([sum(norm2(r, a-(p if j == k else 0))
                        for j, a in enumerate(l)) for k, r in enumerate(rho)])
    assert abs(cost-np.mean(norm2(rho, p)) + 2*np.mean(np.trace(
        rho @ p @ l, axis1=1, axis2=2).real) - np.trace(s @ total).real) < tol
    eps = 36*(np.log(2)*delta)**.25
    assert wrong <= cost+tol and cost <= eps**2+tol
    assert back <= 134*eps+tol
    assert abs(prob-good) <= 2*sqrt(max(0, cost))+tol
    print(label, *(round(float(v), 10) for v in (chi, min(i[1:]), max(i[1:]),
          delta, residual, comm, prob, good, wrong, back)))
    return np.array([chi, i[1], delta, comm, prob, good, wrong, back])


def states(p, coherence, noise):
    r = np.zeros((K, K+1, K+1))
    for i in range(K):
        r[i, -1, -1] = 1-p
        r[i, i, i] = p
        r[i, -1, i] = r[i, i, -1] = coherence*sqrt(p*(1-p))
    return (1-noise)*r + noise*np.eye(K+1)/(K+1)


def gram(s, n):
    return ent(np.array([s]+[0.]*(n-1)) + (1-s)/n)


def main():
    print("case, total, parity min/max, largest CMI, product loss, commutator,"
          " flag mass, correct, wrong, reverse trace distance")
    # At the restored exchange boundary, tracing Alice leaves Bob's flag
    # and his purifying half. Orthogonal characters are the active words.
    values = field()
    assert np.array_equal(1-2*values[::2], C[:, (2**np.arange(5)) @ values[2**np.arange(1, 6)]])
    for p in [.125, .5]:
        out = analyze(states(p, 0, 0), "exchange")
        assert abs(out - [5*p, p, 0, 0, p, p, 0, 0]).max() < tol
    lo, hi = 0., 1.
    for _ in range(54):
        s = (lo+hi)/2
        if gram(s, 32)-gram(s, 16) > .5:
            lo = s
        else:
            hi = s
    print("overlap", round(s, 12), "unambiguous maximum", round(1-s, 12))
    out = analyze(states(1-s, 1, 0), "overlap")
    assert abs(out[1]-.5) < tol and out[0] > 3.06 and out[2] > .04
    # Full rank forces exactly unambiguous acceptance to vanish.
    for a in [.3, .01, .0001]:
        r = states(.5, a, a*a)
        assert np.linalg.eigvalsh(r).min() > 0
        out = analyze(r, f"noisy {a}")
        assert out[6] > 0
    rng = np.random.default_rng(641)
    u = rng.normal(size=(K, 7, 3)) + 1j*rng.normal(size=(K, 7, 3))
    r = u @ adj(u)
    r /= np.trace(r, axis1=1, axis2=2)[:, None, None]
    out = analyze(r, "complex")
    assert out[3] > .001
    # Append a pure blank, rotate in the larger space and recheck the support.
    v, _ = np.linalg.qr(rng.normal(size=(13, 7))+1j*rng.normal(size=(13, 7)))
    out2 = analyze(v @ r @ adj(v), "singular")
    assert abs(out-out2).max() < tol


if __name__ == "__main__":
    main()
