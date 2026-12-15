"""Check the collision charge with noncommuting advice and actual two-way sends."""

from itertools import product

import numpy as np

from check_retained_flags_before_pricing_the_two_receivers import cube, signs


def dag(a):
    return a.conj().swapaxes(-2, -1)


def root(a):
    w, u = np.linalg.eigh(a)
    assert min(w) > -1e-10
    return (u*np.sqrt(np.maximum(w, 0.))) @ dag(u)


def charge(k):
    mean = (k @ k).mean(axis=(0, 1))
    r = root(mean)
    weight = np.trace(r).real
    sigma = r/weight
    value = np.trace(np.linalg.pinv(sigma) @ mean).real
    assert abs(weight**2-value) < 1e-9
    return value, sigma


def both_norms(a):
    def top(g):
        return max(np.linalg.eigvalsh(g.sum(axis=0)))
    return max(top(a @ dag(a)), top(dag(a) @ a))


def exchange(l, r):
    # Alice sends her qubit after l. Bob applies r, then sends it back.
    # Each then measures Z. Expand both transmissions before applying Z.
    z = np.diag([1., -1.])
    frames = [(np.eye(2)[:, [j]] @ l[[i], :], r[2*j:2*j+2, 2*i:2*i+2])
              for i, j in product(range(2), repeat=2)]
    pairs = [(dag(a) @ z @ b, dag(c) @ z @ d)
             for (a, c), (b, d) in product(frames, repeat=2)]
    ar, br = map(np.array, zip(*pairs))
    direct = r @ np.kron(l, np.eye(2))
    action = dag(direct) @ np.kron(z, z) @ direct
    assert np.allclose(action, sum(np.kron(a, b) for a, b in pairs))
    assert max(both_norms(ar), both_norms(br)) <= 4+1e-10
    return action, ar, br


def pair(a, b):
    return (dag(a)[:, None] @ b[None, :]).reshape(-1, 2, 2)


def tomography():
    rng = np.random.default_rng(1601)

    def unit(d):
        return np.linalg.qr(rng.normal(size=(d, d))+1j*rng.normal(size=(d, d)))[0]

    inputs, masks = range(4), range(8)
    xy = list(product(inputs, repeat=2))
    phase = signs(inputs, [0, 1, 4, 5], 8)
    f = np.array([[(3*u*v+u+4*v+6) % 9 for v in inputs] for u in inputs])/8.
    k = np.empty((4, 4, 4, 4), complex)
    p = np.empty((8, 4, 4, 4, 4), complex)
    left = {(a, u): unit(2) for a in masks for u in inputs}
    right = {(a, v): unit(4) for a in masks for v in inputs}
    for u, v in xy:
        ket = unit(4)[:, 0]
        k[u, v] = f[u, v]/f.mean() * (.8*np.outer(ket, ket.conj())+.05*np.eye(4))
        blocks = []
        for a in masks:
            p[a, u, v], ar, br = exchange(left[a, u], right[a, v])
            blocks.append((ar, br))
        for a, b in product(masks, repeat=2):
            x, y = [pair(blocks[a][i], blocks[b][i]) for i in (0, 1)]
            composed = np.einsum('nij,nkl->ikjl', x, y).reshape(4, 4)
            assert np.allclose(composed, dag(p[a, u, v]) @ p[b, u, v])
            assert max(both_norms(x), both_norms(y)) <= 16+1e-9
    assert np.linalg.norm(k[0, 0] @ k[1, 1]-k[1, 1] @ k[0, 0]) > .001
    gamma, sigma = charge(k)
    weighted = phase[..., None, None]*p
    obs = weighted.mean(axis=0)
    mean = np.mean(np.trace(k @ obs, axis1=-2, axis2=-1))
    def tr(x):
        return np.trace(x, axis1=-2, axis2=-1).mean()
    second = tr(sigma @ dag(obs) @ obs).real
    assert abs(mean.imag) < 1e-10 and abs(mean)**2 <= gamma*second+1e-10
    check = []
    for a, b in product(masks, repeat=2):
        g = tr(sigma @ dag(weighted[a]) @ weighted[b])
        norm = np.linalg.norm(phase[a]*phase[b]/4, 2)
        assert abs(g) <= 16*norm+1e-10
        check.append(g)
    assert abs(sum(check)/64-second) < 1e-10
    print("1024 pair pullbacks, p %.7f gamma %.7f signed %.7f second %.7f" %
          (f.mean(), gamma, mean.real, second))

    # Idle flag values remain classical blocks of the joint input.
    # Even a subnormalized, coupled two-copy density is allowed here.
    idle = k.reshape(16, 4, 4)
    omega = sum(np.kron(np.diag(np.eye(16)[i]), o) for i, o in enumerate(idle))/16
    joint_sigma = np.kron(sigma, omega)
    joint_k = np.array([[np.kron(kk, omega) for kk in row] for row in k])
    joint_mean = (joint_k @ joint_k).mean(axis=(0, 1))
    independent = np.trace(np.linalg.pinv(joint_sigma) @ joint_mean).real
    assert abs(independent-gamma) < 1e-9
    for u, v in xy:
        j = (4*v+u)*4
        # Delete the idle flag pair (v,u) for every active-advice coordinate.
        for t in range(j, 256, 64):
            joint_k[u, v, t:t+4] = 0
            joint_k[u, v, :, t:t+4] = 0
    joint = (joint_k @ joint_k).mean(axis=(0, 1))
    coupled = np.trace(np.linalg.pinv(joint_sigma) @ joint).real
    assert 0 < coupled < independent
    print("idle unchanged %.7f coupled %.7f" % (independent, coupled))


def joint_labels():
    # The two halves individually see a fixed density. Joint work reveals
    # the full cubic label by a fresh choice of local observables.
    q = 8
    phase = signs(range(4), [0, 4], q)
    labels = []
    for i in range(q):
        vec = np.diag([(-1)**((cube(i, q) & j).bit_count()) for j in range(q)])
        assert np.array_equal(vec @ vec.T, np.eye(q))
        labels.append(np.outer(vec.ravel(), vec.ravel())/q)
        for a in range(q):
            shift = np.eye(q)[np.arange(q) ^ a]
            assert np.trace(np.kron(shift, shift) @ labels[-1]) == phase[a, i%4, i//4]
    k = np.array(labels).reshape(4, 2, q*q, q*q)
    value, _ = charge(k)
    assert abs(value-q) < 1e-7
    print("joint charge", round(value), "single charges 1, all 64 parities exact")


if __name__ == "__main__":
    tomography()
    joint_labels()
