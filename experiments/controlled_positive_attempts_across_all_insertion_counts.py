"""Keep the same phase reference on every prepared column and every bypass."""
from itertools import combinations, permutations, product
from math import comb, sqrt, prod

import numpy as np
from sidon_interfaces import multiply

D = 512
REJECT = 2*64
Q = 8


def graph(x):
    a, h = x % Q, x // Q
    return x + 64 * (1 ^ multiply(multiply(a, h, 3, 11), a ^ h, 3, 11))


SITES = [graph(x) for x in range(64)]
LABELS = [graph(i + 8*multiply(2, i, 3, 11)) for i in range(8)]
assert len(set(LABELS)) == 8 and len(set(SITES)) == 64
assert REJECT not in SITES and 0 not in SITES


def first(p, support):
    z = np.zeros(D)
    z[REJECT] = sqrt(1-p)
    z[list(support)] = sqrt(p/len(support))
    return z


def probe():
    for p in (1/2, 1/8, 1/36):
        for s in (2, 5):
            col = first(p, LABELS[:s])
            bypass = np.diag(col)
            fresh = np.outer(col, col)
            # Read X after copying the first basis word into a blank on bypass.
            x = np.vdot(bypass, fresh)
            assert abs(x-((1-p)**1.5 + p**1.5/sqrt(s))) < 1e-13
            print("bypass", p, s, "%.12f" % x)


def mix(dim, rng):
    z = rng.normal(size=(dim, dim)) + 1j*rng.normal(size=(dim, dim))
    return np.linalg.qr(z)[0]


def completion():
    # An invariant six-word subspace inside the 512 words. Two successful
    # labels, the same reject, and three unused words including the blank.
    sites = [0, REJECT, *LABELS[:2], 1, 2]
    assert len(set(sites)) == 6 and not set(sites[-2:]) & set(SITES)
    dim, t, rng = len(sites), 3, np.random.default_rng(77192)
    mixers = [mix(2*dim, rng) for _ in range(t+1)]
    for size in (1, 2):
        psi = first(1/8, LABELS[:size])[sites]
        v = np.eye(dim)[:, 1]-psi
        W = np.eye(dim)-2*np.outer(v, v)/(v@v)
        assert np.linalg.norm(W[:, 1]-psi) < 1e-12
        assert np.linalg.norm(W.T @ W-np.eye(dim)) < 1e-12
        hits, mass = [], []
        for images in permutations((0, 2, 3, 4, 5)):
            U = W[:, (1, *images)]
            bad = {j for j, v in enumerate(images, 1) if v in (2, 3)}
            # Every monomial has a sorted list of the nonblank inputs used.
            state = {(): mixers[0][:, 0]}
            costs = []
            live = 1.
            for i in range(1, t+1):
                nxt = {}
                charged = 0.
                for key, value in state.items():
                    part = nxt.setdefault(key, np.zeros(2*dim, complex))
                    part[:dim] += value[:dim]
                    part[dim:] += U[:, 0]*value[dim]
                    for j in range(1, dim):
                        if j in bad and not bad.intersection(key):
                            charged += abs(value[dim+j])**2
                        nxt.setdefault(tuple(sorted((*key, j))),
                                       np.zeros(2*dim, complex))[dim:] += U[:, j]*value[dim+j]
                state = {k: mixers[i]@z for k, z in nxt.items()}
                total = sum(np.vdot(z, z).real for z in state.values())
                clean = sum(np.vdot(z, z).real for k, z in state.items() if not bad.intersection(k))
                assert abs(total-1) < 1e-12 and abs(live-charged-clean) < 1e-12
                live = clean
                costs.append(charged)
            # Compare polynomial contraction against a direct controlled circuit.
            phases = np.exp(2j*np.pi*rng.random(dim))
            phases[0] = 1.
            x = mixers[0][:, 0]
            for m in mixers[1:]:
                x = m@np.r_[x[:dim], U@(x[dim:]*phases)]
            assert np.linalg.norm(x-sum(z*prod(phases[j] for j in k)
                                        for k, z in state.items())) < 1e-12
            hits.append(costs)
            mass.append(live)
        avg = np.mean(hits, axis=0)
        assert all(v <= 2/(dim-i) for i, v in enumerate(avg, 1))
        print("exact phase average", size, len(hits), "losses",
              *(round(v, 9) for v in avg), "clean", round(np.mean(mass), 9))


def empty_maps(p, t, rng):
    # Genuine 512-word tape and one coherent control, with a random
    # nonblank permutation and independent fixed phases. Delete only the
    # columns sent to the 64-dimensional complement in the promised span.
    out = np.array(sorted(set(range(D)) - set(SITES) - {REJECT}))
    which = rng.permutation(np.arange(1, D))[:len(out)]
    phases = np.exp(2j*np.pi*rng.random(len(out)))
    signs = np.exp(2j*np.pi*rng.random((t+1, 2*D)))
    n = len(LABELS)

    def step(x, i):
        return np.fft.fft(signs[i, :, None]*x, axis=0, norm='ortho')

    def clean(x):
        z = np.zeros_like(x)
        z[:D] = x[:D]
        z[D+REJECT] = sqrt(1-p)*x[D]
        z[D+out] = phases[:, None]*x[D+which]
        return z

    entry = np.zeros((2*D, 1), complex)
    entry[D] = 1.
    # Matrices B_j are built independently of a choice of support.
    tables = [step(entry, 0)]
    for i in range(1, t+1):
        nxt = [clean(table) for table in tables]+[np.zeros((2*D, n**i), complex)]
        for j, table in enumerate(tables):
            for a, site in enumerate(LABELS):
                nxt[j+1][D+site, a::n] += sqrt(p)*table[D]
        tables = [step(x, i) for x in nxt]

    def direct(ids, z=1.):
        x = step(entry, 0)
        rows = [D+LABELS[i] for i in ids]
        for i in range(1, t+1):
            y = clean(x)
            y[rows] += z*sqrt(p/len(ids))*x[D]
            x = step(y, i)
        return x[:, 0]
    return tables, direct


def fall(x, j):
    return prod(x-i for i in range(j))


def w(j, d, s):
    # Occupy precisely d symbols in j insertions. Inclusion-exclusion.
    return comb(s, d)*sum((-1)**i*comb(d, i)*(d-i)**j for i in range(d+1))/s**j


def beta(n, d, h, s):
    return ((n+1-2*h)/(n+1-h)*comb(d, h)
            *fall(s-h, d-h)*fall(n-s, h)/fall(n-h, d))


def submat(n, h, d):
    return np.array([[set(x).issubset(y) for x in combinations(range(n), h)]
                     for y in combinations(range(n), d)], float)


def classes(n, j, d):
    return np.array([[set(x) == set(y) for x in combinations(range(n), d)]
                     for y in product(range(n), repeat=j)], float)


def sectors(p, t):
    n, rng = len(LABELS), np.random.default_rng(82914)
    B, direct = empty_maps(p, t, rng)
    # The charge is valid also on entangled reservoirs.
    I = np.eye(n**t)
    gram = sum(np.kron(b.conj().T@b, np.eye(n**(t-j))) for j, b in enumerate(B))
    assert np.linalg.eigvalsh(I-gram)[0] > -1e-10
    frames = {}
    for h in range(t+1):
        if h:
            u, _, _ = np.linalg.svd(submat(n, h-1, h), full_matrices=True)
            base = u[:, comb(n, h-1):]
        else:
            base = np.ones((1, 1))
        for d in range(h, n-h+1):
            v = (submat(n, h, d)@base)/sqrt(comb(n-2*h, d-h))
            assert np.linalg.norm(v.T@v-np.eye(base.shape[1])) < 1e-11
            frames[h, d] = v
    transfer = {}
    for j, b in enumerate(B):
        for d in range(int(j>0), j+1):
            Q = classes(n, j, d)
            Q = Q / np.linalg.norm(Q[:, 0])
            for h in range(d+1):
                U = frames[h, d]
                transfer[j, d, h] = (b@Q@U)/sqrt(U.shape[1])
    for s in range(t, n-t+1):
        groups = [np.zeros_like(transfer[h, h, h]) for h in range(t+1)]
        separate = 0.
        for j in range(t+1):
            v = [np.zeros_like(u) for u in groups]
            for d in range(int(j>0), j+1):
                assert abs(sum(beta(n, d, h, s) for h in range(d+1))-1) < 1e-11
                for h in range(d+1):
                    v[h] += sqrt(w(j, d, s)*beta(n, d, h, s))*transfer[j, d, h]
            separate += sum(np.linalg.norm(z)**2 for z in v)
            for dst, add in zip(groups, v):
                dst += add
        x = np.stack([direct(ids) for ids in combinations(range(n), s)], axis=1)
        # Rotate the hidden environment in a full coherent purification.
        recon = sum(g@frames[h, s].T for h, g in enumerate(groups))
        assert np.linalg.norm(x/sqrt(x.shape[1])-recon) < 1e-11
        z = direct(range(s), np.exp(.715j))
        letter = np.zeros(n, complex)
        letter[:s] = np.exp(.715j)/sqrt(s)
        packet = np.ones(1)
        check = 0.
        for b in B:
            check += b@packet
            packet = np.kron(packet, letter)
        assert np.linalg.norm(z-check) < 1e-11
        full = np.linalg.norm(recon)**2
        assert separate <= 1+1e-11 and full <= 1+1e-11
        print("heights", t, s, x.shape[1], "coherent %.10f Parseval %.10f" % (full, separate))
        assert abs(full-separate) > 1e-10


def prices():
    # Integer checks of the actual comparison at the earlier printed entropy scale.
    # Cover every deficit in the retained range, no table of field elements.
    k, q, pinv = 2**26, 2**4097, 8194**2
    t = 2*pinv
    n, L = q*q, 2**(3*4097//2)
    m = 32
    assert q >= 2**38*k and q >= 128*8192*pinv
    assert m*256 == 8192 and m >= 8*t/pinv
    assert 2**(-m+5) < .001  # exp(3) < 32
    a, b = 4*m*m, n//(16*m)

    # Remove the explicit (c/s)^(j-d) (s/c)^(d-h) in a squared
    # coefficient ratio at actual s versus auxiliary c. All remaining
    # factors are compared by upward rounding to a fixed integer grid.
    grid = 2**64

    def residual(s, c):
        def upper(x, y):
            return (grid*x + y-1)//y
        alpha = [upper((s-i)*c, (c-i)*s) for i in range(m)]
        gamma = [upper(n-s-i, n-c-i) for i in range(m)]
        return lambda d, h: prod(alpha[:d])*prod(alpha[h:d])*prod(gamma[:h])

    checked = 0
    for s in (k, L):
        short, long = residual(s, a), residual(s, b)
        for j in range(m+1):
            for h in range(j+1):
                assert short(h, h) <= 4*grid**(2*h)
                assert long(j, h) <= 4*2**(j-h)*grid**(2*j)
                checked += 2
    print("full width", 3*4097, "queries", t, "squared comparisons", checked)


if __name__ == "__main__":
    probe()
    completion()
    sectors(1/8, 3)
    sectors(1/36, 2)
    prices()
