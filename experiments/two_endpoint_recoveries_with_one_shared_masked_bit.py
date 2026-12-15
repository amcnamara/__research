"""Two endpoint recovery environments, one physical protocol, mask 641.

Keep a private coherent pad at site 6 and send its two shares outwards.
Both recovery channels below have Kraus rank two. Even after decoding,
their two residual outputs together carry an input bit. The experiment
computes the middle charge on the actual joint state and on its replacement.
Python 3 and NumPy.
"""
import numpy as np


def cubic(x):
    # Square first and add all polynomial products before long division.
    bits = [j for j in range(13) if (x | 4096) >> j & 1]
    z = 0
    for i in bits:
        for j in bits:
            z ^= 1 << (2*i+j)
    while z >= 8192:
        z ^= 8275 << (z.bit_length()-14)
    return (z & 641).bit_count() & 1


def actions():
    f = np.array([cubic(x) for x in range(4096)], dtype=np.int8)
    ranks = []
    previous = np.zeros(1, dtype=int)
    for j in range(1, 13):
        table = f.reshape(-1, 1 << j).T
        # Residual sign pattern with the row's constant removed.
        cross = table ^ table[:, :1]
        _, names, counts = np.unique(cross, axis=0, return_inverse=True, return_counts=True)
        names = names.flatten()
        ranks.append(len(counts).bit_length()-1)
        assert (counts == counts[0]).all() and len(counts) == 1 << ranks[-1]
        # A site can update using the previous message and its bit.
        step = {}
        for x, b in enumerate(names):
            old = x % len(previous)
            key = (int(previous[old]), int(x >= len(previous)))
            value = (int(b), int(f[x] ^ f[old]))
            assert value == step.setdefault(key, value)
        previous = names
        if j == 6:
            mid = names
    assert ranks == [0, 1, 2, 3, 4, 5, 4, 3, 2, 1, 0, 0]
    print("ranks", ranks[:-1], "action", sum(ranks)/2,
          "separate", sum(min(4, r) for r in ranks)/2)
    return f, mid


def entropy(rho):
    p = np.linalg.eigvalsh(rho)
    assert abs(sum(p)-1) < 1.e-12 and min(p) > -1.e-12
    p = p[p > 1.e-12]
    return -p@np.log2(p)


def adj(x):
    return x.conj().T


def rotation(rng):
    return np.linalg.qr(rng.normal(size=(32, 32))+1j*rng.normal(size=(32, 32)))[0]


def exchange():
    # Order: tag A, payload A, tag D, payload D.
    W = np.zeros((64, 64))
    for x in range(64):
        a, b = divmod(x, 8)
        y = 8*((a & 4)+(b & 3))+(b & 4)+(a & 3)
        W[x, y] = (-1)**((a >> 2) ^ (b >> 2))
    assert np.array_equal(W@W, np.eye(64))
    return W


def check_recovery(z, p, eta, ua, ud):
    # z has indices (endpoint A, retained pad K, endpoint D, referee).
    # For each actual reduced state, retain *all* referee matrix units.
    # Compare two purifications via Gram matrices rather than forming
    # the entire 2048 by 2048 operator; the discarded columns may differ.
    for i, u in enumerate((ua, ud)):
        x = z.transpose(2*i, 3, 1, 2-2*i).reshape(2048, -1)
        end = p if i == 0 else p.transpose(1, 0, 2)
        # Recovery appends half a Bell pair and applies the local rotation.
        # Its private purifying qubit is a separate environment for each end.
        y = np.einsum('ijr,ab,fl->iafrjbl', end, eta, np.eye(2)/np.sqrt(2))
        y = (u@y.reshape(32, -1)).reshape(2048, -1)
        err2 = sum(np.linalg.norm(adj(a)@a)**2 for a in (x, y))
        err2 -= 2*np.linalg.norm(adj(x)@y)**2
        assert abs(err2) < 1.e-13


def trial():
    f, middle = actions()
    assert all(len(set(middle[x:x+2])) == 1 for x in range(0, 64, 2))
    rng = np.random.default_rng(1718)
    ua, ud = rotation(rng), rotation(rng)
    eta = np.diag(np.sqrt([1/5, 4/5]))
    W = exchange()
    reductions = {}
    for sign in (-1, 1, 0):
        # A purification on 64 reference coordinates, using the
        # subnormalized projector on the true support for either sign.
        p = np.eye(64)+sign*W
        p = (p/np.linalg.norm(p)).reshape(8, 8, 64)
        for bit in (0, 1):
            share = np.zeros((2, 2, 2))
            for r in (0, 1):
                share[r ^ bit, r, r] = 1/np.sqrt(2)
            z = np.einsum('ijr,ab,uvk->iaukjbvr', p, eta, share)
            z = z.reshape(32, 2, 32, 64)
            z = np.einsum('ai,bj,ikjr->akbr', ua, ud, z, optimize=True)
            check_recovery(z, p, eta, ua, ud)
            raw = np.einsum('ai,bj,ikjr->akbr', adj(ua), adj(ud), z, optimize=True)
            amplitudes = raw.reshape(16, 2, 2, 16, 2, 64)
            dist = np.sum(abs(amplitudes)**2, axis=(0, 2, 3, 5))
            assert np.linalg.norm(dist-np.roll(np.eye(2)/2, bit, axis=1)) < 1.e-13
            # Site 6 retains the pad and its input bit. Both are on the left.
            a = z.reshape(64, -1)
            b = z.transpose(2, 0, 1, 3).reshape(32, -1)
            reductions[sign, bit] = (a@adj(a), b@adj(b))
    # Different signs disappear from every proper side. The left residual
    # with K can still depend on the central bit; the right one cannot.
    for bit in (0, 1):
        for sign in (-1, 1):
            for x, y in zip(reductions[sign, bit], reductions[0, bit]):
                assert np.linalg.norm(x-y) < 1.e-13
    assert np.linalg.norm(reductions[1, 0][0]-reductions[1, 1][0]) > .1
    assert np.linalg.norm(reductions[1, 0][1]-reductions[1, 1][1]) < 1.e-13
    for real in (True, False):
        left = {}
        right = {}
        for word, target in enumerate(f):
            u, v = word & 63, word >> 6
            for pad in (0, 1):
                sign = (-1)**(pad ^ int(target)) if real else 0
                # Condition on retained word registers. For either side,
                # increasing or decreasing a block count does not alter
                # the normalized residual established above.
                left.setdefault((u, pad), set()).add((sign, u >> 5))
                right.setdefault((v, int(middle[u])), set()).add((sign, u >> 5))
        assert len(left) == 128 and len(right) == 64*32
        assert all(len(set(x for x, _ in mids)) == (2 if real else 1)
                   for mids in right.values())
        # Conditional spectra of physical residuals; actions are uniform.
        a, b = reductions[int(real), 0]
        assert abs(entropy(a)-entropy(reductions[int(real), 1][0])) < 1.e-12
        h_am = h_a = entropy(a)+np.log2(len(left))
        h_b = entropy(b)+6
        h_bm = entropy(b)+np.log2(len(right))
        price = (h_am-h_a+h_bm-h_b)/2
        assert abs(price-2.5)<1.e-12
        print("physical" if real else "independent",
              *(f"{x:.10f}" for x in (h_am, h_a, h_b, h_bm, price)))


if __name__ == '__main__':
    trial()
