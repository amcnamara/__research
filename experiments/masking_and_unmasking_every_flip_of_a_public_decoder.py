"""Full column test and four-corner moments on the same public product words."""
from collections import Counter
from itertools import product
from math import sqrt
from random import Random

import numpy as np

from reading_pauli_branches_before_reversing_the_decoder import (
    HashBody, chart, close, decompose, pad, parity, project, public_rows,
    rank, source, verify, walsh
)


def signs(n):
    return np.rint(sqrt(n) * walsh(n)).astype(int)


def linear_basis(vs):
    pivots = {}
    for x in vs:
        while x:
            key = x.bit_length()
            if key not in pivots:
                pivots[key] = x
                break
            x ^= pivots[key]
    return list(pivots.values())


def span(b):
    out = [0]
    for z in b:
        out += [x ^ z for x in out]
    return out


def gauge(W, E):
    # Ordered physical (word, fresh mask, workspace) -> (r, logical, workspace).
    A = np.zeros((W, W, W, W))
    H = walsh(W)
    for i, a in product(range(W), repeat=2):
        A[:, i ^ a, i, a] = H[:, a]
    A = np.kron(A.reshape(W*W, W*W), np.eye(E))
    close(A.T @ A, np.eye(len(A)))
    for p in range(W.bit_length()-1):
        z = np.arange(len(A)) ^ (E*(W+1) << p)
        close(A[:, z], signs(W)[1 << p, np.arange(len(A))//(E*W), None] * A)
    return A


def instrument(W, E, rng):
    # r selects a *different* secondary commuting group. Include Y and work Z.
    actions = []
    spaces = []
    for r in range(W):
        basis = linear_basis(rng.permutation(range(1, W)).tolist())[:1+(r % 3)]
        gs = [pad(W, E, x*E, x*E+(i+r)%2) for i, x in enumerate(basis)]
        I = np.eye(W*E)
        rows = []
        for bits in product((-1, 1), repeat=len(gs)):
            P = I
            for z, g in zip(bits, gs):
                P = P @ ((I+z*g)/2)
            close(P.conj().T, P)
            eig, vec = np.linalg.eigh(P)
            R = vec[:, eig > .5].conj().T
            mat = rng.normal(size=(2, len(R), len(R)))
            rows.extend(np.linalg.qr(mat[0]+1j*mat[1])[0] @ R)
        U = np.array(rows)
        close(U @ U.conj().T, I)
        for g in gs:
            z = U @ g @ U.conj().T
            close(z, np.diag(np.diag(z)))
        actions.append(U)
        spaces.append(span(basis))
    assert len({tuple(sorted(v)) for v in spaces}) >= 2
    return np.array(actions), spaces


def kernel(f, Q):
    W = len(f)
    delta = f[:, None] ^ f
    eye = np.eye(Q, dtype=int)
    weights = signs(W)[:, np.arange(W)[:, None] ^ np.arange(W)]
    return np.einsum('jxy,xyh->jhx', weights, eye[delta])


def full(f, Q, A, rng, affine=False):
    W, E = len(f), 2
    B = W*E
    chars = signs(Q)
    U, spaces = instrument(W, E, rng)
    g = rng.integers(Q, size=(W, B))
    phase = np.exp(1j*rng.normal(size=W))
    if affine:
        assert W == Q and len(set(f)) == W
        U[:] = np.kron(walsh(W)[:, f], np.eye(E))
        g[:] = np.arange(B)//E
        phase[:] = 1
        spaces = [list(range(W))]*W
    D = (U @ A.reshape(W, B, W*B)).reshape(W*B, W*B)
    clean = np.arange(W)*B
    # Actual code state, old label t, external b. No conditioning on outcomes.
    x = D[:, clean] @ (phase[:, None]*chars[f])/sqrt(W)
    before = x[:, :, None] * walsh(Q)
    rows = np.arange(len(D))[:, None]
    moved = before[rows, g.reshape(-1, 1) ^ np.arange(Q)]
    reverse = np.einsum('kj,jtb->ktb', D.conj().T, moved, optimize=True)
    close((abs(reverse)**2).sum(axis=(0, 1)), 1)
    p = np.sum(abs(reverse.reshape(W, B, Q, Q))**2, axis=(1, 2))
    by_b = np.array([p[f == b, b].sum() for b in range(Q)])
    # The r-dephased comparator on the *same* work and labels.
    mixed = np.zeros_like(p)
    for r in range(W):
        sl = slice(r*B, (r+1)*B)
        state = np.einsum('kj,jtb->ktb', D[sl].conj().T, moved[sl], optimize=True)
        mixed += (abs(state.reshape(W, B, Q, Q))**2).sum(axis=(1, 2))
    close(mixed, 1/W)
    K = kernel(f, Q)
    valid = np.arange(Q)[:, None, None] == (f[:, None] ^ f)
    V = D.conj().T @ (chars[:, g.ravel(), None]*D[:, clean])
    J = np.sum(abs(V.reshape(Q, W, B, W))**2 * valid[:, :, None, :])/(Q*W)
    load = np.bincount(f, minlength=Q)
    assert by_b.mean()**2 <= (load @ load)*J/W+1.e-10
    T = U[:, None].conj().swapaxes(-2, -1) @ (
        chars[:, g, None].transpose(1, 0, 2, 3)*U[:, None, :, ::E])
    cols = T.transpose(1, 0, 2, 3).reshape(Q, W*B, W)
    close(A.T @ cols / sqrt(W), V)
    F = T.reshape(W, Q, W, E, W).transpose(0, 1, 4, 2, 3).copy()
    actual = np.zeros((W, W), dtype=complex)
    cert = np.zeros_like(actual.real)
    for i in range(W):
        F[:, :, i] = F[:, :, i][:, :, np.arange(W) ^ i]
    close(np.sum(abs(F)**2, axis=(3, 4)), 1)
    idx = np.arange(W)
    for r, s in product(range(W), repeat=2):
        j = r ^ s
        obs = (F[r].conj()*F[s]*signs(W)[j, :, None]).sum(axis=(2, 3))
        actual[r, s] = (K[j]*obs).mean()
        cert[r, s] = np.mean([
            (K[j]*K[j][:, idx ^ u]*K[j][:, idx ^ v]*K[j][:, idx ^ u ^ v]).mean()
            for u in spaces[r] for v in spaces[s]
        ])
    assert np.min(cert-abs(actual)**4) > -1.e-10
    close(actual.mean(), J)
    if affine:
        close(by_b, 1)
        close(actual, 1)
        close(cert, 1)
    return by_b.mean(), J, cert.mean(), p

def box_check(f, k, Q, j, us, vs):
    W = 4**k
    c = decompose(k, f)[1]
    a = np.arange(W)
    P = signs(Q)
    Y = signs(W)[j]
    # Convolution by the one signed bucket vector, and the dual expansion.
    load = np.bincount(f, minlength=Q)
    signed = np.bincount(f, weights=Y, minlength=Q)
    K = Y * signed[np.arange(Q)[:, None] ^ f]
    b = P @ signed/Q
    low = np.array([10*sum(parity(int(t) & q) for q in c) < k for t in range(Q)])
    modified = (P*(b*(~low))) @ P[:, f] * Y
    close((P*b) @ P[:, f]*Y, K)
    good = not np.any(b[low])
    if good:
        close(modified, K)
    result = []
    for u, v in zip(us, vs):
        g = modified * modified[:, a ^ u]
        B = (g * g[:, a ^ v]).mean()
        D = P @ g / Q
        z = np.mean(D*D[:, a ^ v], axis=1)
        e = np.mean(D**2, axis=1)
        close(B, z.sum())
        assert max(abs(z)-e) < 1.e-10
        if good:
            assert e.sum() <= np.mean(load**4)+1.e-10
        # Separate the rank-two summands of the square.
        lo = z @ z + 2*z[0]*(z.sum()-z[0])
        hi = sum(z[i]*z[j] for i, j in product(range(1, Q), repeat=2) if i != j)
        close(lo+hi, B**2)
        assert abs(lo) <= 3*e.sum()*max(e)+1.e-10
        result.append([B, lo, hi])
    return good, np.array(result)


def cell_check():
    # Exhaust every ordered four-label tuple in two moment blocks (m=2),
    # both coordinate inputs in each cell, and all C columns.
    p = 2
    E = span([3 << 4*i for i in range(p)] +
             [5 << 4*i for i in range(p)] + [9 << 4*i for i in range(p)])
    E0 = linear_basis(E)
    def restricted(D, a):
        return rank([sum(parity(x & a & y) << i for i, y in enumerate(D)) for x in D])
    counts = Counter()
    for z in product(range(4), repeat=6):
        t = []
        for r, u, v in (z[:3], z[3:]):
            t += [r, r ^ u, r ^ v, r ^ u ^ v]
        d = rank([z[1], z[2], z[4], z[5]])
        P = [sum(parity(x & c) << i for i, x in enumerate(t)) for c in range(4)]
        def inside(e):
            return all(not parity(x & e) for x in P)
        K = [e for e in range(256) if inside(e)]
        EK = linear_basis([e for e in E if inside(e)])
        assert len(K) == 2**(8-rank(t))
        assert len(EK) == 6-d
        K0 = linear_basis(K)
        for c, v in enumerate(P):
            full = restricted(E0, v)
            cut = restricted(EK, v)
            whole = restricted(K0, v)
            assert full == 2*(bool(v & 15)+bool(v & 240))
            assert whole >= cut >= full-2*d
            counts[full-cut] += 1
        for u, v in product(range(4), repeat=2):
            active = 0
            for c, tau in enumerate(P):
                ok = True
                for block in range(2):
                    polars = 0
                    for l, e in enumerate((0, u, v, u ^ v)):
                        if (tau >> (4*block+l)) & 1:
                            polars ^= e
                    ok &= not polars
                    assert polars == (u*parity(z[3*block+2] & c) ^ v*parity(z[3*block+1] & c))
                active += int(ok)
            if u and v and u != v:
                assert active == 4 >> d
    print('two-block rank losses', sorted(counts.items()))


def two_cell_moment():
    # k=m=2. Mean square after deletion by direct sampling of every matrix,
    # and via surviving ordered four-tuples with A averaged out first.
    W, Q = 16, 4
    j, u, v = 3, 5, 4
    y = np.arange(4)
    table = chart(source(2, 'product', 174))
    actual = np.array([box_check(project(table, pair), 2, Q, j, [u], [v])[1][0]
                       for pair in product(range(64), repeat=2)])
    actual[:, 0] **= 2
    total = lo = hi = 0
    P = signs(4)
    for z in product(range(4), repeat=6):
        t = []
        for b, i, l in (z[:3], z[3:]):
            t += [b, b ^ i, b ^ l, b ^ i ^ l]
        if 0 in t:
            continue
        cell = np.empty((2, 4), dtype=int)
        for r, c in product(range(2), range(4)):
            chars = [parity(w & c) for w in t]
            # x has two slots. Track both linear images and the quadratic phase.
            es = [x >> (2*r) & 3 for x in (0, u, v, u ^ v)]*2
            image = [0, 0]
            for x, w in zip(es, t):
                for i in (0, 1):
                    if x >> i & 1:
                        image[i] ^= w
            net = 0
            for xs in product(range(4), repeat=2):
                phi = sum(ch * (int(xs[i//4] ^ es[i]) == 3)
                          for i, ch in enumerate(chars))
                net += (-1)**phi
            # y has eight slots. Fold all its assignments over the two images.
            poly = np.zeros((4, 4), dtype=int)
            poly[0, 0] = 1
            for h, w in zip(chars, t):
                poly = sum(P[j >> (2*r) & 3, x]*(-1)**(h*int(x == 3))*poly[
                    (y[:, None] ^ (w if x & 1 else 0)),
                    (y ^ (w if x & 2 else 0))] for x in y)
            cell[r, c] = net * poly[tuple(image)]
        for c, d in product(range(4), repeat=2):
            if all(parity(c & a) or parity(d & a) for a in t):
                mass = int(cell[0, c]) * int(cell[1, d])
                total += mass
                if rank([z[1], z[4]]) < 2:
                    lo += mass
                else:
                    hi += mass
    # Sixteen C choices, W^2 x values and eight expanded Fourier factors.
    den = 16 * W**2 * Q**8
    assert np.array_equal(np.sum(actual, axis=0)*den, np.array([total, lo, hi])*len(actual))
    print('mean square raw numerators over', den, total, lo, hi)


def main():
    cell_check()
    two_cell_moment()
    rng = np.random.default_rng(93807)
    public = Random(118)
    receipt = Counter()
    totals = []
    count = 0
    for k in (1, 2):
        W = 4**k
        A = gauge(W, 2)
        n = 3*k
        cs = source(k, 'product', 604)
        body = HashBody(n, cs)
        table = chart(cs)
        for m in (2*k-1, 2*k, 2*k+1):
            for _ in range(3):
                rows = [public.randrange(2 << n) for i in range(body.q-1)]
                f = project(table, [r >> 1 for r in rows[:m]])
                success, J, B, p = full(f, 1 << m, A, rng)
                totals.append([success, J, B])
                count += W**2
                off = sum((r & 1) << i for i, r in enumerate(rows[:m]))
                mask = public.randrange(1 << body.D)
                active = np.flatnonzero(f == off)
                x = int(np.argmax(p[:, off]*(f == off)))
                orig = table[x]
                for z in (0, 1):
                    hist = body.history(m, 4, rows, mask, z)
                    answer = parity(mask & body.field.tag(orig, body.t)) ^ z
                    for bit, request in enumerate(public_rows(body, None, hist)):
                        witness = body.complete(hist, bit, [orig])
                        assert verify(body, hist, bit, request, witness) == (
                            f[x] == off and answer == bit)
                        receipt[bool(len(active))] += 1
        affine = chart(source(k, 'affine', 604))
        for _ in range(128):
            f = project(affine, [public.randrange(1 << n) for _ in range(2*k)])
            if len(set(f)) == W:
                break
        full(f, W, A, rng, True)
    print('product', len(totals), 'ordered pairs', count, 'p J box',
          np.round(np.mean(totals, axis=0), 9))
    print('trial counts by survival', sorted(receipt.items()))
    assert min(receipt[True], receipt[False]) > 0
    # Large v, small u after public scrambling, degenerate and equal lengths.
    k, m = 4, 8
    table = chart(source(k, 'product', 827))
    rates = []
    for _ in range(3):
        f = project(table, [public.randrange(1 << (3*k)) for i in range(m)])
        for j in (0, 2, 9, 55, 213):
            good, data = box_check(f, k, 1 << m, j, [0, 1, 85, 85], [85, 85, 85, 170])
            rates.append((good, data))
    print('four cells, good', sum(int(good) for good, _ in rates), 'of', len(rates),
          'mean boxes', np.round(np.mean([r[:, 0] for _, r in rates], axis=0), 8))


if __name__ == '__main__':
    main()
