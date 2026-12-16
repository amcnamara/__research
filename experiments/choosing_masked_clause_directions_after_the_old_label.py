"""Old-label controls for the signed product decoder.

Cost is tested on every output of the inverse, with independently recomputed
signed displacement and rank witnesses. No solver beyond the stated circuits.
"""
from collections import Counter
from itertools import product
from math import sqrt
from random import Random

import numpy as np

from masking_and_unmasking_every_flip_of_a_public_decoder import (
    HashBody, chart, close, decompose, kernel, linear_basis, parity, project,
    public_rows, rank, signs, source, span, verify, walsh
)


def matrix(columns):
    v = [0]
    for c in columns:
        v += [i ^ c for i in v]
    return np.array(v, dtype=int)


def weights(k):
    return np.array([sum(bool(x >> (2*i) & 3) for i in range(k)) for x in range(4**k)])


def secondary(x):
    return (-1)**(int((x & 7) == 7) + int((x & 56) == 56))


def decode(f, gs, t, common=False):
    # Two types of r selected by its parity against t. All r are present.
    W = len(f)
    H = walsh(W)
    y = np.arange(W)
    V = []
    B = []
    valid = (f[:, None] ^ f)
    counts = Counter()
    for g in gs:
        U = H[:, g] * [secondary(i) for i in range(W)]
        close(U @ U.T, np.eye(W))
        T = U.T @ (signs(W)[:, :, None] * U)
        delta = np.argsort(g)
        assert np.array_equal(g[delta], y)
        # Test all x columns for each h and all directions simultaneously.
        agree = set(range(W))
        for h, d in enumerate(delta):
            sig = np.array([secondary(x) * secondary(x ^ d) for x in range(W)])
            close(T[h], np.eye(W)[y ^ d]*sig)
            exact = set()
            for u in range(W):
                test = sig[y ^ u]*sig
                if np.all(test == test[0]):
                    exact.add(u)
            lo, hi = d & 7, d & 56
            assert {0, lo, hi, d} <= exact
            assert rank(exact) >= 2
            agree &= exact
            counts[len(exact)] += 1
        assert agree == {0}
        V.append(T)
        # Initial code on x, old label then right side. Entering this half of r.
        state = (U @ signs(W)[f])[:, :, None] * H / sqrt(W)
        shifted = state[y[:, None], y[:, None] ^ y]
        final = np.einsum('xt,tsb->xsb', U.conj().T, shifted, optimize=True)
        B.append(np.einsum('hs,xsb->hxb', H, final, optimize=True))
    # Recombine BEFORE reading. Unused r coordinates cancel exactly.
    p = np.zeros((W, W))
    J = 0.
    for mask, sign in [(0, 1), (t, -1)]:
        out = ((B[0]+sign*B[1]) / 2)[:, y ^ mask]
        T = ((V[0]+sign*V[1]) / 2)[:, y ^ mask]
        P = np.einsum('hyx,hxb->hyb', T,
                      np.eye(W)[y[:, None] ^ f]/sqrt(W), optimize=True)
        close(out, P)
        p += (abs(out)**2).sum(axis=0)
        J += np.mean(((abs(T)**2)*(y[:, None, None] == valid)).sum(axis=1))
    close(p.sum(axis=0), 1)
    verified = p[y, f].sum()/W
    assert verified**2 <= J*np.mean(np.bincount(f)[f])+1.e-10
    if common:
        close(verified, (5/8)**3)
        close(verified, J)
    return verified, J, p, counts


def physical():
    k = 3
    rng = Random(1274)
    receipt = Counter()
    spectra = Counter()
    data = []
    for seed in range(6):
        clauses = source(k, 'product', seed)
        body = HashBody(3*k, clauses)
        tab = chart(clauses)
        for _ in range(1024):
            rows = [rng.randrange(2 << (3*k)) for _ in range(body.q-1)]
            f = project(tab, [r >> 1 for r in rows[:2*k]])
            a, c = decompose(k, f)
            if rank(a) == 2*k and rank(c) == k:
                break
        g = matrix(a)
        assert len(set(g)) == len(tab) and rank(c) == k
        v0, j0, _, _ = decode(f, [g, g], 7, True)
        # Different orientation of the basis on the other half of the record.
        alt = matrix(a[1:]+a[:1])
        p, J, prob, counts = decode(f, [g, alt], 5+2*seed)
        spectra.update(counts)
        data.append([p, J])
        for off in range(64):
            xs = np.flatnonzero(f == off)
            rates = prob[xs, off]
            if not len(xs):
                receipt['dead'] += 1
            else:
                receipt['hit', bool(sum(rates) > 1.e-10)] += 1
        off = sum((r & 1) << i for i, r in enumerate(rows[:6]))
        i = int(np.argmax(prob[:, off]*(f == off)))
        for z in (0, 1):
            mask = rng.randrange(1 << body.D)
            hist = body.history(6, 4, rows, mask, z)
            ans = parity(mask & body.field.tag(tab[i], body.t)) ^ z
            for bit, request in enumerate(public_rows(body, None, hist)):
                w = body.complete(hist, bit, [tab[i]])
                assert verify(body, hist, bit, request, w) == (
                    f[i] == off and ans == bit)
                receipt['trial'] += 1
    print('common p,J', round(v0, 9), round(j0, 9), 'varying p,J', np.round(np.mean(data, axis=0), 9))
    print('direction set sizes', sorted(spectra.items()), 'outcomes', list(receipt.items()))

def tuple_fee(ds, k):
    # Binary row space and extension costs of all x tests in (5).
    b = len(ds)//4
    rows = [sum(((d >> t) & 1) << j for j, d in enumerate(ds)) for t in range(2*k)]
    a = rank(rows)
    J = [15 << (4*i) for i in range(b)]
    g = rank(rows+J)-a
    tests = [[v & row for v in J for row in rows[2*i:2*i+2]] for i in range(k)]
    loss = sum(rank(rows+rs)-a for rs in tests)
    return rows, J, a, g, tests, loss


def certify(ds, k, w, minimum):
    rows, J, a, g, tests, loss = tuple_fee(ds, k)
    # Extract the actual odd sub-sum by eliminating against previous rows.
    base = rows.copy()
    selected = 0
    bill = 0
    pick = [[] for _ in range(k)]
    for j, v in enumerate(J):
        if rank(base+[v]) == rank(base):
            continue
        selected += 1
        basis = linear_basis(base)
        pivot = v
        for t in sorted(basis, reverse=True):
            if pivot >> (t.bit_length()-1) & 1:
                pivot ^= t
        row = 0
        for l in range(4):
            bit = 1 << (4*j+l)
            for t in sorted(basis, reverse=True):
                if bit >> (t.bit_length()-1) & 1:
                    bit ^= t
            row |= (bit >> (pivot.bit_length()-1) & 1) << l
        assert parity(row)
        word = 0
        for l in range(4):
            if row >> l & 1:
                word ^= ds[4*j+l]
        assert w[word] >= minimum
        bill += int(w[word])
        for t in range(k):
            pair = word >> (2*t) & 3
            if pair:
                test = tests[t][2*j + (0 if pair & 1 else 1)]
                assert rank(rows+pick[t]+[test]) == a+len(pick[t])+1
                pick[t].append(test)
        base += [1 << (4*j+l) for l in range(4)]
    assert loss >= bill >= selected*minimum and selected*4 >= g
    return g, selected, bill, loss


def rank_receipts():
    # A quotient shared by the actual product hash. Three nonzero cosets.
    k = 2
    weights2 = weights(k)
    H0 = matrix([1, 2, 1, 2])
    receipt = Counter()
    for off in range(1, 4):
        coset = np.flatnonzero(H0 == off).tolist()
        for ds in product(coset, repeat=8):
            _, _, _, g, _, loss = tuple_fee(ds, k)
            assert 4*loss >= g*min(weights2[coset])
            receipt[g, loss] += 1
    print('two-block quotient', sum(receipt.values()), sorted(receipt.items()))
    rng = Random(29815)
    k = 6
    table = chart(source(k, 'product', 348))
    for _ in range(80):
        public = [rng.randrange(1 << 18) for i in range(2*k)]
        f = project(table, public)
        A, C = decompose(k, f)
        if rank(C) == k and rank(A+C) == 2*k:
            break
    assert rank(C) == k and rank(A+C) == 2*k
    checks = linear_basis([z for z in range(4**k) if all(not parity(c & z) for c in C)])
    assert len(checks) == k
    bar = matrix([sum(parity(t & a) << j for j, t in enumerate(checks)) for a in A])
    w = weights(k)
    dist = np.array([min(w[bar == h]) for h in range(1 << k)])
    records = []
    for h in range(1, 1 << k):
        if dist[h] <= 1:
            continue
        allowed = np.flatnonzero(bar == h).tolist()
        for b in (2, 4, 8, 9):
            for _ in range(5):
                ds = rng.choices(allowed, k=4*b)
                records.append(certify(ds, k, w, dist[h]))
    assert records
    print('six cells', len(records), 'maxima g selected bill rank', np.max(records, axis=0))
    # Restricting only the weights of the individual displacements fails.
    bad = [5, 10, 15, 5, 80, 160, 240, 80]
    H0 = matrix([1, 2, 1, 2, 4, 8, 4, 8])
    w = weights(4)
    _, _, _, g, _, loss = tuple_fee(bad, 4)
    assert min(w[bad]) == 2 and g == 2 and loss == 0
    assert all(H0[d] == 0 for d in bad) and bad[0] ^ bad[1] ^ bad[2] == 0
    print('zero coset', g, loss, 'minimum individual', min(w[bad]))


def carrier(f, Q, k):
    # For all output pairs confirm the signed charge (3) before scaling by Q.
    W = len(f)
    a, c = decompose(k, f)
    assert rank(c) == k
    yy = np.arange(W)
    H = signs(Q)
    charged = 0
    for d in range(W):
        delta = f ^ f[d ^ yy]
        n = int(weights(k)[d])
        basis = [x for i, x in enumerate(c) if d >> (2*i) & 3]
        target = set(i ^ int(f[0] ^ f[d]) for i in span(basis))
        assert set(delta) == target and len(target) == 2**n
        for z in range(1, Q):
            missed = sum(not (d >> (2*i) & 3) and any(parity(t & z) for t in
                         [a[2*i], a[2*i+1], c[i]]) for i in range(k))
            net = H[z, f] @ np.eye(Q, dtype=int)[delta]
            assert max(abs(net)) <= W >> (n+missed)
            charged += Q
    return charged


def spectrum():
    # Coordinates are quotient in the high bits, quadratic in the low bits.
    k = 2
    tab = chart(source(k, 'product', 701))
    W = Q = len(tab)
    choices = np.array([project(tab, [a]) for a in range(64)])
    yy = np.arange(W)
    q = np.array([sum(int(x >> (2*i) & 3 == 3) << i for i in range(2)) for x in yy])
    rng = Random(297)
    rows = []
    for col in range(4):
        vals = np.array([rng.randrange(4) for i in range(4)])+4*np.array([1, 2, 1, 2])
        A = matrix(vals)
        for i in range(4):
            want = ((q ^ A) >> i) & 1
            row = int(np.flatnonzero(((choices ^ choices[:, :1]) == want).all(axis=1))[0])
            rows.append(row)
    H = signs(Q)
    four = two = 0
    split = []
    examples = []
    triples = np.arange(Q)
    for i in range(4):
        f = project(tab, rows[i*4:i*4+4]).astype(int)
        two += carrier(f, Q, k)
        K = kernel(f, Q)
        for u in range(W):
            # j,h,x then j,z,x.
            G = K*K[:, :, yy ^ u]
            D = H @ G
            for v in range(W):
                match = D[:, :, yy ^ v]
                B = (G*G[:, :, yy ^ v]).sum(axis=2)
                Bhat = B @ H
                conv = np.sum(D[:, None]*match[:, triples[:, None] ^ triples], axis=(2, 3))
                assert np.array_equal(conv, Q*Bhat)
                four += W*Q
                if i == 0 and u == 5 and v == 3:
                    examples.extend((int(b[0]*Q-b.sum()), int(max(abs(b*Q-b.sum())))) for b in B)
                    for j in (0, 3, 7):
                        # Ordered frequency triples. Nonzero projected rank ≥2.
                        Z = np.indices((16,)*3).reshape(3, -1).T
                        keep = np.array([rank([int(x) & 3 for x in z]) >= 2 for z in Z])
                        pick = np.all(Z != 0, axis=1) & keep
                        alpha = 0
                        for h in (0, 1, 5, 11):
                            score = H[h]*Bhat[j]
                            direct = int(np.prod(score[Z[pick]], axis=1).sum())
                            rest = 0
                            for bits in range(8):
                                act = keep & np.all((Z == 0) | np.array(
                                    [not (bits >> l & 1) for l in range(3)]), axis=1)
                                rest += (-1)**parity(bits)*int(np.prod(score[Z[act]], axis=1).sum())
                            assert rest == direct
                            active = H[h & 3, :4]*(
                                (B[j, h & 12:(h & 12)+4] @ signs(4))*4)
                            zz = np.indices((4,)*3).reshape(3, -1).T
                            yes = np.array([rank(z.tolist()) >= 2 for z in zz])
                            # This time no labels are required to be nonzero.
                            alpha = int(np.prod(active[zz[yes]], axis=1).sum())
                            assert alpha == np.prod(score[Z[keep]], axis=1).sum()
                            split.append((direct, alpha))
    print('two and four checks', two, four, 'zero vs all variation', max(examples))
    print('inclusion costs', len(split), max(abs(x-y) for x, y in split))
    assert max(abs(x-y) for x, y in split)


if __name__ == '__main__':
    physical()
    spectrum()
    rank_receipts()
