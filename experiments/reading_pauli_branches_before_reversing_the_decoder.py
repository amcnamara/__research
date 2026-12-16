"""All outputs after subtracting a guessed label on actual four-word blocks.

Matrices use (data, workspace) in that order. Ancillas start at zero.
The prefix projector acts on the entire space including dirty inverse calls.
"""
from collections import Counter, defaultdict
from itertools import product
from math import sqrt
from random import Random

import numpy as np

from charging_free_extensions_to_orient_public_signed_clauses import rank, scramble, violated
from naming_a_multiparty_dnf_term_in_public_clause_activations import public_rows, verify
from one_activation_body_for_all_hashes_and_parity_masks import HashBody, parity
from testing_both_extensions_of_the_same_path_to_a_public_offset import close, walsh


def source(k, mode, seed):
    raw = []
    for i in range(k):
        for u, v in product(range(2), repeat=2):
            bad = 1 ^ ((u & v) if mode == 'product' else (u ^ v))
            raw.append(tuple((3*i+1+j)*(-1)**a for j, a in enumerate((u, v, bad))))
    return scramble(3*k, raw, seed)


def chart(cs):
    sites = defaultdict(list)
    for c in cs:
        sites[tuple(sorted(abs(a) for a in c))].append(c)
    table = [0]
    for js, clauses in sorted(sites.items()):
        masks = {sum(1 << (-a-1) for a in c if a < 0) for c in clauses}
        assert len(masks) == 4
        # Identify the unbalanced output. If balanced the relation is affine.
        out = next((j for j in js if sum(x >> (j-1) & 1 for x in masks) != 2), js[2])
        a, b = sorted(set(js)-{out})
        cell = []
        for i in range(4):
            z = ((i & 1) << (a-1)) | ((i >> 1) << (b-1))
            w = z | (1 << (out-1))
            assert (z in masks) != (w in masks)
            cell.append(w if z in masks else z)
        table = [x ^ y for y in cell for x in table]
    assert all(not any(violated(c, x) for c in cs) for x in table)
    return table


def project(table, coeff):
    return np.array([sum(parity(x & c) << j for j, c in enumerate(coeff))
                     for x in table])


def decompose(k, f):
    a = [int(f[0] ^ f[1 << i]) for i in range(2*k)]
    c = [int(f[0] ^ f[3 << (2*j)]) ^ a[2*j] ^ a[2*j+1] for j in range(k)]
    for x, fx in enumerate(f):
        linear = int(f[0])
        for i, v in enumerate(a):
            if x >> i & 1:
                linear ^= v
        for i, v in enumerate(c):
            if (x >> (2*i)) & 3 == 3:
                linear ^= v
        assert linear == fx
    return a, c


def pad(W, E, px, pz):
    """Hermitian Pauli with flip px and sign pz (combined index)."""
    js = np.arange(W*E)
    a = np.eye(W*E, dtype=complex)[:, js ^ px]
    return a * (1j)**((px & pz).bit_count()) * np.array([(-1)**parity(int(j) & pz) for j in js])


def tree(W, E):
    # First Y on a data site. Then genuine Z or an X with an ancilla flip.
    # Last, test an additional data Z only after masking it by workspace Z.
    eye = np.eye(W*E, dtype=complex)
    for b, c, d in product(range(2), repeat=3):
        gs = [(E, E), (0, 2*E) if not b else (2*E+1, 0), (0, 4*E+2)]
        p = eye
        for (px, pz), s in zip(gs, (b, c, d)):
            r = (eye+(-1)**s*pad(W, E, px, pz))/2
            close(p @ r, r @ p)
            p = p @ r
        yield p, gs


def parameters(W, E, p, gs):
    # Direct support and rank calculations without an inferred Kraus form.
    p0 = p[::E, ::E]
    wt = np.trace(p0).real / W
    clean = abs(p0)
    blocks = np.linalg.norm(p.reshape(W, E, W, E).transpose(0, 2, 1, 3), ord=2, axis=(-2, -1))
    def shifts(a):
        return set(int(i ^ j) for i, j in zip(*np.nonzero(a > 1.e-8)))
    u, v = shifts(clean), shifts(blocks)
    r, rho = rank(u), rank(v)
    assert 2**r == len(u) and 2**rho == len(v)
    supp = [x for x in range(W) if blocks[x, x] > 1.e-8]
    sigma = (W//len(supp)).bit_length()-1
    assert rho == rank([x//E for x, z in gs])
    assert sigma == len(gs)-rank([x*E+(z%E) for x, z in gs])
    assert np.max(blocks) <= 2.**(-rho)+1.e-12
    close(clean.sum(axis=0), wt*W*2**r*(np.diag(clean) / clean.trace()))
    for t in u:
        close(sum(clean[x, x ^ t] for x in range(W)), W*wt)
    return wt, r, rho, sigma, clean, blocks


def mass(v, f, E):
    # v[h,y,work,x] is the complete column starting in x,work=0.
    Q, W = len(v), len(f)
    h = f[:, None] ^ f
    tests = np.arange(Q)[:, None, None] == h
    good = v * tests[:, :, None, :]
    return good, np.vdot(good, good).real / (W*Q)


def projected(v, f, E, leaves, left=None, right=None):
    """The matrix projection on full work loses the workspace dimension.
    Charge the true column by enlargement to output cosets instead.
    """
    Q, W = len(v), len(f)
    if left is None:
        left = right = np.eye(W*E)
    t, j = mass(v, f, E)
    col = t.reshape(Q, W*E, W)
    h = f[:, None] ^ f
    front = projected_bound = enlarged = by_coset = 0.
    for p, gs in leaves:
        pl, pr = left @ p @ left, right @ p @ right
        wt, r, rho, sigma, a, _ = parameters(W, E, pr, gs)
        _, _, _, _, _, b = parameters(W, E, pl, gs)
        assert rho+sigma == 2
        tmp = pl @ col @ pr[::E, ::E]
        front += np.vdot(col, tmp).real
        x = np.bincount(h.ravel(), weights=a.ravel(), minlength=Q)
        y = np.bincount(h.ravel(), weights=b.ravel(), minlength=Q)
        projected_bound += x @ y

        # Each input coset maps through this leaf from just one ray.
        cols = (pl @ v.reshape(Q, W*E, W)).reshape(Q, W, E, W)
        p1 = (abs(cols)**2).sum(axis=2)
        for x, xp in zip(*np.nonzero(a > 1.e-9)):
            close(p1[:, :, x], p1[:, :, xp])
        exists = np.einsum('yz,hzx->hyx', (b > 1.e-9).astype(float),
                           np.arange(Q)[:, None, None] == h) > .5
        enlarged += (p1 * exists).sum()
        max_count = np.einsum('hyx,xz->hyz', exists.astype(float),
                              (a > 1.e-9).astype(float)).max(axis=1)
        by_coset += (max_count * np.diag(a)).sum()/2**r
    front /= W*Q
    projected_bound /= W*Q
    enlarged /= W*Q
    by_coset /= W*Q
    assert j*j <= E*front+1.e-12 and front <= projected_bound+1.e-12
    assert j <= enlarged+1.e-12 and enlarged <= by_coset+1.e-12
    return j, enlarged, by_coset


def decoder(k, f, m, rng):
    W, Q, E = len(f), 1 << m, 4
    leaves = list(tree(W, E))
    close(sum(p for p, g in leaves), np.eye(W*E))
    rows = []
    for p, gs in leaves:
        a, b = np.linalg.eigh(p)
        space = b[:, a > .5]
        unit = rng.normal(size=(len(a), len(a)))+1j*rng.normal(size=(len(a), len(a)))
        u = np.linalg.qr(space.conj().T @ unit[:, :space.shape[1]])[0]
        rows.extend(u @ space.conj().T)
    U = np.array(rows)
    close(U.conj().T @ U, np.eye(W*E))
    guess = rng.integers(0, Q, size=W*E)
    H = walsh(Q)
    chars = sqrt(Q)*H
    angles = np.exp(1j*rng.normal(size=W))
    # Full coefficient-level subtraction, inverse and final transform.
    def direct(D):
        sig = D[:, ::E] @ (angles[:, None] * chars[f])/sqrt(W)
        amp = sig[:, :, None]*H
        toggle = np.arange(Q)[None, :] ^ guess[:, None]
        before = amp[np.arange(len(U))[:, None], toggle]
        back = np.einsum('oj,jtb->otb', D.conj().T, before, optimize=True)
        close(np.sum(abs(back)**2, axis=(0, 1)), 1)
        V = np.array([D.conj().T @ (chars[h, guess, None]*D[:, ::E])
                      for h in range(Q)]).reshape(Q, W, E, W)
        actual = np.einsum('ht,otb->hob', H, back, optimize=True).reshape(Q, W, E, Q)
        expected = np.zeros_like(actual)
        for x in range(W):
            for h in range(Q):
                expected[h, :, :, h ^ int(f[x])] += angles[x]*V[h, :, :, x]/sqrt(W)
        close(expected, actual)
        prob = np.sum(abs(actual)**2, axis=0)
        clean = prob[np.arange(W), 0, f].sum()/Q
        success = prob[np.arange(W), :, f].sum()/Q
        load = np.bincount(f, minlength=Q)
        _, j = mass(V, f, E)
        assert success**2 <= (load @ load)*j/W+1.e-11
        return V, success, clean
    V, p, clean = direct(U)
    j, enlarged, cap = projected(V, f, E, leaves)
    # A non-Clifford phase splits both sides into different sign paths.
    z = pad(W, E, E, 0)
    theta = np.pi/8
    gate = np.cos(theta)*np.eye(W*E)+1j*np.sin(theta)*z
    v1, pt, _ = direct(U @ gate)
    full = np.array([U.conj().T @ (chars[h, guess, None]*U) for h in range(Q)])
    max_cap = 0.
    for a in (np.eye(W*E), z):
        for b in (np.eye(W*E), z):
            ab = (a @ full @ b)[:, :, ::E].reshape(Q, W, E, W)
            # Conjugation by these X paths changes signs only.
            check = sum((a @ p @ a) @ (a @ full @ b) @ (b @ p @ b) for p, gs in leaves)
            close(check, a @ full @ b)
            _, _, alt = projected(ab, f, E, leaves, a, b)
            max_cap = max(max_cap, alt)
    j1 = mass(v1, f, E)[1]
    assert j1 <= (np.cos(theta)+np.sin(theta))**4 * max_cap+1.e-10
    return p, clean, j, enlarged, cap, pt


def copied(f, m, cap, enable):
    """Actual compute/copy/Hadamard, XOR old label, reverse, on all b.

    Preserve cap genuine data bits plus a copied record on all bits.
    Sparse basis rows use (data,record,work). Work is the guess at XOR.
    """
    Q, W = 1 << m, len(f)
    H = walsh(Q)
    code = H[f] * sqrt(Q/W)
    def shift(i, j):
        if enable and j:
            # Explicit enumeration, neither an oracle nor a polynomial solver.
            for y in range(W):
                if f[i] ^ f[y] == j and (y ^ i) & ((1 << cap)-1) == 0:
                    return int(y ^ i)
        return 0
    lut = np.array([[shift(i, w) for w in range(Q)] for i in range(W)])
    assert not lut[:, 0].any()
    forward = code[:, None, :] * H[None, :, :1]
    # Shift the original label by the guessed basis value, holding a copy of i.
    current = forward[:, :, :, None]*H[None, None, :, :]
    toggle = np.arange(Q)[None, :] ^ np.arange(Q)[:, None]
    current = current[:, np.arange(Q)[:, None], toggle, :]
    reversed_work = np.einsum('wj,ijtb->iwtb', H, current, optimize=True)
    final = np.einsum('ht,iwtb->iwhb', H, reversed_work, optimize=True)
    scores = np.zeros(Q)
    clean = np.zeros(Q)
    basis = set()
    for i in range(W):
        for w in range(Q):
            y = i ^ lut[i, w]
            record = i ^ y
            assert (y, record, w) not in basis
            basis.add((y, record, w))
            prob = abs(final[i, w])**2
            target = np.zeros_like(prob)
            target[w, w ^ f[i]] = 1/W
            close(prob, target)
            scores[f[y]] += sum(prob[:, f[y]])
            if not record and not w:
                clean[f[y]] += sum(prob[:, f[y]])
    for b in range(Q):
        expected = sum((f[x] == b or enable and any(
            f[y] == b and ((x ^ y) & ((1 << cap)-1)) == 0 for y in range(W)))
                        for x in range(W))/W
        close(scores[b], expected)
    return forward, scores, clean, lut


def derivative(k, f, m, us, vs, threshold):
    """Check collisions for two different subspaces against light input columns."""
    W = 4**k
    a, c = decompose(k, f)
    assert rank(c) == len(c)
    def weight(u):
        return sum(bool(u >> (2*j) & 3) for j in range(k))
    minimum = next((weight(x) for x in sorted(range(1, W), key=weight)
                    if rank(c+[int(f[x] ^ f[0])]) == k), k+1)
    data = np.arange(W)
    light = np.bincount(f)[f] <= threshold
    whole = {v: np.bincount(f[data ^ v] ^ f, minlength=1 << m) for v in vs}
    labels = {u: np.bincount((f[data ^ u] ^ f)[light & light[data ^ u]], minlength=1 << m)
              for u in us}
    by_size = Counter()
    short = set()
    for v in vs:
        assert max(whole[v]) == W >> weight(v)
        tiny = 4*weight(v) <= rank(vs)
        big = 2*weight(v) >= minimum
        tot = 0
        for u in us:
            pairs = int(whole[v] @ labels[u])
            if not big and pairs:
                assert u not in short
                short.add(u)
            tot += pairs
            assert pairs <= W*(W >> weight(v))
        assert tot <= threshold * W**2
        by_size['tiny' if tiny else 'large' if big else 'medium'] += tot
    return minimum, by_size


def replay():
    rng = Random(5627)
    gen = np.random.default_rng(282)
    n = 6
    raw = []
    receipt = []
    for seed in range(3):
        cs = source(2, 'product', seed)
        table = chart(cs)
        body = HashBody(n, cs)
        assert len(set(table)) == 16
        for m in (3, 4, 5):
            for j in range(3):
                rows = [rng.randrange(2 << n) for i in range(body.q-1)]
                f = project(table, [r >> 1 for r in rows[:m]])
                decompose(2, f)
                raw.append(decoder(2, f, m, gen))
                if j:
                    continue
                off = sum((r & 1) << i for i, r in enumerate(rows[:m]))
                xs = np.arange(len(table))
                good = set(xs[f == off])
                quiet, p0, c0, none = copied(f, m, 0, False)
                recovered = []
                for cap in (0, 1, 2, 3, 4):
                    actual, p1, c1, lut = copied(f, m, cap, True)
                    close(quiet, actual)
                    close(c0, c1)
                    recovered.append(p1.mean())
                    assert p1[off]+1.e-12 >= p0[off]
                    assert bool(good) == bool(p1[off] > 1.e-12)
                receipt.append(recovered)
                i = rng.randrange(len(table))
                _, _, _, allbits = copied(f, m, 0, True)
                x = i ^ allbits[i, f[i] ^ off]
                assert bool(good) == (x in good)
                mask = rng.randrange(1 << body.D)
                for z in range(2):
                    hist = body.history(m, 4, rows, mask, z)
                    answer = parity(mask & body.field.tag(table[x], body.t)) ^ z
                    for bit, request in enumerate(public_rows(body, None, hist)):
                        witness = body.complete(hist, bit, [table[x]])
                        assert verify(body, hist, bit, request, witness) == (
                            x in good and answer == bit)
                        yield (bit, bool(good), answer == bit)
    print("prefix tests", len(raw), "p clean J enlarged coset and rotated p",
          np.round(np.mean(raw, axis=0), 8))
    print("max inverse-work gap and rotation effect",
          max(p-clean for p, clean, *_ in raw), max(abs(r[0]-r[-1]) for r in raw))
    assert max(abs(r[0]-r[-1]) for r in raw) > 1.e-4
    print("mean copied rates, genuine ranks 0..4", np.round(np.mean(receipt, axis=0), 8))


def full_control():
    """All the extra X directions can be free on the initialized columns."""
    rng = Random(796)
    table = chart(source(2, 'product', 212))
    for i in range(100):
        f = project(table, [rng.randrange(64) for _ in range(4)])
        if len(set(f)) >= 10 and rank(decompose(2, f)[1]) == 2:
            break
    Q = W = 16
    assert rank(decompose(2, f)[1]) == 2
    _, scores, _, lut = copied(f, 4, 0, True)
    d = np.arange(W**4)
    def act(h, z):
        # Pair a mask bit with each data bit by joint X. At mask a=0
        # the resulting operation is the copied solver on initialized work.
        y, a, r, w = z % W, z//W % W, z//W**2 % W, z//W**3
        i = r ^ y ^ a
        change = lut[i, w] ^ lut[i, w ^ h]
        return z ^ change ^ (change*W**2) ^ (h*W**3)
    j = 0
    for h in range(Q):
        image = act(h, d)
        assert np.array_equal(act(h, image), d)
        for t in (1, 2, 4, 8):
            flip = t | (t*W)
            assert np.array_equal(act(h, d ^ flip), image ^ flip)
        j += sum((f[image[:W] % W] ^ f) == h)
    j /= Q*W
    close(scores.mean(), j)
    # Each compressed leaf is I/W. Its y,y' block norm is 1/W,
    # giving the following absolute bound for the matrix projection.
    counts = np.bincount(f, minlength=Q)
    bound = (counts @ counts)/(W*Q)
    assert j*j > bound
    print("joint flip trap J J^2 matrix bound", j, j*j, bound,
          "on", W**4 * Q, "dirty columns")


def main():
    full_control()
    physical = Counter(replay())
    print("verifier", sum(physical.values()), sorted(physical.items()))
    assert any(not good for bit, good, same in physical)
    # Affine companion. A genuine full data readout solves every b.
    rng = Random(582)
    t = chart(source(2, 'affine', 77))
    for _ in range(64):
        f = project(t, [rng.randrange(64) for _ in range(4)])
        if len(set(f)) == 16:
            break
    assert len(set(f)) == 16 and not any(decompose(2, f)[1])
    H = walsh(16)
    # Walsh basis with the known transpose correction and irrelevant row signs.
    U = H[:, f]
    for h in range(16):
        V = U.T @ np.diag(H[h]*4) @ U
        close(abs(V), (f[:, None] ^ f) == h)
    print("affine full rank", 16*16)
    # Independent medium-size collision checks on actual pulled-back coefficients.
    k = 7
    table = chart(source(k, 'product', 321))
    for _ in range(256):
        f = project(table, [rng.randrange(1 << (3*k)) for _ in range(2*k+2)])
        a, c = decompose(k, f)
        if rank(c) == k and min(
                [sum(bool(x >> (2*j) & 3) for j in range(k))
                 for x in range(1, 4**k) if rank(c+[int(f[x] ^ f[0])]) == k]) >= 3:
            break
    for u, v in (([0, 1], list(range(4))), ([0, 2], [0, 1, 2, 3, 12, 13, 14, 15])):
        d, totals = derivative(k, f, 2*k+2, u, v, 2)
        assert d >= 3
        print("derivative", k, d, len(u), len(v), sorted(totals.items()))
    # Direct syndrome collisions with a second nonzero long shift.
    u = int(next(x for x in range(1, len(f)) if rank(c+[int(f[x] ^ f[0])]) == k))
    print("long", derivative(k, f, 2*k+2, [0, u], [0, 1, u, u ^ 1], 2))


if __name__ == '__main__':
    main()
