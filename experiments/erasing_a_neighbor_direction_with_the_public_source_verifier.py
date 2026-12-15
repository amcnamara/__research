"""Keep both accepted words, arbitrary work and the original affine row.

The dense test evaluates the indicated spectral blocks directly. The truth
table used to contract small diagonal tests here is replaced by a reversible
counter on the actual shifted clauses in the asymptotic schedule.
"""
from itertools import combinations, product
from math import log, pi, sqrt, tanh
from random import Random

import numpy as np

from copying_oblique_labels_of_public_clause_violations import Gates
from measuring_one_prefix_of_a_cubic_reflection_schedule import independent
from naming_a_multiparty_dnf_term_in_public_clause_activations import public_rows, verify
from one_activation_body_for_all_hashes_and_parity_masks import HashBody, parity
from returning_from_the_neighbors_of_a_public_cubic_solution import dual, mv, tilted
from rotating_a_small_bias_family_of_oblique_clause_signs import phase, twirl
from rotating_the_public_clauses_before_a_forced_reply import clause

D, N = 5, 32
I = np.eye(N)
UNITS = [1 << j for j in range(D)]
CH = np.array([[(-1)**parity(y & p) for y in range(N)] for p in range(N)])
BETA = log(6)/6
PLANT = 38
ROW = 39   # the sixth bit plus the first three
HIST = [(ROW << 1) + parity(ROW & PLANT), 39, 13, 63, 2, 10, 18]
TAGS = [[sqrt(.75), .5], [sqrt(.75), -.5]]


def source():
    terms = []
    for sites in combinations(range(6), 3):
        mask = sum(1 << i for i in sites)
        terms.extend(clause(sites, a) for a in range(64)
                     if not a & ~mask and (a ^ PLANT) & mask not in (0, mask))
    return HashBody(6, terms)


def chart(delta, dead):
    rows = [p for p in range(N) if parity(delta & p)]
    Random(83).shuffle(rows)
    rows = independent(rows)
    assert len(rows) == D
    rows.append(rows[0] ^ rows[1] ^ rows[2])
    assert mv(rows, delta) == 63
    b = 32*(parity(ROW & PLANT) ^ dead)
    words = [b ^ mv(rows, y) for y in range(N)]
    assert all(not parity((HIST[0] ^ dead) & (2*x + 1)) for x in words)
    return rows, b, words


def blocks(body, rows, b, words):
    B = tilted(D, -BETA)
    gates = Gates(B, words, {c: c for c in body.source})
    W = gates.support((I-U)/2 for U in gates.ref.values())
    signs = []
    # For each invalid word, each physical position belongs to some
    # violated triple at that word. Hence both sides are direct unions.
    for i in range(len(rows)):
        L, R = [gates.support((I-U)/2 for c, U in gates.ref.items()
                              if (i+1)*(-1)**a in c) for a in range(2)]
        assert np.linalg.norm(gates.support([L, R])-W) < 1.e-8
        signs.append((L-R)@np.linalg.pinv(L+R, rcond=1.e-10, hermitian=True))
    op = [W]
    for p in dual(rows, D):
        A = W*(-1)**parity(p & b)
        for i, Z in enumerate(signs):
            if p >> i & 1:
                A = Z@A
        op += [A@S for S in op]
    # Only check values and compare with coordinate formulas here.
    use = [j for j, x in enumerate(words) if not body.verified(x)]
    J = B[:, use]
    u, _, v = np.linalg.svd(J, full_matrices=False)
    P = u@v
    for p, A in enumerate(op):
        assert np.linalg.norm(A-(J*CH[p, use])@np.linalg.pinv(J)) < 1.e-8
    X, Z, stats = twirl(op, P, J, use, 0, BETA)
    assert max(stats) < 1.e-8
    return W, P, use, Z, [phase((W-T)/2) for T in X]


def conditional(a, proj, bit):
    # Data first, arbitrary records, final record is toggled by bit.
    hit = np.einsum('xy,y...->x...', proj, a, optimize=False)
    return (a-hit)+hit[..., np.arange(a.shape[-1]) ^ bit]


def stages(body, words, W, Z, flips, mask, full):
    # data x prior work x acceptance x index, possibly batched at position 1
    def accepted(shift):
        values = np.array([int(body.verified(words[y ^ shift])) for y in range(N)])
        return np.einsum('p,pxy->xy', CH@values / N, Z)
    mul = lambda A, u: np.einsum('xy,y...->x...', A, u, optimize=False)
    c = (-1)**(mask & 1)
    angle = phase((W-c*Z[1])/2, -pi/3)
    p = accepted(mask)
    work = np.array([[sqrt(.75), -.5], [.5, sqrt(.75)]])
    sign = (I-W)+c*Z[1]
    proto = np.r_[np.ones(D)/sqrt(D), np.zeros(8-D)]
    v = proto - np.eye(8)[0]
    fan = np.eye(8)-2*np.outer(v, v)/(v@v)
    # On the accepted flag, move to unit 0, remove the mask in order,
    # then use the two-flip bridge forward to the selected unit.
    translate = flips[0]
    for j in range(D):
        if mask >> j & 1:
            translate = flips[j]@translate
    move = [translate] + [flips[0]@flips[j]@translate for j in range(1, D)]
    move.extend([I, I, I])
    erasers = [accepted(k) for k in UNITS] if full else []

    def act(u, back=False):
        u = u.copy()
        if not back:
            u = np.einsum('ij,x...jkl->x...ikl', work, u)
            u = mul(angle, u)
            u[..., 1, :, :] = mul(sign, u[..., 1, :, :])
            u = conditional(u.swapaxes(-1, -2), p, 1).swapaxes(-1, -2)
        marked = u[..., 1, :]
        if back:
            for j, V in reversed(list(enumerate(erasers))):
                marked = conditional(marked, V, j)
        else:
            marked = marked@fan
        for j, A in enumerate(move):
            marked[..., j] = mul(A.conj().T if back else A, marked[..., j])
        if back:
            marked = marked@fan
        else:
            for j, V in enumerate(erasers):
                marked = conditional(marked, V, j)
        u[..., 1, :] = marked
        if back:
            u = conditional(u.swapaxes(-1, -2), p, 1).swapaxes(-1, -2)
            u[..., 1, :, :] = mul(sign, u[..., 1, :, :])
            u = mul(angle.conj().T, u)
            u = np.einsum('ji,x...jkl->x...ikl', work, u)
        return u
    return act


def check_inverse(out, act, initial, valid, tags):
    assert np.linalg.norm(act(out, True)-initial) < 1.e-8
    # Backwards through every dirty branch. For a fair fresh response on
    # failure the inverse Hadamard on the coin returns one, not zero.
    data = np.zeros((N, 16, 2, 2, 2, 8), dtype=complex)
    for y, z, h, ok in product(range(N), range(2), range(8), range(2)):
        hit = y in valid and ok
        val = (-1)**(z ^ parity(h & tags[y])) if hit else 1
        data[y, 8*z+h, 1-int(hit), :, ok, :] = out[y, :, ok, :]*val*(-1)**z
    ret = act(data, True)
    assert max(abs((abs(ret)**2).sum(axis=(0, 2, 3, 4, 5))-1)) < 1.e-8
    clean = np.einsum('xijk,xhijk->h', initial, ret[:, :, 0])
    weights = (abs(out[:, :, 1, :])**2).sum(axis=(1, 2))
    want = [sum((-1)**parity(h & tags[y])*weights[y] for y in valid)
            for h in range(8)]
    assert max(abs(clean-np.tile(want, 2))) < 1.e-8


def lifts(body, words, dead):
    flags = HIST.copy()
    flags[0] ^= dead
    tags = [body.field.tag(x, body.t) for x in words]
    valid = [i for i, x in enumerate(words) if body.verified(x)]
    assert len(valid) == (0 if dead else 2)
    for z, distinct in product(range(2), repeat=2):
        mask = 1
        if distinct:
            mask = next(1 << i for i in range(body.D)
                        if parity((tags[0] if dead else tags[valid[0]]) & (1 << i))
                        != parity((tags[1] if dead else tags[valid[1]]) & (1 << i)))
        h = body.history(1, 4, flags, mask, z)
        for ans, trial in enumerate(public_rows(body, None, h)):
            for i, x in enumerate(words):
                assert verify(body, h, ans, trial, body.complete(h, ans, [x])) == (
                    i in valid and z ^ parity(tags[i] & mask) == ans)
    return valid, tags


def metric(P, use, valid):
    if not valid:
        return
    neighbors = [[i ^ k for k in UNITS] for i in valid]
    common = set.intersection(*(set(a) for a in neighbors))
    V = np.array([np.isin(use, a) for a in neighbors]).T / sqrt(D)
    if common:
        assert len(common) == 2 and abs((V.T@V)[0, 1]-.4) < 1.e-8
        print(" ambiguous", sorted(common), "overlap", (V.T@V)[0, 1])
        return
    C = I[:, valid]
    v = np.array([np.isin(range(N), a) for a in neighbors]).T / sqrt(D)
    G = tilted(D, BETA)[:, valid]
    t = sqrt(D)*tanh(BETA/2)
    a = np.linalg.norm(P@V-v, 2)
    b = np.linalg.norm(G-C-t*v, 2)
    H = C.T@P@V
    assert np.linalg.norm(G.T@P@V) < 1.e-8
    rate = t*(1-a*a/2)-b
    sig = np.linalg.svd(H, compute_uv=False)
    assert min(sig) >= rate-1.e-8
    print(" rate %.9f sv %.9f %.9f cross %.9f" % (rate, min(sig), max(sig), H[0, 1]))


def run(body, delta, dead=False):
    rows, b, words = chart(delta, dead)
    valid, tags = lifts(body, words, dead)
    print("delta", delta, "dead", dead, "labels", valid)
    W, P, use, Z, flips = blocks(body, rows, b, words)
    metric(P, use, valid)
    initial = np.zeros((N, 2, 2, 8), dtype=complex)
    initial[:, 0, 0, 0] = 1/sqrt(N)
    stats = []
    for mask in range(N):
        act = stages(body, words, W, Z, flips, mask, True)
        out = act(initial)
        assert abs(np.linalg.norm(out)-1) < 1.e-8
        if mask in (0, 4, 9, 21):
            check_inverse(out, act, initial, valid, tags)
        if not valid:
            assert np.linalg.norm(out[:, :, 1, :]) < 1.e-8
            continue
        dirty = stages(body, words, W, Z, flips, mask, False)(initial)
        hit = lambda x: np.linalg.norm(x[valid, :, 1, :])**2
        leak = np.linalg.norm(out[:, :, 1, 1:])**2
        path = [mask, mask ^ 1]
        for k in UNITS:
            if k & mask:
                path.append(path[-1] ^ k)
        ok = not set(path + [1 ^ k for k in UNITS[1:]]) & {0, delta}
        if ok and delta.bit_count() >= 3:
            assert leak < 1.e-8
            expect = np.zeros_like(out[:, :, 1, 0])
            for y in valid:
                v = sum(P[:, use.index(y ^ k)] for k in UNITS)/sqrt(D)
                r = P[:, use.index(y ^ mask)].sum()/sqrt(N)
                record = np.array(TAGS[y & 1])*np.exp(1j*pi*(y & 1)/3)
                expect += r * np.outer(v, record)
            assert np.linalg.norm(expect-out[:, :, 1, 0]) < 1.e-8
        stats.append((ok, hit(out), hit(dirty), leak))
    if valid:
        stats = np.array(stats)
        print(" routes", int(stats[:, 0].sum()), "hit %.9f dirty %.9f leak %.9f" %
              tuple(stats[:, 1:].mean(axis=0)))
        if delta.bit_count() >= 3:
            assert stats[:, 1].mean() > stats[:, 2].mean() > 0
        else:
            assert stats[:, 3].mean() > 1.e-3


if __name__ == "__main__":
    sample = source()
    print("body", sample.n, len(sample.base))
    for dif in (31, 7, 3):
        run(sample, dif)
    run(sample, 31, True)
