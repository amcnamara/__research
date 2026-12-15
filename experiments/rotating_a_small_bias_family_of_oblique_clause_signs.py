"""Price both sign averages, translate a four-item computation and erase its index.

Use full matrices at five free bits. No large circuit is simulated. In particular
the exact signal transformations are evaluated through matrix functions, not
through synthesis at the asymptotic precision of the proof.
"""
from functools import lru_cache
from itertools import product
from math import log, pi, sqrt, tanh

import numpy as np

from copying_oblique_labels_of_public_clause_violations import Gates
from naming_a_multiparty_dnf_term_in_public_clause_activations import public_rows, verify
from one_activation_body_for_all_hashes_and_parity_masks import Alphabet, HashBody, parity
from returning_from_the_neighbors_of_a_public_cubic_solution import dual, mv, tilted
from rotating_the_public_clauses_before_a_forced_reply import clause

D = 5
N = 1 << D
A = [1, 30, 5, 22, 24]  # x0,x1,p0,p1,p2 on free bits
INDEX = dual(A, D)
CHECK = [(7 << 1) | 1, (8 | 16 | 64) << 1, (16 | 32 | 128) << 1]
HIST = CHECK + [v for v in [5, 10, 14, 18, 26, 3, 5, 3, 9, 27, 2, 60]]
BETA = log(8)/8
I = np.eye(N)
ONES = np.ones(N)/sqrt(N)


def physical(u):
    return u % 4 + 4*(1 ^ parity(u & 3)) + 8*(u >> 2) + 64*parity(u & 12) + 128*parity(u & 24)


WORDS = [physical(mv(A, y)) for y in range(N)]
assert len(set(WORDS)) == N and all(
    not parity(h & (2*x+1)) for h in CHECK for x in WORDS)
assert [mv(A, 1 << j) for j in range(D)] == HIST[3:8]


def constraints(excluded):
    odd = [clause((0, 1, 2), i) for i in excluded]
    pad = [clause((3, 4, 5), i << 3) for i in range(1, 8)]
    more = [clause((5, 6, 7), i << 5) for i in range(1, 8)]
    return odd, pad, more


def opnorm(U):
    return np.linalg.norm(U, 2)


def sym(X):
    return (X+X.conj().T)/2


def phase(H, t=pi):
    assert opnorm(H-H.conj().T) < 1.e-8
    eig, w = np.linalg.eigh(H)
    return (w*np.exp(-1j*t*eig))@w.conj().T


def maps(odd, pad):
    # This finite input allows both bit projections by *positive* unions.
    # Nontrivial shifted-pattern reads have a separate unmodified test.
    B = tilted(D, -BETA)
    gates = Gates(B, WORDS, {c: c for c in odd+pad})
    obs = {c: (I-u)/2 for c, u in gates.ref.items()}
    tile = {}
    for c, h in product(odd, pad):
        u = sum(1 << (abs(t)-1) for t in c+h if t < 0)
        if parity(u & 7) != 1:
            assert np.trace(obs[c]) < 1.e-8
            continue
        tile[mv(INDEX, (u & 3) | ((u >> 3) << 2))] = gates.meet([obs[c], obs[h]])
    W = gates.support(tile.values())
    bits = []
    for j in range(D):
        L, R = [gates.support(g for y, g in tile.items() if (y >> j) & 1 == a)
                for a in range(2)]
        bits.append((L-R)@np.linalg.pinv(L+R, rcond=1.e-10, hermitian=True))
    op = [W]
    for f in bits:
        op += [f@x for x in op]
    # Only the checks use a column decomposition.
    use = sorted(tile)
    J = B[:, use]
    G = J.T@J
    eig, w = np.linalg.eigh(G)
    P = J@((w/np.sqrt(eig))@w.T)
    assert opnorm(W-P@P.T) < 1.e-8
    for p, X in enumerate(op):
        assert opnorm(X-J@np.diag([(-1)**parity(p & y) for y in use])
                      @np.linalg.pinv(J)) < 1.e-8
    return W, op, P, J, use


@lru_cache(None)
def ag(m):
    """Alon-Goldreich-Hastad-Peralta powering. All 2^(2m) seeds."""
    if m == 0:
        return np.ones(N)/N
    field = Alphabet(m)
    assert field.degree == m
    count = np.zeros(N)
    for x in range(field.q):
        rows = [field.power(x, k) for k in range(D)]
        for y in range(field.q):
            count[mv(rows, y)] += 1
    return count/count.sum()


def twirl(op, P, J, use, m, beta=BETA):
    weights = ag(m)
    chars = np.array([[(-1)**parity(p & y) for y in range(N)] for p in range(N)])
    bias = max(abs(chars@weights)[1:])
    assert (bias == 0 if not m else bias <= (D-1)*2.**(-m))
    S = sum(w*(U.T@U) for w, U in zip(weights, op))
    eig, B = np.linalg.eigh(S)
    r = eig > 1.e-9
    assert np.count_nonzero(r) == len(use)
    plus = (B[:, r]*np.sqrt(eig[r]))@B[:, r].T
    minus = (B[:, r]/np.sqrt(eig[r]))@B[:, r].T
    M = minus@minus
    Z = [sym(plus@U@minus) for U in op]
    X = [-sum(a*chars[p, 1 << j]*(V@M@V)
              for p, (a, V) in enumerate(zip(weights, Z)))/tanh(beta) for j in range(D)]
    edge_error = 0.
    for j in range(D):
        K = np.array([[float(y == (z ^ (1 << j))) for y in use] for z in use])
        edge_error = max(edge_error, opnorm(X[j]-P@K@P.T))
    gap = opnorm(J@J.T-M)
    if not m:
        assert gap+edge_error < 1.e-8
    return X, Z, (bias, gap, edge_error)


def rows_to_identity(rows):
    A0 = rows.copy()
    gates = []
    for j in range(D):
        if not (A0[j] >> j & 1):
            k = next(k for k in range(j+1, D) if A0[k] >> j & 1)
            gates.append((k, j))
            A0[j] ^= A0[k]
        for k in range(D):
            if k != j and (A0[k] >> j & 1):
                gates.append((j, k))
                A0[k] ^= A0[j]
    assert A0 == [1 << j for j in range(D)]
    return gates


def drive(W, X, Z, odd, mask):
    # This routine sees the signed forbidden triples, never the witness.
    # A mask means the logical label y xor mask.
    ZZ = [(-1)**parity(mask & p)*U for p, U in enumerate(Z)]
    H = [phase((W-(X[j]+ZZ[1 << j])/sqrt(2))/2) for j in range(D)]
    U = I
    for h in H:
        U = h@U
    U = H[1]@H[0]@U

    def test(a):
        return sum((-1)**parity(a & w)*ZZ[w] for w in range(4))/4

    # Reflect each forbidden low pattern. Even words are already excluded.
    for c in odd:
        x = sum(1 << (abs(t)-1) for t in c if t < 0)
        if parity(x):
            U = phase(test(x & 3))@U
    both = H[1]@H[0]
    U = both@phase(test(0))@both@U
    for j, k in rows_to_identity(A):
        U = phase(sym((W-ZZ[1 << j])@(W-X[k]))/4)@U
    # Translate to the first neighbor, then remove bit 0 of the mask FIRST.
    flip = [phase((W-X[j])/2) for j in range(D)]
    U = flip[0]@U
    for j in range(D):
        if mask >> j & 1:
            U = flip[j]@U
    return U, flip


def fanout(W, Z, U, flip):
    # Coherently choose 0,...,4, then uncompute the entire three-bit
    # ancillary index from the first three padding coordinates.
    amp = np.zeros(8)
    amp[:D] = 1/sqrt(D)
    v = amp-np.eye(8)[0]
    prep = np.eye(8)-2*np.outer(v, v)/(v@v)
    out = np.kron(prep, U).reshape(8, N, -1)
    for j in range(1, D):
        out[j] = flip[0]@flip[j]@out[j]
    char = np.array([[(-1)**parity(x & y) for y in range(8)] for x in range(8)])
    sigs = [mv(A, 1 << j) >> 2 for j in range(D)]
    assert len(set(sigs)) == D and 0 not in sigs
    F = np.kron(char/sqrt(8), I)
    kick = (F@out.reshape(8*N, -1)).reshape(8, N, -1)
    match = [sum((-1)**parity(s & x)*Z[
        (A[2] if x & 1 else 0) ^ (A[3] if x & 2 else 0) ^ (A[4] if x & 4 else 0)]
        for x in range(8))/8 for s in sigs]
    for j in range(8):
        kick[j] = phase(sum((m for k, m in enumerate(match) if parity(k & j)),
                            np.zeros_like(W)))@kick[j]
    return F@kick.reshape(8*N, -1), out.reshape(8*N, -1)


def public(body, V):
    # All work, both polarities, the response coin and the inverse.
    valid = np.array([body.verified(x) for x in WORDS])
    tags = [body.field.tag(x, body.t) for x in WORDS]
    assert opnorm(V.conj().T@V-np.eye(len(V))) < 1.e-8
    s = np.zeros(len(V))
    s[:N] = ONES
    got = V@s
    hit = sum(abs(got[y])**2 for y in range(len(V)) if valid[y % N])
    data = np.empty((len(V), 128, 2), complex)
    for i, a in enumerate(got):
        y = i % N
        if valid[y]:
            vals = np.array([(-1)**(parity(tags[y] & m) ^ z)
                             for z in range(2) for m in range(64)])
            data[i] = a*vals[:, None]/sqrt(2)
        else:
            data[i] = a*np.array([1., -1.])/sqrt(2)
    data[:, 64:] *= -1
    ret = (V.conj().T@data.reshape(len(V), -1)).reshape(data.shape)
    clean = s@ret.sum(axis=2)/sqrt(2)
    assert np.max(abs((abs(ret)**2).sum(axis=(0, 2))-1)) < 1.e-8
    for z, mask in product(range(2), [1471, 1472]):
        h = body.history(3, 4, HIST, mask, z)
        for b, trial in enumerate(public_rows(body, None, h)):
            for x, tag, ok in zip(WORDS, tags, valid):
                result = verify(body, h, b, trial, body.complete(h, b, [x]))
                assert result == (ok and b == z ^ parity(mask & tag))
    assert max(abs(clean[:64]-hit*np.array(
        [sum((-1)**parity(a & tag) for tag, ok in zip(tags, valid) if ok)
         for a in range(64)]))) < 1.e-8
    assert max(abs(clean[:64]-clean[64:])) < 1.e-8
    return hit


def run(excluded, full=False):
    odd, pad, more = constraints(excluded)
    body = HashBody(8, odd+pad+more)
    W, op, P, J, use = maps(odd, pad)
    target = [y for y, x in enumerate(WORDS) if body.verified(x)]
    assert len(target) <= 1
    print("body", body.n, len(body.base), "orientation", target, "covered", len(use))
    for m in ([0, 3, 8] if full else [0]):
        X, Z, stats = twirl(op, P, J, use, m)
        U, flip = drive(W, X, Z, odd, 3)
        cleared, dirty = fanout(W, Z, U, flip)
        hit = public(body, cleared)
        if target:
            y = target[0]
            assert all(y ^ (1 << i) in use for i in range(D))
            ray = tilted(D, BETA)[:, y]
            idle = np.kron(np.r_[np.ones(D)/sqrt(D), np.zeros(8-D)], ray)
            assert np.linalg.norm(cleared[:, :N]@ray-idle) < 1.e-8
            if m == 0:
                # On the full logical cube the virtual program is exact.
                classical = [I[np.arange(N) ^ (1 << j)] for j in range(D)]
                diag = [np.diag([(-1)**parity(p & a) for a in range(N)]) for p in range(N)]
                for mask in range(N):
                    force, _ = drive(I, classical, diag, odd, mask)
                    assert abs((force@ONES)[y ^ 1]) > 1-1.e-8
            # Isolate the fanout from the cost of initializing a masked
            # computation on this deliberately tiny incomplete cube.
            x = P[:, use.index(y ^ 2)]
            if m == 0:
                assert opnorm((flip[1]@flip[0]@x-P[:, use.index(y ^ 1)])[:, None]) < 1.e-8
                assert np.linalg.norm(flip[0]@flip[1]@x-P[:, use.index(y ^ 1)]) > 1
            o = np.zeros(8*N, complex)
            o[:N] = U.conj().T@P[:, use.index(y ^ 1)]
            clear = cleared@o
            missed = dirty@o
            if m == 0:
                assert np.linalg.norm(clear[N:]) < 1.e-8
                assert abs(np.linalg.norm(missed[N:])**2-.8) < 1.e-8
            print(" m", m, "bias %.8g metric %.8g edge %.8g" % stats,
                  "hit %.8g fan %.8g dirty %.8g leak %.8g" %
                  (hit, np.linalg.norm(clear[y::N])**2, np.linalg.norm(missed[y::N])**2,
                   np.linalg.norm(clear[N:])**2))
        else:
            assert hit == 0.
            print("no valid lifted word, hit", hit)



def missing_path():
    # A different public basis. Each single neighbor is present, but
    # three two-flip bridge vertices fail the original group test in W.
    rows = [29, 2, 21, 6, 24]
    assert len({mv(rows, y) for y in range(N)}) == N
    cols = [mv(rows, 1 << j) for j in range(D)]
    def present(k):
        return (k & 3) != 0 and (k >> 2) != 0
    assert all(present(c) for c in cols)
    assert [present(cols[0] ^ c) for c in cols[1:]] == [True, False, False, False]
    print("all five neighbors retained, only one of four bridges")


if __name__ == "__main__":
    run([w for w in range(8) if w != 1], True)
    run([w for w in range(8) if w != 7])
    run(list(range(8)))
    missing_path()
