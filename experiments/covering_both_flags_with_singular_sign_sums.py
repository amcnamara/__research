"""A saturated common list with no nonsingular linear combination.

Use a physical flag for a two-state game and a second flag for its tracial test.
All extraction uses local matrices on the original question spaces only.
"""
from itertools import product
import math
import numpy as np


def star(a):
    return a.conj().T


def op(a):
    return float(np.linalg.norm(a, 2))


def near(a, b, tol=1e-10):
    assert np.linalg.norm(a-b) < tol, np.linalg.norm(a-b)


def clip(h, r):
    w, v = np.linalg.eigh(h)
    return (v*np.clip(w, -r, r)) @ star(v)


def loss(t):
    return float(np.linalg.norm(t)**2)


def rotate(n, seed):
    rng = np.random.default_rng(seed)
    h = rng.normal(size=(n, n))+1j*rng.normal(size=(n, n))
    return np.linalg.qr(h)[0]


def instance(theta):
    swap = np.array([[0., 1.], [1., 0.]])
    e = np.eye(3)
    t = []
    for j in range(3):
        a, b = e[j], e[(j+1) % 3]
        t.append(np.kron(swap, 1j*(np.outer(a, b)-np.outer(b, a))/math.sqrt(2)))
    # Two unrelated choices of local basis. Bob is also perturbed in one block.
    l, r = rotate(6, 61), rotate(6, 17)
    A = [l@h@star(l) for h in t]
    b = np.diag([np.exp(1j*theta)]+[1.]*5)
    B = [r@b@h.conj()@star(b)@star(r) for h in t]
    for L in (A, B):
        near(sum(h@h for h in L), np.eye(6))
    v = np.eye(3).reshape(9)/math.sqrt(3)
    states = []
    for j in (0, 1):
        g = np.zeros((6, 6))
        g[3*j:3*j+3, 3*j:3*j+3] = v.reshape(3, 3)
        states.append((np.kron(l, r)@g.reshape(-1)))
    psi = np.stack(states, axis=-1)/math.sqrt(2)
    phi = psi[:, ::-1]
    M = psi@star(phi)
    near(M, star(M))
    near(np.linalg.norm(M, ord='nuc'), 1.)
    score = np.trace(M@sum(np.kron(a, b) for a, b in zip(A, B))).real
    xi = np.zeros((12, 12, 2), complex)
    xi[:6, :6] = psi.reshape(6, 6, 2)/math.sqrt(2)
    xi[6:, 6:] = phi.reshape(6, 6, 2)/math.sqrt(2)
    U = [np.kron(swap, h) for h in A]
    V = [np.kron(swap, h) for h in B]
    return U, V, xi, M, score


def discrepancy(A, B, xi):
    return loss(np.einsum('ij,jkl->ikl', A, xi)-np.einsum('ij,kjl->kil', B, xi))


def signed(L):
    return [sum(s*h for s, h in zip(u, L)) for u in product((-1, 1), repeat=3)]


def check_clips(A, B, xi, score):
    F, G = signed(A), signed(B)
    for H in F+G:
        # On the 6-dimensional questions a signed combination has rank 4.
        assert np.linalg.matrix_rank(H[6:, :6], tol=1e-8) == 4
    near(sum(discrepancy(x, y, xi) for x, y in zip(F, G))/8, 2*(1-score))
    for r in (.75, 1., 2., 4.):
        ups = [clip(h, r) for h in F]
        dns = [clip(h, r) for h in G]
        for x, y, u, v in zip(F, G, ups, dns):
            assert discrepancy(u, v, xi) <= discrepancy(x, y, xi)+1e-12
        for signs, cuts in ((F, ups), (G, dns)):
            near(sum(h@h for h in signs)/8, np.eye(12))
            fourth = sum(np.linalg.matrix_power(h, 4) for h in signs)/8
            second = sum(h@h for h in cuts)/8
            assert op(fourth) <= 3+1e-12 and op(np.eye(12)-second) <= 3/r**2+1e-12
    # All first and third order moments in six letters are odd in the flags.
    p = np.diag([1.]*6+[0.]*6)
    q = np.eye(12)-p
    for H in ups+dns:
        near(p@H, H@q)
    return ups, dns


def reconstruct(L):
    return [sum(sign[j]*h for sign, h in zip(product((-1, 1), repeat=3), L))/8
            for j in range(3)]


def cubics(L, reverse):
    out = 0
    for j in range(3):
        x, y, z = L[j:]+L[:j]
        out = out + (z@y@x if reverse else x@y@z)
    return (2j*math.sqrt(2))*out


def rational(x):
    return 2*x @ np.linalg.inv(np.eye(x.shape[1])+star(x)@x)


def tracialgame(theta):
    A, B, xi, M, score = instance(theta)
    F, G = check_clips(A, B, xi, score)
    U, V = reconstruct(F), reconstruct(G)
    near(np.stack(U), np.stack(A))
    near(np.stack(V), np.stack(B))
    # Multiplication is in the opposite order on the paired side, with
    # unchanged complex coefficients. Take the adjoint on Bob only at the end.
    left = cubics(U, False)[6:, :6]
    right = cubics(V, True)[:6, 6:]
    same = cubics(V, False)[:6, 6:]
    near(star(left)@left, np.eye(6))
    near(right@star(right), np.eye(6))
    correct = np.trace(M@np.kron(left, star(right))).real
    wrong = np.trace(M@np.kron(left, star(same))).real
    near(wrong, -correct)
    near(correct, score)
    assert correct > .9
    if theta == 0:
        near(1., score)
    # A deliberately biased sample converges under the bounded transform.
    for eps in (0., .02, .3):
        C = left+eps*U[1][6:, :6]
        D = rational(C)
        assert op(D) < 1+1e-11
        P = np.eye(6)-star(C)@C
        assert np.linalg.eigvalsh(P@P-np.eye(6)+star(D)@D).min() > -1e-10
    print("angle", theta, "list", score, "cubic", correct, "wrong order", wrong)


def sparse_direction():
    # A single clipped sum can lose mass even on average if R is too small.
    # Use a commuting subcase, with all coefficients equal.
    for n in (4, 8, 12):
        values = np.array([sum(t)/math.sqrt(n) for t in product((-1, 1), repeat=n)])
        near(np.mean(values**2), 1.)
        near(np.mean(values**4), 3-2/n)
        assert np.mean(np.minimum(1., values**2)) < .65


def halfcircle():
    # Integrate every interval between the finitely many break points.
    rng = np.random.default_rng(4009)
    worst = 0.
    for _ in range(200):
        a = rng.uniform(-math.pi, math.pi, 7)
        sign = rng.choice([-1, 1], (7, 1))
        jitter = rng.normal(size=(7, 3))*rng.random()
        b = -a[:, None]+(1-sign)*(math.pi/2)+jitter
        x = -a
        y = b.ravel()
        cuts = np.unique(np.r_[0., math.pi, (np.r_[x, y]+math.pi/2)%math.pi])
        th = (cuts[1:]+cuts[:-1])/2
        u = np.sign(np.cos(th[:, None]+a))
        v = np.sign(np.cos(b[None, :, :]-th[:, None, None]))
        scores = np.einsum('ki,kij,k->ij', u, v, np.diff(cuts)/math.pi)*sign
        d = 1-sign*np.cos(a[:, None]+b)
        near(1-scores, 2*np.arccos(np.clip(1-d, -1., 1.))/math.pi, 2e-8)
        assert np.all((1-scores)**2 <= 2*d+1e-12)
        worst = max(worst, np.max((1-scores)**2/(d+1e-14)))
    print("angular cases", 200*7*3, "max squared loss ratio", worst)


if __name__ == "__main__":
    for theta in (0., .01, .2, .7):
        tracialgame(theta)
    sparse_direction()
    halfcircle()
