"""Complex integer contraction of a two-step prefix with a retained suffix.

Use NumPy. State order is a,b,s,m. The target at stage j is respectively
a or b. Every four by four block for the pair (target,memory) has
amplitude denominator 50, common to all four labels.
"""
from fractions import Fraction as F
from itertools import product
from functools import cache
import numpy as np

T = range(2)
L = range(4)
I = np.eye(2, dtype=complex)
SCALE = 2500
STATE = np.array([1, 2j, 3+1j, 0, 1j, -2, 1+2j, -1j, 0, 1, 2j, 1, -2j, 1+1j, 2, 0])
W = int(np.vdot(STATE, STATE).real)


def abs2(u):
    return u.real*u.real+u.imag*u.imag


def adj(m):
    return m.conj().T


@cache
def gate(j, c, s, overlap, reset):
    # c is the other bit. At the first step record c with a selected
    # overlap, independent of the random-unitary branch.
    u, v = ((4, 3) if j else (3, 4))
    a, b = overlap if not j and c else (5, 0)
    first = np.array([[1, 1], [1, -1]], complex)
    U = np.kron(first, first)
    if s and not j:
        # The second suffix has zero prefix weights on some old words.
        U = 2*np.eye(4, dtype=complex)
    for t in L:
        U[:, t] *= 1j**((t*t+t+c*t+s+j*t) % 4)
        U[t] *= 1j**((t+c+j) % 4)
    V = U.copy()
    V[:, 1::2] *= 1j
    V = V[[1, 0, 3, 2]]
    A = np.array([u*a*U, u*b*U, v*a*V, v*b*V])
    if reset and s and not j:
        A[:] = 0
        for t in T:
            A[2*t, :2, 2*t:2*t+2] = 10*a*I
            A[2*t+1, :2, 2*t:2*t+2] = 10*b*I
    assert np.array_equal(sum(adj(B)@B for B in A), SCALE*np.eye(4))
    V = A.reshape(4, 16)
    gram = V@adj(V)
    assert gram[0, 0]*gram[2, 2] != abs2(gram[0, 2]) if a else gram[1, 1]*gram[3, 3] != abs2(gram[1, 3])
    assert np.array_equal(a*A[1::2], b*A[0::2])
    # Every real and imaginary entry is an integer.
    assert np.array_equal(A, A.round())
    return A


def forward(overlap, reset):
    # Full Kraus operators of each step, all output words and labels.
    step = np.zeros((2, 4, 16, 16), complex)
    for j, a, b, s, m in product(T, repeat=5):
        bit, c = (b, a) if j else (a, b)
        A = gate(j, c, s, overlap, reset)
        for y, l in product(T, repeat=2):
            out = 8*a+4*y if j else 8*y+4*b
            step[j, :, out+2*s+l, 8*a+4*b+2*s+m] = A[:, 2*y+l, 2*bit+m]
    trajectories = np.vstack([step[1, f]@step[0, e] for e, f in product(L, repeat=2)])
    assert np.array_equal(adj(trajectories)@trajectories, np.eye(16)*SCALE**2)
    for a, b in product(T, repeat=2):
        indices = [16*tag+8*a+4*b+d for tag in range(16) for d in L]
        R = trajectories[indices]
        amplitude = R@STATE
        yield (a, b), adj(R)@R, F(int(np.vdot(amplitude, amplitude).real), W*SCALE**2)


def pull(A, B, y, b, c, H):
    def take(M, x):
        return M[:, 2*y:2*y+2, 2*x:2*x+2]
    return sum(adj(U)@H@V for U, V in zip(take(A, b), take(B, c), strict=True))


def reverse(z, s, overlap, reset):
    a, b = z
    c = 2 if reset else 1
    p = {}
    A = gate(1, a, s, overlap, reset)
    for v in T:
        B = pull(A, A, b, v, v, I)
        t = int(np.trace(B).real)
        if not t:
            continue
        chance = F(t, 2*SCALE)
        C = gate(0, v, s, overlap, reset)
        for u in T:
            G = pull(C, C, a, u, u, B)
            w = int(np.trace(G).real)
            if not w:
                continue
            for m in T:
                p[8*u+4*v+2*s+m] = chance*F(w, t*c*SCALE)*F(int(G[m, m].real), w)
    return p


def experiment(overlap, reset):
    C = 4 if reset else 2
    law = []
    marginal = {}
    for z, P, prob in forward(overlap, reset):
        mean = second = F()
        zero = 0
        mass = F()
        neg = 0
        for s in T:
            p = reverse(z, s, overlap, reset)
            A = gate(1, z[0], s, overlap, reset)
            indices = [4*j+2*s+m for j, m in product(L, T)]
            losses = 1-sum(p.values())
            assert losses >= 0
            mass += losses*F(sum(int((STATE[i].conjugate()*STATE[i]).real) for i in indices), W)
            for i, l in product(indices, repeat=2):
                B = pull(A, A, z[1], (i >> 2) & 1, (l >> 2) & 1, I)
                U = gate(0, (i >> 2) & 1, s, overlap, reset)
                V = gate(0, (l >> 2) & 1, s, overlap, reset)
                G = pull(U, V, z[0], i >> 3, l >> 3, B)
                assert G[i & 1, l & 1] == P[i, l]
                assert P[i, l ^ 2] == 0
                marginal[z, i] = int(P[i, i].real)
                assert p.get(l, 0) == F(int(P[l, l].real), C*SCALE**2)

                def q(i, l):
                    return F(int((STATE[i]*STATE[i].conjugate()).real*P[l, l].real), W*SCALE**2)
                x = q(i, l)
                y = q(l, i)
                t = F(int((STATE[i].conjugate()*P[i, l]*STATE[l]).real), W*SCALE**2)
                if not x+y:
                    zero += 1
                    assert t == 0
                    continue
                h = C*2*t/(x+y)
                neg += h < 0
                assert abs(h) <= C
                mass += x/C
                mean += x*h/C
                second += x*h*h/C
        assert mass == 1 and mean == prob and mean**2 <= second <= C
        law.append(prob)
        print(overlap, reset, z, prob, second, neg, zero, flush=True)
    assert sum(law) == 1
    return law, marginal


def checks():
    init = STATE.reshape(4, 4)
    assert init[0, 0]*init[1, 2] != init[1, 0]*init[0, 2]
    assert STATE[0]*STATE[3] != STATE[1]*STATE[2]
    for reset in (False, True):
        # Check equality on all matrix units of the entire target and
        # memory at each fixed context.
        common = None
        for overlap in ((5, 0), (3, 4), (0, 5)):
            channels = []
            for j, c, s in product(T, repeat=3):
                G = gate(j, c, s, overlap, reset)
                channels.append(tuple(sum(np.kron(K, K.conj()) for K in G).flat))
                Q = sum(K@adj(K) for K in G)
                entries = [int(x.real) for x in np.diag(Q)]
                assert max(entries) == SCALE*(2 if reset and s and j == 0 else 1)
                assert np.array_equal(Q, np.diag(entries))
            law, diag = experiment(overlap, reset)
            if common is None:
                common = channels, diag
            assert common == (channels, diag)
            if overlap == (5, 0):
                clear = law
            elif overlap == (3, 4):
                mid = law
            else:
                assert [3*a+2*b for a, b in zip(clear, law)] == [5*x for x in mid]
                assert [clear[0], mid[0], law[0]] == ([F(25, 56), F(49, 120), F(59, 168)] if reset
                                                      else [F(17, 168), F(19, 120), F(41, 168)])


if __name__ == "__main__":
    checks()
