"""Small independent three-send test. All physical kets include the reference."""
import math
from itertools import product

import numpy as np


def marginal(psi, keep):
    dims = [2, 2, 2, psi.shape[-1]]
    rest = tuple(i for i in range(4) if i not in keep)
    w = psi.reshape(dims).transpose(keep+rest).reshape(math.prod(dims[i] for i in keep), -1)
    return w @ w.conj().T


def entropy(psi, keep):
    p = np.linalg.eigvalsh(marginal(psi, keep))
    p = p[p > 1e-14]
    return -p @ np.log2(p)


def exp_i(h):
    val, vec = np.linalg.eigh(h)
    return (vec * np.exp(1j*val)) @ vec.conj().T


I = np.eye(2)
R = np.eye(8).reshape((2, 2, 2, 8)).transpose((2, 1, 0, 3)).reshape(8, 8)


def fixture():
    # A M B R and two interleaved, noncommuting gates on the appropriate side.
    p = np.array([[1,2j],[1j,0],[0,1],[1,-1j],[0,2],[1,1],[0,0],[0,0]], complex)
    rng = np.random.default_rng(371)

    def gate():
        u = rng.normal(size=(4, 4)) + 1j*rng.normal(size=(4, 4))
        return exp_i((u+u.conj().T)/3)

    return p/np.linalg.norm(p), [np.kron(I, gate()), np.kron(gate(), I), np.eye(8)]


def records(psi, gates):
    cost = 0
    data = []
    for j, gate in enumerate(gates):
        order = (2, 1, 0) if j % 2 else (0, 1, 2)
        a, m, b = order
        cost += (entropy(psi, (m, b)) + entropy(psi, (3, b))
                 - entropy(psi, (b,)) - entropy(psi, (3, m, b)))/2
        data.append([marginal(psi, k) for k in ((a,), (a, m), (m, b), (b,))])
        psi = gate @ psi
    return data, cost


def powered(rho, t, eps):
    p, v = np.linalg.eigh(rho)
    assert min(p) >= -1e-13
    p = (1-eps)*p + eps/len(p)
    return (v * np.exp(1j*t*np.log(p))) @ v.conj().T


def local(record, t, eps, wrong=False):
    a, am, mb, b = record
    eps0 = 0.8 if wrong else eps
    x = np.kron(powered(a, t, eps0), I) @ powered(am, -t, eps)
    y = powered(mb, -t, eps) @ np.kron(I, powered(b, t, eps0))
    return x, y


def channel(gates, data, z, w, eps, wrong=False):
    T = np.eye(8)
    for i, record in enumerate(data):
        x, y = local(record, [z, w][i % 2], eps, wrong)
        block = np.kron(I, y) @ np.kron(x, I)
        if i % 2:
            block = R @ block @ R
        T = gates[i] @ block @ T
    return T


def dag(a):
    return a.conj().T


def op(a):
    return float(np.linalg.norm(a, 2))


def blocks(data, gates, times, eps):
    # Real transfer split along both bond labels. Reassemble after applying
    # the gate on the receiving side. No partial trace of the input is used here.
    A = [np.eye(4)]
    B = [np.eye(2)]
    for j, (record, gate) in enumerate(zip(data, gates)):
        x, y = local(record, times[j % 2], eps)
        S = [x[i::2] for i in range(2)]
        D = [y[:, 2*i:2*i+2] for i in range(2)]
        if j % 2:
            swap = np.eye(4)[[0, 2, 1, 3]]
            S, D = [gate[::2, ::2] @ swap @ d for d in D], [s @ swap for s in S]
        else:
            D = [gate[:4, :4] @ d for d in D]
        A = [s @ a for a in A for s in S]
        B = [d @ b for b in B for d in D]
    out = sum(np.kron(a, b) for a, b in zip(A, B))
    assert op(out-channel(gates, data, *times, eps)) < 1e-12
    return A, B


def faces(data, gates, eps):
    for u, v in ((0.5, 0), (0, 0.5)):
        t = .27+1j*u, -.51+1j*v
        A, B = blocks(data, gates, t, eps)
        r = op(sum(a @ dag(a) for a in A))
        c = op(sum(dag(b) @ b for b in B))
        l = op(sum(dag(a) @ a for a in A))
        s = op(sum(b @ dag(b) for b in B))
        if not u:
            r, c, l, s = l, s, r, c
        assert max(r, c) < 1+2e-12
        assert l*s > 1.8
    # Both upper shifts give a contraction, with neither mixed orientation
    # required of this particular wire decomposition.
    times = .27+.5j, -.51+.5j
    A, B = blocks(data, gates, times, eps)
    norms = [op(sum(a @ dag(a) for a in U)) for U in (A, B)]
    cols = [op(sum(dag(a) @ a for a in U)) for U in (A, B)]
    squares = norms[0]*cols[1], norms[1]*cols[0]
    print('corner decomposition costs squared', *squares)
    assert min(squares) > 1.3
    assert op(channel(gates, data, *times, eps)) <= 1+2e-12


def audit():
    psi, gates = fixture()
    data, cost = records(psi, gates)
    ranks = [[int(np.linalg.matrix_rank(x)) for x in d] for d in data]
    assert ranks[0] == [2, 3, 4, 2]
    assert op(gates[0] @ gates[1] - gates[1] @ gates[0]) > .5
    print('ranks', ranks, 'C', cost)
    W = gates[1] @ gates[0]
    p = psi @ dag(psi)
    want = 2*math.log(2)*cost
    for eps in (1e-2, 1e-5, 1e-8):
        def defect(r):
            H = channel(gates, data, 1j*r, 1j*r, eps)
            return 1-np.vdot(W @ psi, H @ psi).real

        h = 1e-5
        D = (defect(h)-defect(-h))/(2*h)
        assert abs(D-want) < eps
        corners = [op(channel(gates, data, .27+1j*a, -.51+1j*b, eps))
                   for a, b in product((0, .5), repeat=2)]
        assert max(corners) < 1+2e-12
        print('eps', eps, 'derivative', D, 'target', want, 'corners', corners)
    assert op(W @ p @ dag(W)-psi @ dag(psi)) > 0.1
    faces(data, gates, eps)
    for wrong in (False, True):
        x, y = local(data[0], .83+.5j, eps, wrong)
        z = x @ x.conj().T
        mismatch = op(z[::2, ::2]+z[1::2, 1::2]-I)
        assert mismatch > .45 if wrong else mismatch < 1e-12
        print('mismatch', wrong, mismatch, 'Frobenius', np.linalg.norm(z[::2, ::2]+z[1::2, 1::2]-I))
    return psi, gates, data, cost


if __name__ == '__main__':
    audit()
