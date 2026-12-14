"""Costs in bits, including the true purifying register on each return."""
from fractions import Fraction
from math import exp, log2, sqrt

import numpy as np

from a_late_cubic_parity_and_an_early_correlated_filter import cubes, signs
from sidon_interfaces import rank
from true_entropy_of_alternating_wires_after_a_cubic_mask import h, mask


def ent(state, axes):
    rest = tuple(i for i in range(state.ndim) if i not in axes)
    z = state.transpose(axes+rest).reshape(int(np.prod([state.shape[i] for i in axes])), -1)
    if len(z) > z.shape[1]:
        z = z.T
    p = np.linalg.eigvalsh(z @ z.conj().T)
    assert abs(p.sum()-1) < 1e-11 and p.min() > -1e-12
    p = p[p > 1e-13]
    return -p @ np.log2(p)


def crossing(phase, t, receiver):
    # Left (including the home coin), right, travelling message and reference.
    u, v = phase.shape
    state = np.zeros((2*u, v, 1+u, u*v))
    for x in range(u):
        for y in range(v):
            state[2*x, y, 0, x+u*y] = sqrt((1-t)/(u*v))
            state[2*x+1, y, x+1, x+u*y] = sqrt(t/(u*v))*phase[x, y]
    # Direct CMI, including both reference factors as a single register.
    info = (ent(state, (receiver, 2)) + ent(state, (receiver, 3))
            - ent(state, (receiver,)) - ent(state, (receiver, 2, 3)))
    assert abs(ent(state, (2,)) - (h(t)+t*log2(u))) < 1e-11
    return info


def cuts(bits, cube):
    """The smaller side against the larger. Keep even the zero question."""
    result = {}
    for j in range(1, bits):
        size = min(j, bits-j)
        polars = [[int(cube[(1 << i) ^ (1 << t)] ^ cube[1 << i] ^ cube[1 << t])
                   for t in range(j, bits)] for i in range(j)]
        ranks = [rank([sum(((a & z).bit_count() % 2) << k for k, z in enumerate(row))
                       for row in polars]) for a in range(1 << bits)]
        assert sum((1 << (size-r))-1 for r in ranks) == (2**size-1)*2**size
        result[j] = ranks
    print("rank deficits", bits, [sum(r < min(j, bits-j) for r in ranks)
                                  for j, ranks in result.items()])
    return result


def returned(bits, t, target):
    forward = backward = 0.
    checked = 0
    for j in range(1, bits):
        rows = target.reshape((1 << bits, -1, 1 << j)).transpose(0, 2, 1)
        s = rows.mean(axis=2)
        small = (1-np.sqrt(1-4*t*(1-t)*(1-s*s)))/2
        extra = np.array([[h(p) for p in row] for row in small]).mean(axis=1)
        forward += t*j
        backward += t*j+extra.mean()
        if bits <= 5:
            for table, c in zip(rows, extra):
                # Same wire density, different protocol states.
                assert abs(crossing(np.ones_like(table), t, 1) - t*j) < 1e-11
                assert abs(crossing(table, t, 0) - t*j-c) < 1e-11
                checked += 2
    assert backward > forward
    assert backward <= forward+(bits-1)*h(t)+1e-12
    mask(bits, t)  # Earlier full routing, X answer and dephasing test.
    print("direct trace count", checked, "forward %.9f return %.9f half %.9f" %
          (forward, backward, (forward+backward)/2))


def shared_errors(table, n):
    # This cut has rank two. Deterministic local signs attain 1/2.
    left = table[:, 0]*np.array([1, 1, 1, -1])
    rhs = left @ table
    assert set(abs(rhs)) == {2}
    correct = left[:, None]*table*np.sign(rhs)
    assert correct.mean() == .5
    # The same private shared coin negates all the left answers.
    z = (1 - 2*((np.arange(1 << n)[:, None] >> np.arange(n)) & 1))
    f = (.75*np.prod(1+.5*z, axis=1) + .25*np.prod(1-.5*z, axis=1))
    beta = (f[:, None]*z).mean()
    assert beta == .25 and np.mean(f*z[:, 0]*z[:, 1]) == .25

    def walsh(v):
        x = v.copy()
        for k in range(n):
            u = x.reshape((-1, 2, 1 << k))
            a, b = u[:, 0].copy(), u[:, 1].copy()
            u[:, 0], u[:, 1] = a+b, a-b
        return x

    level = (z < 0).sum(axis=1)
    coef = walsh(f)/(1 << n)
    assert np.array_equal(coef, .5**level*np.where(level % 2, .5, 1))
    d = next(i for i in range(n) if (coef[level > i]**2).sum() <= 1)
    g = walsh(coef*(level <= d))
    error = ((f-g)**2).mean()
    assert error == (coef[level > d]**2).sum() and (g.min() < 0) == (n == 14)
    assert (g**2).mean() <= exp(2*d)*np.abs(g).mean()**2
    assert (f**2).mean() <= 10*exp(2*d)
    print("common coin", n, "mean", beta, "pair", .25, "cutoff", d,
          "signed minimum", g.min(), "tail", error)


def gates(n, rng):
    return np.linalg.qr(rng.normal(size=(n, 4, 4))+1j*rng.normal(size=(n, 4, 4)))[0]


def paths(table):
    """Two copies, one shared Bell pair and two crossing qubits in total."""
    p, q = table.shape
    assert (p, q) == (16, 32)
    X, Y = p*p, q*q
    rng = np.random.default_rng(1594)
    first = gates(X, rng)[:, :, :2].reshape(X, 2, 2, 2)
    last = gates(Y, rng).reshape(Y, 2, 2, 2, 2)
    direct = np.einsum("xpai,yqbpi->xyqab", first, last, optimize=True)/sqrt(2)
    left = np.zeros((X, 4, 4, 2), complex)
    right = np.zeros((Y, 4, 2, 2), complex)
    for u in range(2):
        for v in range(2):
            left[:, 2*u+v, 2*v:2*v+2] = first[:, u]
            right[:, 2*u+v] = last[:, v, :, u]
    base = signs(4)
    values = []
    for J in range(4):
        # Alice reports the two remaining bits, Bob his bit and one input bit.
        A = base[J]
        B = base[J][2*(np.arange(Y)[:, None] % 2)+np.arange(2)]
        al = np.einsum("xsai,a,xtaj->xstij", left.conj(), A, left)
        br = np.einsum("ysbi,yb,ytbj->ystij", right.conj(), B, right)
        lvec = al.reshape(X, -1)/sqrt(2)
        rvec = br.reshape(Y, -1)/sqrt(2)
        assert max(np.linalg.norm(z, axis=1).max() for z in (lvec, rvec)) <= 2+1e-12
        response = lvec @ rvec.T
        measured = np.einsum("xyqab,qa,yb->xy", abs(direct)**2, A.reshape(2, 2), B)
        assert abs(response-measured).max() < 2e-12
        flat = np.ones_like(table)
        want = np.kron(table if J & 2 else flat, table if J & 1 else flat)
        gamma = (want*measured).mean()
        # Each appearance of the rank-four block costs a factor 1/4.
        assert abs(gamma) <= 4*2.**(-2*J.bit_count())
        values.append(round(float(gamma), 9))
    print("two crossing qubits", values, "all-input comparisons", 4*X*Y)


def large(b=4097):
    t = Fraction(1, 1+b*b)
    sq = 4*t*(1-t)
    # Use 32 > 8e and round up the fee to an integer.
    fee = next(j for j in range(200) if 2**j*sq**2 >= 32)
    lo = sq*sum(max(0, min(j, b-j)-fee) for j in range(1, b))/8
    hi = (b-1)*(float(t)*b+h(float(t)))/2
    print("width", b, "fee", fee, "lower", lo, "%.10f upper %.10f" % (float(lo), hi))
    assert .1 < lo < hi < .51


if __name__ == "__main__":
    for width in (3, 5, 7, 9):
        cube = cubes(width)
        data = signs(1 << width)[:, cube]
        ranks = cuts(width, cube)
        for active in (.5, 1/(1+width**2)):
            returned(width, active, data)
        if width == 5:
            for copies in (12, 14):
                shared_errors(data[ranks[2].index(2)].reshape(8, 4).T, copies)
        if width == 9:
            paths(data[ranks[4].index(4)].reshape(32, 16).T)
    large()
