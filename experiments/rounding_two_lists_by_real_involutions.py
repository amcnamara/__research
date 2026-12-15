"""Finite controls for near-perfect quantum XOR rounding.

Python 3 with NumPy. The sign transform in the note is an infinite limit.
All finite regular actions, word pairs and weighted blocks below are explicit.
"""
import math
from itertools import product, permutations
import numpy as np


def dagger(M):
    return M.conj().T


def spectral(M, f):
    assert np.linalg.norm(M-dagger(M)) < 2e-10
    val, v = np.linalg.eigh(M)
    return (v*f(val)) @ dagger(v)


def equal(x, y):
    assert np.linalg.norm(x-y) < 5e-10, np.linalg.norm(x-y)


def data(shift):
    A = np.array([[.6, .1j], [-.1j, -.3]]) + shift*np.eye(2)
    B = np.array([[.2, .3+.1j], [.3-.1j, .4]]) - shift*np.eye(2)
    if shift:
        A, B = A.conj(), -B.conj()
    K = np.eye(2) - A@A - B@B
    assert np.linalg.eigvalsh(K).min() > 0
    C = spectral(K, np.sqrt)
    equal(A@A+B@B+C@C, np.eye(2))
    assert np.linalg.norm(A@B-B@A) > .2
    assert np.linalg.norm(A@A@B@B-B@B@A@A) > .03
    return (A, B, C)


X, Y = data(0), data(.13)
R = sum(np.kron(x, y) for x, y in zip(X, Y))


def reduce_word(w):
    stack = []
    for x in w:
        if stack and stack[-1] == x:
            stack.pop()
        else:
            stack.append(x)
    return tuple(stack)


def regular(k):
    # Left regular action of S_(k+1) at the star transpositions.
    elements = list(permutations(range(k+1)))
    table = {g: j for j, g in enumerate(elements)}
    rows = []
    for i in range(1, k+1):
        S = np.zeros((len(elements),)*2)
        for j, g in enumerate(elements):
            h = tuple(0 if x == i else i if x == 0 else x for x in g)
            S[table[h], j] = 1
        equal(S, S.T)
        rows.append(S)
    return rows


def multiply(w, L):
    T = np.eye(len(L[0]))
    for j in w:
        T = T @ L[j]
    return T


def compress(A, B, d):
    # Sandwich with one maximally entangled state, including the output.
    return np.einsum("aibj,cidj->acbd", A.reshape(2, d, 2, d),
                     B.reshape(2, d, 2, d)).reshape(4, 4)/d


def physical():
    S = regular(3)
    d = len(S[0])
    for m in range(6):
        for w in product(range(3), repeat=m):
            equal(np.trace(multiply(w, S))/d, int(not reduce_word(w)))
    w = (0, 1)*3
    assert reduce_word(w) and np.trace(multiply(w, S)) == d
    A = sum(np.kron(x, s) for x, s in zip(X, S))
    B = sum(np.kron(y, s) for y, s in zip(Y, S))
    equal(compress(A, B, d), R)
    # At K=1 the same letter assigned to two pairs is overcounted.
    Q = sum(np.kron(x@x, y@y) for x, y in zip(X, Y))
    equal(compress(A@A, B@B, d), np.eye(4)+R@R-Q)
    wrong = sum(np.kron(x@u, v@y) for x, y in zip(X, Y) for u, v in zip(X, Y))
    assert np.linalg.norm(wrong-R@R) > .05
    sign = lambda t: np.where(t >= 0, 1., -1.)
    U, V = spectral(A, sign), spectral(B, sign)
    equal(U@U, np.eye(2*d))
    equal(V@V, np.eye(2*d))
    print("regular action", d, "wrong order", np.linalg.norm(wrong-R@R),
          "same-copy correction", np.linalg.norm(Q),
          "finite correlation norm", np.linalg.norm(compress(U, V, d), 2))


def pair_words(n, h=0, prefix=()):
    # All pair partitions, including crossing partitions. Labels appear twice.
    if not n:
        yield prefix
        return
    for j in range(h):
        if prefix.count(j) == 1:
            yield from pair_words(n-1, h, prefix+(j,))
    if n > 2*h-len(prefix):
        yield from pair_words(n-1, h+1, prefix+(h,))


def b(p, j):
    if j > p or (j+p) % 2:
        return 0
    k = (p-j)//2
    return math.comb(p, k) - (math.comb(p, k-1) if k else 0)


def leading():
    done = terms = 0
    for order in range(0, 9, 2):
        pairs = list(pair_words(order))
        assert len(pairs) == math.prod(range(1, order, 2))
        keep = [w for w in pairs if not reduce_word(w)]
        assert len(keep) == b(order, 0)
        for p in range(order+1):
            q = order-p
            T = np.zeros((4, 4), dtype=complex)
            for w in keep:
                for i in product(range(3), repeat=order//2):
                    v = [i[j] for j in w]
                    T += np.kron(multiply(v[:p], X), multiply(v[p:][::-1], Y))
                    terms += 1
            equal(T, sum(b(p, j)*b(q, j)*np.linalg.matrix_power(R, j)
                         for j in range(min(p, q)+1)))
            done += 1
    print("mixed moments", done, "noncommutative terms", terms)


def levels(d, k):
    # T=|Phi_d><00|.  X_i=|i><0|/sqrt(d), Y_i=|i><0|, t=1/sqrt(d).
    # Simultaneous unitary changes of the two tensor lists would not suffice.
    sizes = [d**j for j in range(k)]
    L = sum(sizes)
    v = np.concatenate([np.full(h, 1/math.sqrt(k*h)) for h in sizes])
    equal(v@v, 1.)
    row, col = np.zeros(L), np.zeros(L)
    total = 0.
    off = 0
    for h in sizes[:-1]:
        # Each line matrix has a single entry 1/sqrt(d).
        for j in range(h*d):
            a, b0 = off+j//d, off+h+j
            row[a] += 1/d
            col[b0] += 1/d
            total += v[a]*v[b0]/d
        off += h
    assert row.max() <= 1+1e-12 and col.max() <= 1/d+1e-12
    equal(math.sqrt(d)*total, 1-1/k)
    # Inserting the same matrix units with uniform weights loses a factor.
    flat = (L-1)/(math.sqrt(d)*L)
    assert flat < 1-1/k
    print("Schmidt dimension", L, "weighted", math.sqrt(d)*total, "flat", flat)


def coefficients():
    # Midpoint integration against the semicircle probability measure.
    n = 2**14
    th = np.pi*(np.arange(n)+.5)/n
    for j in range(1, 64, 2):
        number = (2/n)*np.sum(np.sign(np.cos(th))*np.sin(th)*np.sin((j+1)*th))
        exact = (2/np.pi)*(-1)**(j//2)*(1/j+1/(j+2))
        assert abs(exact-number) < 5e-7
    j = np.arange(1, 2**18, 2, dtype=float)
    w = (2/np.pi*(1/j+1/(j+2)))**2
    assert 0 < 1-w.sum() < 4e-6
    for delta in [2**-5, 2**-10, 2**-15]:
        score = w @ (1-delta)**j
        assert 1-score < 4*delta*(2+math.log(1/delta))
        print("scalar in", 1-delta, "partial out", score)


if __name__ == "__main__":
    physical()
    leading()
    levels(2, 8)
    levels(3, 6)
    coefficients()
