"""Price a coherent sign filter using exchanges and directed cycles.

The first two tests use the same old clauses and measured name order as
testing_a_signed_determinant_at_the_true_address.py. The last one mixes
the occurrences of each name by a pair of fixed integral matrices.
"""

from collections import Counter
from itertools import product
from random import Random

from testing_a_signed_determinant_at_the_true_address import (
    coeff,
    det,
    encode,
    family,
    force,
    parity,
    rows,
    tours,
)


def chart(M, X):
    # Evaluate the exchange matrix B A^{-1} by row replacement.
    A = [p[X >> i & 1] for i, p in enumerate(M)]
    B = [p[1 - (X >> i & 1)] for i, p in enumerate(M)]
    t = det(A)
    assert abs(t) == 1
    return [[t * det(A[:i] + [b] + A[i + 1 :]) for i in range(len(A))] for b in B]


def shortest(G, U):
    best = None
    for i in sorted(U):
        paths = {i: (i,)}
        queue = [i]
        for j in queue:
            for k in sorted(G[j] & U):
                if k == i:
                    if best is None or len(paths[j]) < len(best):
                        best = paths[j]
                elif k not in paths:
                    paths[k] = paths[j] + (k,)
                    queue.append(k)
    return best


def pack(K):
    G = [{j for j, v in enumerate(r) if v} for r in K]
    U = set(range(len(G)))
    masks = []
    while path := shortest(G, U):
        assert all(G[i] & set(path) == {j} for i, j in zip(path, path[1:] + path[:1]))
        masks.append(sum(1 << i for i in path))
        U -= {
            i
            for i in U
            if i in path or G[i] & set(path) or any(i in G[j] for j in path)
        }
    return masks


def bits_rank(M):
    piv = {}
    for row in M:
        x = sum((t & 1) << i for i, t in enumerate(row))
        while x:
            b = x.bit_length()
            if b in piv:
                x ^= piv[b]
            else:
                piv[b] = x
                break
    return len(piv)


def sign_case(H):
    M = rows(H)
    X = encode(H, 1)
    S = coeff(M)
    K = chart(M, X)
    E = pack(K)
    for i in range(1 << len(E)):
        u = X ^ sum(mask for j, mask in enumerate(E) if i >> j & 1)
        assert abs(S[u]) == 1
    # An auxiliary binary row scaling can certify a stronger support bound
    # than choosing a family of mutually separated shortest cycles.
    n = len(M)
    rng = Random(373)
    best = 0
    for _ in range(2000):
        active = rng.getrandbits(n)
        B = [
            [int(i == j) + (active >> i & 1) * x for j, x in enumerate(row)]
            for i, row in enumerate(K)
        ]
        best = max(best, n - bits_rank(B))
    best = max(best, len(E))
    trials = []
    for _ in range(150):
        f = []
        for _ in range(rng.randrange(1, 7)):
            z = rng.getrandbits(n)
            for T in tours(H).values():
                z ^= (sum(z >> i & 1 for i in T) % 2) << T[0]
            assert not (parity(X & z))
            f.append(z)
        kept = [s for s in S if all(parity(s & z) == 0 for z in f)]
        assert X in kept and len(kept) * 2 ** len(f) >= 1 << best
        trials.append(len(kept))
        weights = [rng.randrange(-3, 4) for _ in f]
        L = sum(weights)
        if L:
            vals = [
                sum(w * (1 - 2 * parity(z & s)) for z, w in zip(f, weights)) for s in S
            ]
            assert sum(v != 0 for v in vals) * (L & -L) >= 1 << best
            assert sum(v * v for v in vals) * len(f) >= L * L * (1 << len(E))
    print(
        n,
        "occurrences",
        len(S),
        "minors",
        "cycles",
        E,
        "nullity",
        best,
        "smallest surviving",
        min(trials),
    )


def triple(t, h):
    C = [(-1, 2), (1, -2), (-1, -2)]
    H = [(v[i], v[i ^ 1], 3) for i, v in zip(t, C)]
    M = rows(H)
    A = [list(e) for e in M]
    T = tours(H)
    for j in (1, 2):
        I = T[j]
        if h >> (j - 1) & 1:
            for u, w in zip(I, I[1:] + I[:1]):
                A[u][1] = M[w][1]
    K = chart(A, 0)
    L = T[1] + T[2]
    return [[K[i][j] for j in L] for i in L]


def projected(K):
    masses = Counter()
    for b in range(1, 64):
        J = [i for i in range(6) if b >> i & 1]
        d = det([[K[i][j] for j in J] for i in J])
        w = tuple((b >> i & 1) - (b >> (i // 3 * 3 + 2) & 1) for i in (0, 1, 3, 4))
        if d:
            assert any(w)
            masses[w] += d * d
    return masses


def opposite(C):
    return sum(tuple(-x for x in w) in C for w in C)


def shear():
    K = triple((0, 0, 0), 0)
    # Undo the two permutations of alternative rows.
    K = [K[i] for i in (2, 0, 1, 5, 3, 4)]
    # Normalize each nonzero entry to 1 by row and column signs.
    s, t = (-1, 1, 1, 1, -1, -1), (1, 1, 1, 1, 1, -1)
    K = [[v * s[i] * t[j] for j, v in enumerate(r)] for i, r in enumerate(K)]
    assert all(x in (0, 1) for row in K for x in row)
    for side, i, j, c in (
        (1, 4, 5, 1),
        (0, 4, 5, 1),
        (0, 2, 1, -1),
        (0, 1, 2, 1),
        (0, 5, 4, -1),
        (1, 2, 1, 1),
        (1, 2, 0, -1),
        (1, 3, 5, -1),
        (1, 4, 3, -1),
        (0, 3, 5, 1),
        (0, 2, 1, -1),
        (0, 3, 5, -1),
        (1, 3, 5, 1),
    ):
        assert i // 3 == j // 3 and i != j
        if side:
            for r in K:
                r[i] += c * r[j]
        else:
            K[i] = [x + c * y for x, y in zip(K[i], K[j])]
    W = projected(K)
    assert len(W) == 20 and not opposite(W)
    triple_steps = ((-1, -1, 0, 0), (0, 0, 0, 1), (1, 1, 0, -1))
    assert all(sum(z) == 0 for z in zip(*triple_steps))
    assert tuple(W[x] for x in triple_steps) == (2, 4, 1)
    print(
        "no inverse frequencies",
        len(W),
        "nonconstant mass",
        sum(W.values()),
        "return",
        triple_steps,
    )


if __name__ == "__main__":
    for H in (force((1, 2, 3), 1), family(1)):
        sign_case(H)
    counts = Counter(
        opposite(projected(triple(t, h)))
        for t in product(range(2), repeat=3)
        for h in range(4)
    )
    assert counts == {2: 16, 4: 16}
    print("inverse pairs, counted twice", counts)
    shear()
