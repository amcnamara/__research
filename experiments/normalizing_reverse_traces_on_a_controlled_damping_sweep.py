"""Exact adaptive normalization, with a small dense verifier and real output scores.

NumPy integer matrices in the direct reverse comparison on at most four sites.
Forward trajectory amplitudes use Python integers on all sizes.
"""
from fractions import Fraction as F
from itertools import product
from functools import cache
from collections import defaultdict, Counter
import numpy as np

T = range(2)
I = np.eye(2, dtype=np.int64)


def bits(k):
    return product(T, repeat=k)


@cache
def block(u, y, x):
    # Two memory-sector matrices, one per discarded label.
    # Every actual amplitude is divided by sqrt(50).
    if u is None:
        A = np.zeros_like(I)
        A[x] = (5, 5*(-1)**y)
        return A, np.zeros_like(I)
    h = (-1)**(x*y)
    jump = 4*(-1)**(x*(1-y)) if y == u else 0
    return np.diag([5*h, (5 if y == u else 3)*h]), np.diag([0, jump])


def forward(n):
    # All old bits, memory and labels coherent within each trajectory.
    state = {(x, m, ()): 1 for x, m in product(bits(n), T)}
    for j in range(n-1):
        dest = defaultdict(int)
        for (x, m, e), a in state.items():
            u = x[j+1]
            for t in T:
                b = a*(-1)**(t*x[j])
                y = x[:j]+(t,)+x[j+1:]
                if not m or t == u:
                    dest[y, m, e+(0,)] += 5*b
                else:
                    dest[y, m, e+(0,)] += 3*b
                    dst = x[:j]+(u,)+x[j+1:]
                    dest[dst, m, e+(1,)] += 4*b
        state = {k: a for k, a in dest.items() if a}
    hist = Counter()
    for (x, m, e), a in state.items():
        for t in T:
            hist[x[:-1]+(t,), x[-1], e] += a*5*(-1)**(m*t)
    probs = Counter()
    for (y, _, _), a in hist.items():
        probs[y] += F(a*a, 2**(n+1)*50**n)
    assert sum(probs.values()) == 1
    a = probs[(0,)*n]
    b = probs[(0,)*(n-1)+(1,)]
    assert a-b == F(4, 5)**(n-1) and a >= F(1, 4)
    return probs


def transfer(B, y, left, right):
    return sum(K.T@B@L for K, L in zip(block(left[1], y, left[0]), block(right[1], y, right[0])))


def info(x, j):
    return x[j], x[j+1] if j+1 < len(x) else None


def point(n, z, x):
    # x is an old n-bit string including the suffix.
    B = I
    path = F(1)
    scale = F(2)
    exact = F(1)
    for j in reversed(range(len(z))):
        u = info(x, j)[1]
        children = [transfer(B, z[j], (b, u), (b, u)) for b in T]
        sums = [int(M.trace()) for M in children]
        total = sum(sums)
        scale *= F(total, 50*int(B.trace()))
        path *= F(sums[x[j]], total)
        if u is not None:
            exact *= 1+F(16, 25)*(-1)**(z[j] ^ u)
        B = children[x[j]]
    assert scale == 1+exact
    for m in T:
        r = path*F(int(B[m, m]), int(B.trace()))
        p = F(int(B[m, m]), 50**len(z))
        assert p == scale*r and p
        yield r, p


def verify(n, z):
    k = len(z)
    first = F(1, 2**(n+1))
    mass = moment = budget = mean = F()
    biggest = F()
    fixed_hit = F()
    worst = 2*F(41, 25)**min(k, n-1)
    for s in bits(n-k):
        rows = {}
        for v in bits(k):
            for m, (r, p) in enumerate(point(n, z, v+s)):
                rows[v+s, m] = (r, p)
                budget += first*p/r
                fixed_hit += F(1, 2**(n-k))*p/worst
                biggest = max(biggest, p/r)
        assert sum(q[0] for q in rows.values()) == 1
        for v, w in product(bits(k), repeat=2):
            P = I
            for j in reversed(range(k)):
                P = transfer(P, z[j], info(v+s, j), info(w+s, j))
            for i, l in product(T, repeat=2):
                ri, pi = rows[v+s, i]
                rl, pl = rows[w+s, l]
                cell = F(int(P[i, l]), 50**k)
                assert cell**2 <= pi*pl
                H = 2*cell/(ri+rl)
                mass += first*rl
                mean += first*rl*H
                moment += first*rl*H**2
    assert mass == 1 and mean**2 <= moment <= budget == 2
    assert fixed_hit == 2/worst
    assert biggest == 1+F(41, 25)**min(n-1, k)
    return mean, moment


def run():
    for n in (2, 3, 4):
        law = forward(n)
        checks = []
        for k in range(1, n+1):
            for z in bits(k):
                mu, second = verify(n, z)
                assert mu == sum(w for x, w in law.items() if x[:k] == z)
                checks.append(second)
        print("all prefixes", n, len(checks), max(checks), law[(0,)*n], flush=True)


def mounted():
    from sampling_a_prefix_through_shared_coherent_memory import original_scores, source, CASES
    n = 6
    law = forward(n)
    raw = tuple(int(i % 3 == 0) for i in range(n))
    # The clause pair forces the complement of its displayed c.
    toggle = tuple(x ^ (i % 2) for i, x in enumerate(raw))
    for mode in CASES:
        costs = original_scores(source(3, mode), mode, n)
        p = sum((w for x, w in law.items() if not costs[tuple(a ^ b for a, b in zip(x, toggle))]), F())
        assert costs[raw] > 0
        expected = {"one": 695473, "both": 700005, "none": 0}
        assert p == F(expected[mode], 1562500), p
        print("accepted", mode, p, flush=True)


if __name__ == "__main__":
    run()
    mounted()
