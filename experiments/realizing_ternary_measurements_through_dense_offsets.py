"""Choose one pattern of local equalities for three readings under any offsets.

Call after rejoining the two reversed heads. Positions of departure sums
are ordered by increasing step, independently of the original names.
"""

from collections import Counter
from itertools import product

import finding_a_cover_by_one_ternary_equation_per_square as f
from choosing_two_adjacent_pairs_on_an_affine_ternary_cycle import response
from reading_a_ternary_arc_without_a_common_centre import legal
from reading_a_ternary_arc_without_a_common_centre import read as acquire
from spanning_ternary_flows_on_a_single_circulant_tour import order

# First column gives z on the interior of an opposite word. Its flux is zero.
SMALL = (
    ("11", "BF"),
    ("1012022", "BBFBFBF"),
    ("1101202", "BFBFBFF"),
    ("122021011", "BBBBFBFBF"),
    ("1012021011", "BBFBBFBFBF"),
    ("10122021011", "BBFBBBFBFBF"),
)


def patterns(k):
    if k == 2:
        yield from SMALL
        return
    yield "11", "BF"
    yield "1121", "BFFF"
    yield "1211", "BBBF"
    for m in range(5, k + 2):
        yield "11" + "0" * (m - 4) + "21", "BF" + "B" * (m - 4) + "FF"
    q = "0" * (k - 3)
    middle = "FFBB" if k % 3 == 0 else "FFFB"
    yield "1" + q + "1212" + q + "2", "B" * (k - 2) + middle + "F" * (k - 2)


def pick(k, c):
    for w, pat in patterns(k):
        # One linear test of the actual offsets per placement.
        active = [(j, int(x)) for j, x in enumerate(w) if x != "0"]
        for i in range(len(c) - len(w) + 1):
            if not sum(c[i + j] * a for j, a in active) % 3:
                return i, w, pat


def coefficients(U, k, c):
    d = [c.get(a, 0) - c.get(b, 0) for a, b in U]
    t = sum(d[-k:])
    ans = []
    for i, (a, b) in enumerate(U):
        ans.append((c.get(a, 0) + t) % 3)
        t += d[i] - d[i - k]
    return ans


def homogeneous(k, pat):
    # Close a block and fix its first value to zero by translation.
    pattern = "F" * k + pat + "B" * k
    n = len(pattern)
    B = {}
    for i, b in enumerate(pattern):
        s = 1 if b == "F" else -1
        row = f.total(
            f.L(n + 1), f.L(i + 1), *(f.L(i + j * s + 1, -1) for j in range(1, k + 1))
        )
        f.add(B, row)
    assert len(B) == n - 1
    assert f.add(B, f.L(1)) >= 1
    j = next(i for i in range(1, n + 2) if i not in B)
    A = f.solution([*B.values(), f.plus(f.L(j), f.L(0, -1))])
    return [f.value(f.L(i + 1), A) for i in range(n)], f.value(f.L(n + 1), A)


def repair(n, k, start, pat):
    """Propagate a homogeneous amplitude from the closed interval to 0,1."""
    block, c = homogeneous(k, pat)
    end = start + len(block)
    assert start - 2 >= 3 * k and n - end >= 3 * k

    def run(z, L):
        a = z[:]
        s = sum(a)
        for i in range(L):
            v = (s - c) % 3
            s += v - a[i]
            a.append(v)
        return a

    left = run(block[:k][::-1], start - 2)
    right = run(block[-k:], n - end)

    def check(a):
        return sum(a[1 - k :]) - c

    if (check(left) + check(right)) % 3:
        return ()
    for a, L, idx in [
        (right, n - end, lambda i: end + i),
        (left, start - 2, lambda i: start - 1 - i),
    ]:
        # a[k+i] is the value at propagation step i.
        p = [
            (sum(a[k + i + 1 : 2 * k + i + 1]) - c - a[k + i]) % 3 for i in range(2 * k)
        ]
        q = list(response(k, L - 1))[::-1]
        for i, x in enumerate(p):
            if x and q[i]:
                return (idx(i),)
        for i in range(k, 2 * k):
            if p[i]:
                j = next(j for j in range(i - k, i) if q[j])
                return idx(j), idx(i)
    raise AssertionError("block has no signal")


def fixed(U, k, delta, pattern, query, t):
    A = []
    for i, (a, b) in enumerate(U):
        p, q = f.L(a + 1), f.L(b + 1)
        g, h = U[i - k][0], U[i - k - 1][1]
        x, y = (f.plus(f.L(j + 1), f.L(0, delta[j])) for j in (g, h))
        A.append(f.total(p, q, x[::-1], y[::-1]))
        A.append(f.plus(p, q[::-1]) if pattern[i] == "F" else f.plus(x, y[::-1]))
    A.append(f.total(*(f.L(j + 1, v) for j, v in query.items()), f.L(0, -t)))
    W = f.solution(A)
    assert W
    return {j: f.value(f.L(j + 1), W) for pair in U for j in pair}


def construct(U, k, delta, query, t, log):
    n = len(U)
    if n < 12 * k + 5 or k < 2 or sum(delta.values()) % 3:
        return
    v = coefficients(U, k, query)
    i = next((i for i in range(n) if (v[i] + v[(i + 1) % n]) % 3), None)
    if i is None:
        return
    V = U[i:] + U[:i]
    c = coefficients(V, k, delta)
    j, w, pat = pick(k, c[4 * k + 2 : n - 4 * k])
    start = 3 * k + 2 + j
    flips = repair(n, k, start, pat)
    a = start + k
    pattern = list("FB" + "F" * (a - 2) + pat + "B" * (n - a - len(pat)))
    for q in flips:
        pattern[q] = "B" if pattern[q] == "F" else "F"
    log.append(("pattern", k, n, i, a, w, flips))
    return fixed(V, k, delta, pattern, query, t)


def solve(P, delta, e, g, h, t, log):
    data = order(P)
    if data is None:
        return
    d, U = data
    X = construct(U, d - 1, delta, Counter((e, g, h)), t, log)
    if X:
        assert legal(P, delta, X) and (X[e] + X[g] + X[h]) % 3 == t
    return X


def read(C, literal, log=None):
    return acquire(C, literal, log, backend=solve)


def small():
    rows = [()]
    counts = []
    for _ in range(11):
        rows = [
            r + (x,) for r, x in product(rows, range(3)) if pick(2, r + (x,)) is None
        ]
        counts.append(len(rows))
    assert not rows
    print("exceptional prefixes", counts)
    for k in range(2, 31):
        for w, p in patterns(k):
            z, c = homogeneous(k, p)

            def equilibrium(a, k=k, c=c):
                return len(set(a)) == 1 and ((k - 1) * a[0] - c) % 3 == 0

            assert not equilibrium(z[:k]) or not equilibrium(z[-k:])
            v = [0] * k + list(map(int, w)) + [0] * k
            for i, a in enumerate(p, k):
                r = v[i - k : i] if a == "F" else v[i + 1 : i + k + 1]
                assert (sum(r) - v[i]) % 3 == 0


if __name__ == "__main__":
    small()
