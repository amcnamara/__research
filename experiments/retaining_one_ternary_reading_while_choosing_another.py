"""Dense affine ternary offsets. Read two signed requests on one plane.

The fast finite shortcut only accepts checked witnesses. The separated
construction changes the gap equations without moving either request.
"""

from collections import Counter
from itertools import combinations, product

import finding_a_cover_by_one_ternary_equation_per_square as f
from choosing_two_adjacent_pairs_on_an_affine_ternary_cycle import response
from reading_a_ternary_arc_without_a_common_centre import legal, positive
from reading_overlapping_squares_of_a_ternary_transport import frames, partitions
from realizing_ternary_measurements_through_dense_offsets import (
    coefficients,
    construct,
    homogeneous,
    order,
    patterns,
    pick,
)


def opposite(p):
    return p.translate(str.maketrans("FB", "BF"))


def evaluation(v, i, w):
    return sum(int(r) * v[(i + j) % len(v)] for j, r in enumerate(w)) % 3


def locations(v, u):
    n = len(v)
    sensors = [(evaluation(v, i, "11"), evaluation(u, i, "11")) for i in range(n)]

    def ok(i, j):
        a, b = sensors[i]
        c, d = sensors[j]
        return (a * d - b * c) % 3

    return max(
        (
            (min(j - i, n - j + i), i, j)
            for i, j in combinations(range(n), 2)
            if ok(i, j)
        ),
        default=None,
    )


def blocks(k):
    for w, p in patterns(k):
        if k % 3 != 1 or w != "11":
            yield w, p
        if k in (2, 3):
            yield w[::-1], opposite(p[::-1])

    if k % 6 == 1:
        yield "1111" + "21" * ((k - 5) // 2) + "10111", "B" * (k - 1) + "FBFBF"


def choices(k, c):
    for w, p in blocks(k):
        if k < 4:
            z, a = homogeneous(k, p)
            if len(set(z[-k:])) == 1 and ((k - 1) * z[-1] - a) % 3 == 0:
                continue
        for i in range(len(c) - len(w) + 1):
            if not evaluation(c, i, w):
                yield i, w, p


def directions(k, v, u, i, j):
    A = (i, "11", "BF")
    if k % 3 != 1:
        return [A, (j, "11", "BF")]
    a, b = evaluation(v, i, "11"), evaluation(u, i, "11")
    for t, (w, p) in product((j, j + 1), (("1121", "BFFF"), ("1211", "BBBF"))):
        if (a * evaluation(u, t, w) - b * evaluation(v, t, w)) % 3:
            return [A, (t, w, p)]
    raise AssertionError("two consecutive four-letter tests")


def dual(k, alpha, active):
    n = len(alpha)
    regions = []
    for (a, w, _), (b, _, _) in zip(active, active[1:] + active[:1]):
        if b <= a:
            b += n
        start = a + len(w) + 4 * k
        c = (alpha * 2)[start : b - 4 * k]
        assert len(c) >= max(13, 4 * k + 3)
        regions.append((start, c))

    result = []
    for start, c in regions:
        i, w, p = next(choices(k, c))
        result.append((start + i, w, p))
    return result


def change(k, start, L, P):
    # The forward recurrence starts at the right margin of the closed block.
    z, c = homogeneous(k, P)
    v = z[-k:]
    for i in range(L - k):
        v.append((sum(v[i : i + k]) - c) % 3)
    p = [0] * k + [2 * (v[i + k] - v[i]) % 3 for i in range(k, L - k)]
    q = list(response(k, L - 1))[::-1]
    assert L >= 4 * k
    for i in range(k, L - k):
        if p[i] and q[i]:
            return (start + i,)
    i = next(i for i in range(2 * k, 3 * k) if p[i])
    j = next(j for j in range(i - k, i) if q[j])
    return start + i, start + j


def joint(n, k, A, B):
    pattern = [""] * n
    tests = []

    def put(a, s):
        for j, r in enumerate(s):
            i = (a + j) % n
            assert not pattern[i]
            pattern[i] = r

    for r, ((a, w, p), (b, y, q)) in enumerate(zip(A, B)):
        c, _, _ = A[(r + 1) % len(A)]
        if c <= a:
            c += n
        G = b - a - len(w)
        H = c - b - len(y)
        put(a, opposite(p) + "F" * G + q + "B" * H)
        if k % 3 != 1 or r + 1 == len(A):
            tests.append(change(k, b + len(y), H, q))
    assert all(pattern)
    return pattern, tests


def equations(U, k, delta, P):
    A = []
    for i, (a, b) in enumerate(U):
        v, u = f.L(a + 1), f.L(b + 1)
        g, h = U[i - k][0], U[i - k - 1][1]
        x, y = (f.plus(f.L(j + 1), f.L(0, delta[j])) for j in (g, h))
        A.append(f.total(v, u, x[::-1], y[::-1]))
        A.append(f.plus(v, u[::-1]) if P[i] == "F" else f.plus(x, y[::-1]))
    return A


def test(U, k, d, P, flips=()):
    Q = P[:]
    for j in flips:
        Q[j % len(Q)] = opposite(Q[j % len(Q)])
    sol = f.solution(equations(U, k, d, Q))
    if sol:
        return {e: f.value(f.L(e + 1), sol) for pair in U for e in pair}


def separated(U, k, d, A, log):
    B = dual(k, coefficients(U, k, d), A)
    P, T = joint(len(U), k, A, B)
    if k % 3 != 1:
        X = test(U, k, d, P)
        flips = ()
        if not X:
            # Change all zero forward coefficients. When every coefficient
            # is nonzero the dependence is broken by changing just one.
            for r, (b, w, p) in enumerate(B):
                c = A[(r + 1) % len(A)][0]
                if c <= b:
                    c += len(U)
                z, s = homogeneous(k, p)
                v = z[-k:]
                for i in range(c - b - len(w) - k):
                    v.append((sum(v[i : i + k]) - s) % 3)
                if (sum(v[1 - k :]) - s) % 3 == 0:
                    flips += T[r]
            if not flips:
                flips = T[0]
            X = test(U, k, d, P, flips)
        assert X
        log.append(("separated", tuple(A), tuple(B), flips))
        return X
    # Independent interval translations are tied by the longer active
    # words. At the only adjacent pair there is one remaining test.
    for flips in ((), T[0]):
        X = test(U, k, d, P, flips)
        if X:
            log.append(("separated", tuple(A), tuple(B), flips))
            return X
    raise AssertionError((k, len(U), A, B, T))


def select(k, sites, vectors):
    # Replace a column only while retaining the full rank.
    def column(i, w):
        return f.total(
            *(f.L(j + 1, evaluation(v, i, w)) for j, v in enumerate(vectors))
        )

    A = [(i, "11", "BF") for i in sites]

    def independent(omit=None):
        B = {}
        for j, (i, w, p) in enumerate(A):
            if j != omit and f.add(B, column(i, w)) < 0:
                return
        return B

    if independent() is None:
        return
    if k % 3 == 1:
        for r, j in enumerate(sites[1:], 1):
            B = independent(r)
            for t, (w, p) in product((j, j + 1), (("1121", "BFFF"), ("1211", "BBBF"))):
                if f.add(B, column(t, w)) >= 0:
                    A[r] = t, w, p
                    break
            else:
                raise AssertionError("short replacements")
    return A


def prescribe(U, k, d, sites, targets, log):
    """Realize a growing list. Targets are (coefficient dictionary, trit)."""
    n = len(U)
    if k < 2 or len(sites) < 2 or len(sites) != len(targets) or sum(d.values()) % 3:
        return
    sites = sorted(sites)
    if (
        sites[0] < 0
        or sites[-1] >= n
        or min(j - i for i, j in zip(sites, sites[1:] + [sites[0] + n])) < 12 * k + 8
    ):
        return
    A = select(k, sites, [coefficients(U, k, K) for K, t in targets])
    if not A:
        return
    H = [motion(U, k, a) for a in A]
    rows = [
        f.total(*(f.L(i + 1, measure(K, Y)) for i, Y in enumerate(H)))
        for K, t in targets
    ]
    B = {}
    for r in rows:
        if f.add(B, r) < 0:
            return
    X = separated(U, k, d, A, log)
    sol = f.solution(
        [f.plus(r, f.L(0, measure(K, X) - t)) for r, (K, t) in zip(rows, targets)]
    )
    assert sol
    v = [f.value(f.L(i + 1), sol) for i in range(len(A))]
    return {j: (x + sum(t * Y[j] for t, Y in zip(v, H))) % 3 for j, x in X.items()}


def quick(U, k, d, i, j, log):
    # Shorter separations on the original prints can succeed directly.
    n = len(U)
    alpha = coefficients(U, k, d) * 2

    def pieces(a, b):
        C = alpha[a + k + 2 : b - k]
        if len(C) < 2:
            return []
        t = pick(k, C)
        if not t:
            return []
        s, _, p = t
        return [
            "FB" + "F" * (k + r) + p + "B" * (b - a - k - r - 2 - len(p))
            for r in range(s, min(s + 6, len(C) - len(p) + 1))
        ]

    for t, (p, q) in enumerate(product(pieces(i, j), pieces(j, i + n))):
        W = p + q
        X = test(U, k, d, list(W[n - i :] + W[: n - i]))
        if X:
            log.append(("short", i, j, t))
            return X


def motion(U, k, a):
    i, w, _ = a
    n = len(U)
    z = [0] * n
    for j, v in enumerate(w):
        z[(i + j) % n] = int(v)
    Y = {}
    for r, (b, c) in enumerate(U):
        Y[c] = -sum((z * 2)[r + 1 : r + 1 + k]) % 3
        Y[b] = (z[r] - Y[c]) % 3
    return Y


def measure(K, X):
    return sum(w * X[j] for j, w in K.items()) % 3


def plane(U, k, d, p, q, log):
    if k < 2 or sum(d.values()) % 3:
        return
    v, u = (coefficients(U, k, x) for x in (p, q))
    loc = locations(v, u)
    if not loc:
        return
    length, i, j = loc
    if length >= 12 * k + 8:
        A = directions(k, v, u, i, j)
        X = separated(U, k, d, A, log)
    elif length >= 2 * k + 4:
        A = [(i, "11", "BF"), (j, "11", "BF")]
        X = quick(U, k, d, i, j, log)
    else:
        return
    if not X:
        return
    Y, Z = (motion(U, k, a) for a in A)
    points = {}
    for s, t in product(range(3), repeat=2):
        M = {l: (x + s * Y[l] + t * Z[l]) % 3 for l, x in X.items()}
        points[measure(p, M), measure(q, M)] = M
    assert len(points) == 9
    return points


def signed(C, first, second, log=None, *, backend=plane):
    """Return a complete table of signed pairs or None outside the test.
    The two reversed tails have just three pairs, with a fixed sum.
    """
    if log is None:
        log = []
    try:
        M = f.RainbowSource(C)
    except ValueError:
        return
    rare = {
        s.sites[b.bit_length() - 1] * (-1 if m & b else 1): i
        for i, (s, (b, m)) in enumerate(zip(M.source.cores, M.local))
    }
    if first not in rare or second not in rare:
        return
    labels = {i: t for t, i in rare.items()}
    graph = f.identify(M.triples, parallel=True)
    if not graph:
        return
    sides, E = graph
    for cells in partitions(sides, E):
        num, D = frames(E, cells)
        if not num:
            continue
        for rows, P, form, d, e, g, h, S, v in positive(E, D, rare[first]):
            index = order(P)
            if index is None:
                continue
            k, U = index
            k -= 1
            b = next((j for j in form if rare[second] in E[j][2].values()), None)
            if b is None or e == b:
                continue
            if {e, b} == {g, h} and k >= 2 and len(U) >= 12 * k + 5:
                R = {
                    t: construct(U, k, d, Counter((g, h, e)), t, log) for t in range(3)
                }
                if not all(R.values()):
                    continue
            else:
                R = backend(U, k, d, Counter((g, h, e)), Counter((g, h, b)), log)
            if not R:
                continue
            ans = {}
            for X in R.values():
                assert legal(P, d, X)
                O = {j: (x + S + X[g] + X[h]) % 3 for j, x in X.items()}
                raw = {j: A * (O[j] - B) % 3 for j, (A, B) in form.items()}
                sol = f.total(f.L(0), *(f.L(j + 1, x) for j, x in raw.items()))
                I = f.lift(E, D, rows, sol)
                W = M.old_word(I, pay=False)

                def key(j, raw=raw):
                    return labels[
                        next(q for (x, y), q in E[j][2].items() if x == raw[j])
                    ]

                a, c = key(e), key(b)
                assert all(W[abs(r)] == int(r > 0) for r in (a, c))
                ans[a, c] = W
            assert len(ans) == len(R)
            return ans


def read(C, first, second, log=None):
    table = signed(C, first, second, log)
    if table is not None:
        return table.get((first, second), False)


def read_many(C, literals, log=None):
    """Try one start one step after each requested tail. Decline on failure."""
    if log is None:
        log = []
    if len(literals) == 2:
        return read(C, *literals, log)
    if len(literals) < 2:
        return
    try:
        M = f.RainbowSource(C)
    except ValueError:
        return
    rare = {
        s.sites[b.bit_length() - 1] * (-1 if m & b else 1): i
        for i, (s, (b, m)) in enumerate(zip(M.source.cores, M.local))
    }
    if not set(literals) <= rare.keys():
        return
    graph = f.identify(M.triples, parallel=True)
    if not graph:
        return
    sides, E = graph
    for cells in partitions(sides, E):
        num, D = frames(E, cells)
        if not num:
            continue
        for rows, P, form, d, e, g, h, S, v in positive(E, D, rare[literals[0]]):
            index = order(P)
            if index is None:
                continue
            k, U = index
            k -= 1
            links = {
                label: (i, j, x)
                for i, pair in enumerate(U)
                for j in pair
                for (x, y), label in E[j][2].items()
            }
            if not all(rare[l] in links for l in literals):
                continue
            sites = []
            targets = []
            for l in literals:
                i, j, x = links[rare[l]]
                sites.append((i + 1) % len(U))
                targets.append(
                    (Counter((j, g, h)), (form[j][0] * x + form[j][1] - S) % 3)
                )
            X = prescribe(U, k, d, sites, targets, log)
            if X:
                assert legal(P, d, X)
                sol = f.total(
                    f.L(0),
                    *(
                        f.L(j + 1, A * (X[j] + S + X[g] + X[h] - B))
                        for j, (A, B) in form.items()
                    ),
                )
                I = f.lift(E, D, rows, sol)
                W = M.old_word(I, pay=False)
                assert all(W[abs(l)] == int(l > 0) for l in literals)
                return W
