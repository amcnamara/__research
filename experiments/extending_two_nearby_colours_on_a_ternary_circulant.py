"""Recover a plane using two compatibility equations in a common interval."""

from itertools import product

from retaining_one_ternary_reading_while_choosing_another import (
    choices,
    coefficients,
    evaluation,
    f,
    homogeneous,
    legal,
    locations,
    measure,
    motion,
    opposite,
    plane,
    signed,
    test,
)


def reverse(p):
    return opposite(p[::-1])


def patterns(k):
    if k == 2:
        return ("FBFBFBBBBBFB", "FBBFBFFBBBFB")
    if k == 3:
        return ("FBBBFB",)
    if k == 4:
        return ("FBFBBFFBFB",)
    if k == 5:
        return ("FBBBFFFB", "FBBBBBFB", reverse("FBBBBBFB"))
    if k % 2 == 0:
        return ("FF" + "B" * (k - 3) + "FBFBB",)
    w = "F" + "B" * (k - 2) + "FFFB"
    return (w, reverse(w))


def null(B, m):
    # Matrix on m internal variables, with zero at the two boundaries.
    A = {}
    for row in B:
        f.add(A, row)
    for t in range(1, m + 1):
        if t in A:
            continue
        X = f.solution([*A.values(), f.plus(f.L(t), f.L(0, -1))])
        yield [f.value(f.L(i), X) for i in range(1, m + 1)]


def interior(k, P):
    m = len(P)
    B = []
    adj = [f.L(0, 0)] * m
    for i, c in enumerate(P):
        s = 1 if c == "F" else -1
        loc = [i + s * t for t in range(1, k + 1) if 0 <= i + s * t < m]
        B.append(f.total(f.L(i + 1), *(f.L(j + 1, -1) for j in loc)))
        for j in [i] + loc:
            adj[j] = f.plus(adj[j], f.L(i + 1, 1 if j == i else -1))
    rows = list(null(adj, m))
    H = list(null(B, m))
    assert len(H) == len(rows) == 2
    L = [
        [sum(r[: k - j]) % 3 for j in range(k)]
        for r in ([a if b == "B" else 0 for a, b in zip(row, P)] for row in rows)
    ]
    R = [
        [sum(r[: k - j]) % 3 for j in range(k)]
        for r in (
            [a if b == "F" else 0 for a, b in zip(row[::-1], P[::-1])] for row in rows
        )
    ]
    return ["".join(map(str, q)) for q in H], L, R


def repairs(k, Q, size, A, start, sign):
    # Index zero of A is the nearest position to the middle.
    z, c = homogeneous(k, Q)
    v = z[-k:]
    for i in range(size - k):
        v.append((sum(v[i : i + k]) - c) % 3)
    p = [0] * k + [2 * (v[i + k] - v[i]) % 3 for i in range(k, size - k)]
    wave = [0] * (k - 1) + [1]
    for i in range(size - 1):
        wave.append(sum(wave[i : i + k]) % 3)
    yield ()
    for b in (0, 1, 2, None):
        w = A[1] if b is None else [(r + b * s) % 3 for r, s in zip(*A)]
        if not any(w):
            continue
        tail = [
            sum(x * y for x, y in zip(w, wave[i : i + k][::-1])) % 3
            for i in range(size)
        ]
        q = tail[::-1]

        def index(i):
            return start + sign * i

        for i in range(k, size - k):
            if p[i] and q[i]:
                yield (index(i),)
                break
        else:
            i = next(i for i in range(2 * k, 3 * k) if p[i])
            j = next(j for j in range(i - k, i) if q[j])
            yield index(i), index(j)


def cluster(U, k, d, start, P, L, R, log):
    # Both sides see an uncharged closed block with the nonstationary end inward.
    n = len(U)
    m = len(P)
    v = coefficients(U, k, d)
    width = max(13, 4 * k + 3)
    W = [None] * n
    for i, b in enumerate(P):
        W[(start + i) % n] = b

    def side(s, orig, T):
        abc = [v[(orig - s * (4 * k + width - j)) % n] for j in range(width)]
        j, w, t = next(choices(k, abc))
        gap = 4 * k + width - j - len(w)
        assert gap >= 4 * k
        seq = "F" * k + t + "B" * gap
        for i, b in enumerate(seq):
            r = (orig + s * (i - len(seq))) % n
            assert not W[r]
            W[r] = b if s == 1 else opposite(b)
        return list(dict.fromkeys(repairs(k, t, gap, T, orig - s * gap, s)))

    left = side(1, start, L)
    right = side(-1, start + m - 1, R)
    W = [w or "B" for w in W]
    for flips in sorted((a + b for a, b in product(left, right)), key=len):
        X = test(U, k, d, W, flips)
        if X:
            log.append(("used", start, P, tuple(j % n for j in flips)))
            return X
    raise AssertionError((n, k, start, P, left, right))


def independent(V, h, i):
    (a, b), (c, d) = [(evaluation(v, i, h[0]), evaluation(v, i, h[1])) for v in V]
    return (a * d - c * b) % 3


def two_starts(k, V, i, j):
    # The interval between occurrences is at least 2k+2.
    a, b = i, j
    r = t = "FB"
    if k % 3 == 1:
        for a, t, r, w in product(
            (i - 2, i - 3), ("FBBB", "FFFB"), ("FBBB", "FFFB"), (j, j + 1)
        ):
            # Test both compact changes before constructing the full middle.
            u = {"FBBB": "1121", "FFFB": "1211"}
            (x, y), (z, l) = [
                (evaluation(v, a, u[t]), evaluation(v, w, u[r])) for v in V
            ]
            if (x * l - y * z) % 3:
                b = w
                break
        else:
            raise AssertionError("outward replacement")
    gap = b - a - len(t)
    assert gap >= 2 * k
    return a, t + "F" * k + "B" * (gap - k) + r


def bounded(U, k, d, p, q, log):
    """Keep both trits and a witness across at most six open wires."""
    n = len(U)
    if k != 2 or n < 5 or any(sum(v.values()) % 3 for v in (p, q)):
        return
    boundary = set()
    keep = {((), 0, 0): {}}
    peak = 0
    rows = [
        (U[(i - k) % n][0], U[(i - k - 1) % n][1], a, b) for i, (a, b) in enumerate(U)
    ]
    todo = set(range(n))
    while todo:
        i = min(todo, key=lambda t: (len(boundary.symmetric_difference(rows[t])), t))
        todo.remove(i)
        row = rows[i]
        a, b = row[2:]
        boundary.symmetric_difference_update(row)
        wires = sorted(boundary)
        if len(wires) > 6:
            return
        peak = max(peak, len(wires))
        T = {}
        for y in product(range(3), repeat=4):
            z = dict(zip(row, y))
            if z.get(U[0][0], 0) or not legal([row], d, z):
                continue
            r, s = [v.get(a, 0) * z[a] + v.get(b, 0) * z[b] for v in (p, q)]
            for (_, x, w), X in keep.items():
                if all(X.get(j, t) == t for j, t in z.items()):
                    Y = X | z
                    T.setdefault(
                        (tuple(Y[j] for j in wires), (x + r) % 3, (w + s) % 3), Y
                    )
        keep = T
    assert not boundary
    log.append(("table", peak, len(keep)))
    return {(x, y): X for (_, x, y), X in keep.items()}


def near(U, k, d, p, q, log):
    n = len(U)
    if k < 2 or sum(d.values()) % 3:
        return
    V = [coefficients(U, k, A) for A in (p, q)]
    if n >= 52 * k + 40:
        for P in patterns(k):
            H, L, R = interior(k, P)
            start = next((i for i in range(n) if independent(V, H, i)), None)
            if start is not None:
                break
        else:
            info = locations(*V)
            if not info or info[0] < 2 * k + 2:
                return
            _, i, j = info
            if j - i > n // 2:
                i, j = j, i + n
            start, P = two_starts(k, V, i, j)
            H, L, R = interior(k, P)
            assert independent(V, H, start)
        X = cluster(U, k, d, start, P, L, R, log)
        Y, Z = [motion(U, k, (start, w, None)) for w in H]
        ans = {}
        for a, b in product(range(3), repeat=2):
            M = {j: (X[j] + a * Y[j] + b * Z[j]) % 3 for j in X}
            ans[measure(p, M), measure(q, M)] = M
        assert len(ans) == 9
        return ans
    return plane(U, k, d, p, q, log) or bounded(U, k, d, p, q, log)


def read(C, first, second, log=None):
    R = signed(C, first, second, log, backend=near)
    if R is not None:
        return R.get((first, second), False)
