"""Verify the finite cases of the eight-endpoint rotation lemma over F3.

We enumerate only the relative locations of two requested tails.
The two reversed arcs are checked together by exact vector comparisons.
"""

import numpy as np
from extending_two_nearby_colours_on_a_ternary_circulant import interior, patterns
from retaining_one_ternary_reading_while_choosing_another import f


def determinant(x, y):
    return (x[0] * y[1] - x[1] * y[0]) % 3


def verify(k, P):
    H, L, R = interior(k, P)
    assert any(determinant(x, y) for x in zip(*L) for y in zip(*R))
    if k % 3 == 1:
        assert any(sum(a) % 3 for a in L)
    if k >= 6:
        assert determinant([a[0] for a in L], [a[0] for a in R])
        if k % 2 == 0:
            S = ["10" + "12" * (k // 2) + "02", "01" + "12" * ((k - 4) // 2) + "110211"]
        else:
            S = ["11" + "21" * ((k - 3) // 2) + "0000", "0" * (k - 1) + "1211"]
            if P.count("F") > 4:
                S = [w[::-1] for w in S]
        assert H == S or H == S[::-1] or all(inspan(H, w) for w in S)
    for w in H:
        assert len(w) == len(P)
        z = [0] * k + list(map(int, w)) + [0] * k
        for i, c in enumerate(P, k):
            assert z[i] == sum(z[i - k : i] if c == "B" else z[i + 1 : i + 1 + k]) % 3
    return H


def inspan(H, w):
    a, b = (f.total(*(f.L(i + 1, int(t)) for i, t in enumerate(h))) for h in H)
    B = {}
    f.add(B, a)
    f.add(B, b)
    return f.add(B, f.total(*(f.L(i + 1, int(t)) for i, t in enumerate(w)))) < 0


def ends(k, x):
    return {x // 2, x // 2 + k + 1 - x % 2}


def arrays(k, H, pad):
    table = []
    for w in H:
        x = [0] * pad + list(map(int, w)) + [0] * pad
        z = []
        for i, a in enumerate(x):
            b = -sum(x[i + 1 : i + 1 + k]) % 3
            z.extend((b, (a - b) % 3))
        table.append(z)
    return np.asarray(table, dtype=np.int16)


def certify(k):
    D = 2 * k + 1
    ps = patterns(k)
    m = max(map(len, ps))
    radius = k + m + 2
    region = range(-2 * radius, 2 * (D + radius + 1))
    data = [arrays(k, verify(k, p), 2 * radius + D + 4) for p in ps]
    endpoints = [ends(k, t) for t in region]
    checks = 0
    for e in (0, 1):
        for r in range(2, 2 * D + 2):
            forbidden = ends(k, e) | ends(k, r)
            if len(forbidden) < 4:
                continue
            rows = []
            for Y in data:
                a = np.arange(0, Y.shape[1] - r, 2)
                z = Y[:, a + e] - Y[:, a + r]
                keep = np.any(z, axis=0)
                a = a[keep]
                z = z[:, keep]
                loc = a[:, None] + np.array(region)
                assert loc.min() >= 0 and loc.max() < Y.shape[1]
                rows.append((z[0, :, None] * Y[1, loc] - z[1, :, None] * Y[0, loc]) % 3)
            signatures = np.vstack(rows).T
            goal = -signatures[e - region.start]
            T = {}
            for t, Y in enumerate(signatures):
                if forbidden & endpoints[t]:
                    continue
                for j in T.get(((goal - Y) % 3).tobytes(), []):
                    assert endpoints[t] & endpoints[j], (k, e, r, region[t], region[j])
                T.setdefault(Y.tobytes(), []).append(t)
                checks += 1
    return checks


if __name__ == "__main__":
    C = [certify(k) for k in range(2, 41)]
    print(sum(C), C)
