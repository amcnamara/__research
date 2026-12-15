"""Finite comparison for ternary cycles with arbitrary balanced offsets.

Preserve the orientation of the internal twist: only translations and rotations
are used on charts. Scale linear queries only in the projected computation.
"""

from collections import Counter
from itertools import combinations_with_replacement, product
from random import Random

import numpy as np
from checking_affine_ternary_words_before_and_after_rejoining import (
    crossed,
    printed_rows,
    read,
    score,
    solve,
    transformed,
)
from quadratic_survival_by_five_blocks_of_ternary_moments import matrix
from refuting_the_missing_flux_with_unrestricted_ternary_offsets import (
    affine,
    both,
    manifest,
    moments,
)
from ternary_cubic_closure_after_the_signed_choice_totals import Closure, reduce_affine


def orbit(c, S):
    n = len(c)
    for j in range(n):
        C = c[j:] + c[:j]
        yield tuple((x - C[0]) % 3 for x in C), (S + n * C[0]) % 3


def reps(n):
    for rest in product(range(3), repeat=n - 1):
        c = (0, *rest)
        for S in range(3):
            if (c, S) == min(orbit(c, S)):
                yield c, S


def readall(C, S, Y):
    n = len(C)
    Z = []
    for t in range(3):
        L = Y[
            ((Y == ((np.array(C) - t) % 3)) | (np.roll(Y, -1, axis=1) == 0)).all(axis=1)
            & ((Y.sum(axis=1) - S - n * t) % 3 == 0)
        ]
        T = (np.array([S] + [0] * (n - 1)) + t) % 3
        B = (L - T).cumsum(axis=1) % 3
        A = (T - B - np.roll(B, 1, axis=1)) % 3
        Z.extend(np.stack((A, B), axis=2).reshape(-1, 2 * n))
    return np.array(Z, dtype=np.int16)


def audit(n):
    K = np.array(
        [
            x
            for x in combinations_with_replacement(range(2 * n), 3)
            if len(set(x)) >= 2
            and not any(
                set(x) == {2 * i, 2 * i + 1, (2 * i - 1) % (2 * n)} for i in range(n)
            )
        ]
    )
    Y = np.array(tuple(product(range(3), repeat=n)), dtype=np.int16)
    P = np.array(
        [y for y in Y if any(y[1:]) and next(t for t in y if t) == 1], dtype=np.int16
    )
    reps0 = miss = short = 0
    cases = []
    caps = Counter()
    for c, S in reps(n):
        reps0 += 1
        Z = readall(c, S, Y)
        U = Z[:, K].sum(axis=-1) % 3
        holes = np.argwhere(~(U[:, :, None] == np.arange(3)).any(axis=0))
        for i, j in holes:
            cases.append((c, S, tuple(map(int, K[i])), int(j)))
        R = np.column_stack(((Z[:, 0] + Z[:, 1] + Z[:, -1]) % 3, Z[:, 1:-1:2]))
        tests = R @ P.T % 3
        has = ~(tests[:, :, None] == np.arange(3)).any(axis=0)
        for idx, target in np.argwhere(has):
            q = P[idx]
            d = pc(c, S, q, int(target))
            assert d in (2, 3)
            if d == 2:
                # Restore the omitted coefficient by translation invariance.
                row = tuple(q) + ((-sum(q[1:])) % 3,)
                assert n == 6 and row in (
                    (0, 1, 2, 1, 2, 1, 2),
                    (1, 2, 2, 2, 2, 2, 2),
                )
            caps[d] += 1
        if has.any():
            miss += 1
            short += int(has.sum())
    result = (reps0, miss, short, len(cases))
    assert result == {5: (51, 22, 78, 204), 6: (138, 12, 70, 140), 7: (315, 0, 0, 0)}[n]
    print(n, result, caps, flush=True)
    return cases


def pc(c, S, q, target):
    n = len(c)
    I = np.eye(n + 1, dtype=int)
    v = I[-1]
    row = np.append(q, S * q[0] - target)[None, :]
    F = reduce_affine(row)
    T = I[0] + np.eye(n)[:, 0:1].astype(int) * v * S
    B = np.vstack((I[1:-1], v * 0))
    u = B - np.roll(B, 1, axis=0) + T
    W = v * np.array(c)[:, None] - I[0]
    for cap in (2, 3):
        H = Closure(
            n - 1,
            cap,
            [((u[i] - W[i]) @ F % 3, u[(i + 1) % n] @ F % 3, 0) for i in range(n)],
            True,
        )
        if 1 in H.tab:
            return cap
    raise AssertionError((c, S, q, target))


def physical(n):
    count = 0
    A = manifest(n)[0]
    for c, S, K, t in audit(n):
        _, G = moments([S] + [0] * (n - 1), c)
        for e in set(K):
            L = list(K)
            L.remove(e)
            g, h = L
            if g == h:
                continue
            D = {**G, g: G[h], h: G[g]}
            B = crossed(A, g, h)
            U = affine(B, (g, h), D)
            F = matrix(U, [((e,), t)])
            assert F is not None
            H = Closure(F.shape[1] - 1, 2, both(U, F))

            assert 1 not in H.tab
            count += 1
    assert count == {5: 404, 6: 268, 7: 0}[n]
    print("native quadratic survival", n, count, flush=True)


def off_flux():
    # Sum request 2*a_0 + b_4 = 2. The two negated links arrive at one cell.
    A = manifest(5)[0]
    _, G = moments([0] * 5, [0, 0, 0, 1, 1])
    assert G[0] == G[9] == 0
    T = affine(crossed(A, 0, 9), (0, 9), G)
    for seed in (37, 38):
        C, K = transformed(printed_rows(30, T), Random(seed))
        assert K[7] == (-154, -107)[seed - 37]
        for v in (0, 1, 2):
            z = K[3 * v + 1]
            W = read(C, z, [], solve)
            if v == 2:
                assert W is False
            else:
                assert W and score(C, W) == 0 and W[abs(z)] == int(z > 0)
        print("off flux", len(C), seed, K[7], flush=True)


if __name__ == "__main__":
    assert __debug__
    off_flux()
    for n in (5, 6, 7):
        physical(n)
