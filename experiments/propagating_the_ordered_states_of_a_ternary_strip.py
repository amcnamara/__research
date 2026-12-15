"""Glue short tables by partial bijections of ordered states and trits."""

from collections import defaultdict
from itertools import product

from reading_two_sections_of_one_ternary_strip_together import (
    acquire,
    packet,
    pairs,
    step,
    trits,
)
from reading_two_sections_of_one_ternary_strip_together import run as parallel
from retaining_a_matching_of_requested_ternary_colours import close


def group(U, k, d, Q, s, cols, fixed, idx):
    ends = {Q[i] for j in idx for i in (j, j - s)}
    keys = sorted(ends - fixed.keys())
    if len(keys) > 2:
        return
    rows = set()
    for word in product(trits, repeat=len(keys)):
        A = {e: fixed[e] for e in ends if e in fixed} | dict(zip(keys, word))
        table = {(x, x) for x in pairs}
        for j in idx:
            i = cols[j]
            a = Q[j - s]
            edge = step(
                d[U[i - k - 1][1]],
                d[U[i - 1][1]],
                d[U[i][0]],
                (A[a] + d[a]) % 3,
                A[Q[j]],
            )
            table = {(x, z) for x, y in table for z, _ in edge[y]}
        rows.update((x, y) + word for x, y in table)
    return list(keys), sorted(rows)


def propagate(tables):
    """Every incident field of a row must determine that row."""
    by = defaultdict(list)
    for fields, rows in tables:
        if not rows:
            return False
        for j, v in enumerate(fields):
            R = {r[j]: r for r in rows}
            if len(R) != len(rows):
                return
            by[v].append((fields, R))
    ans = {}
    for v in by:
        if v in ans:
            continue
        for x in by[v][0][1]:
            part = {v: x}
            todo = [v]
            ok = True
            while todo and ok:
                a = todo.pop()
                for fields, R in by[a]:
                    if part[a] not in R:
                        ok = False
                        break
                    for b, y in zip(fields, R[part[a]]):
                        if b in part:
                            if part[b] != y:
                                ok = False
                        else:
                            todo.append(b)
                            part[b] = y
            if ok:
                ans.update(part)
                break
        else:
            return False
    return ans


def copies(U, k, d, g, h, S, fixed, log, cap=1):
    P = packet(U, k, g, h, fixed)
    if not P:
        return
    cols, Q, s = P
    L = len(Q)
    if L < 12 or L % 4:
        return
    A = {e: x for e, x in fixed.items() if e not in (g, h)}
    bt = [
        (a, (-S - a) % 3)
        for a in trits
        if (g not in fixed or fixed[g] == a)
        and (h not in fixed or (fixed[h] + a + S) % 3 == 0)
    ]
    if not bt:
        return False
    for origin in range(4):
        groups = [
            group(U, k, d, Q, s, cols, A, [(j + t) % L for t in range(4)])
            for j in range(origin, L, 4)
        ]
        if None in groups:
            continue
        tables = [([g, h], bt)]
        for j, (extra, R) in enumerate(groups):
            left = {r[1] for r in groups[j - 1][1]}
            right = {r[0] for r in groups[(j + 1) % len(groups)][1]}
            rows = [r for r in R if r[0] in left and r[1] in right]
            tables.append(([~j, ~((j + 1) % len(groups))] + extra, rows))
        solution = propagate(tables)
        if solution is None:
            continue
        log.append(("ordered", L, s, L - len(A), origin))
        if solution is False:
            return False
        X = A | {j: x for j, x in solution.items() if j >= 0}
        assert len(X) == L and all(X[e] == x for e, x in fixed.items())
        if not close(cols, U, k, d, X):
            raise AssertionError("the chosen tables did not give a closed walk")
        return X


def decide(U, k, d, g, h, S, fixed, log, cap=1):
    X = parallel(U, k, d, g, h, S, fixed, log)
    if X is None:
        X = copies(U, k, d, g, h, S, fixed, log)
    return X


def read(C, J, log=None):
    return acquire(C, J, log, backend=decide)
