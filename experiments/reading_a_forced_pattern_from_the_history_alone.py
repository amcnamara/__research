"""A partial public rule for the single positive matching. It sees only H and the bans.

Close binary rows, identify signed copies, extract linear consequences per
remaining row scope, and repeat. A move uses a global consequence or a
verified assignment. Inconclusive is not an exclusion.
"""

from collections import Counter
from itertools import combinations

from choosing_a_pair_without_finding_a_propagation_witness import (
    affine_rows,
    pivots,
    reduce_bit,
)
from choosing_one_pair_on_a_fixed_matching_of_positive_triples import (
    clause,
    holds,
    matching,
    pairs,
)
from implication_pair_selection import solve_binary
from keeping_one_solution_by_deleting_a_single_pair_pattern import core


def close(n, A):
    # The literal numbered 2*i+u represents setting zero-based variable i to u.
    R = [1 << i for i in range(2 * n)]
    for x, y in A:
        a = 2 * (abs(x) - 1) + int(x > 0)
        b = 2 * (abs(y) - 1) + int(y > 0)
        R[a ^ 1] |= 1 << b
        R[b ^ 1] |= 1 << a
    for i in range(len(R)):
        r = R[i]
        bit = 1 << i
        R = [w | r if w & bit else w for w in R]
    fixed = 0
    for i, s in enumerate(R):
        if s & (1 << (i ^ 1)):
            fixed |= 1 << (i ^ 1)
    if fixed & (fixed >> 1) & ((4**n - 1) // 3):
        return None
    return [v | fixed for v in R]


def absent(R, i, j, u, v):
    a, b = 2 * i + u, 2 * j + v
    return R[a] & 1 << (a ^ 1) or R[b] & 1 << (b ^ 1) or R[a] & 1 << (b ^ 1)


def edges(n, R, width):
    E = {
        (i, j)
        for i, j in combinations(range(n), 2)
        if not any(absent(R, i, j, u, v) for u, v in pairs)
    }
    return sorted(core(n, E, width))


def fold(n, R, F):
    """Only genuine implications and identifications. Each representative
    is a one-based unnegated input, and the remaining names get signed aliases."""
    leaders = {}
    fixed = {}
    alias = {}
    for i in range(1, n + 1):
        zero, one = R[2 * i - 2 : 2 * i]
        if zero & 1 << (2 * i - 1):
            fixed[i] = 1
        elif one & 1 << (2 * i - 2):
            fixed[i] = 0
        else:
            if one not in leaders:
                leaders[one] = i
                leaders[zero] = -i
            alias[i] = leaders[one]
    rows = []
    for row in F:
        if any(fixed.get(abs(x)) == (x > 0) for x in row):
            continue
        t = {alias[abs(x)] * (1 if x > 0 else -1) for x in row if abs(x) not in fixed}
        if not any(-v in t for v in t):
            rows.append(tuple(sorted(t)))
    return rows, alias, fixed


def project(T, E, log=None):
    # Prefer a pair used often in surviving ternaries. The two choices
    # are simultaneous. No nonlinear consequence is inserted into a trial.
    cnt = Counter(abs(x) - 1 for t in T if len(t) == 3 for x in t)
    for i, j in sorted(E, key=lambda e: -(cnt[e[0]] + cnt[e[1]])):
        if i not in cnt or j not in cnt:
            continue
        for u, v in pairs:
            pin = {i + 1: u, j + 1: v}
            rows = [
                tuple(x for x in t if abs(x) not in pin)
                for t in T
                if not any(pin.get(abs(x)) == (x > 0) for x in t)
            ]
            if not all(rows) or 0 in pivots(affine_rows(rows)):
                if log is not None:
                    log.append(("project", i, j, u, v))
                return i, j, u, v


def read(H, history, width=0, log=None, *, trials=True):
    F = matching(H)
    A = {tuple(sorted(clause(*b))) for b in history}
    E = None
    while True:
        B = sorted(A)
        R = close(H, B)
        if R is None:
            return
        if E is None:
            E = edges(H, R, width)
        if not E:
            return
        for i, j in E:
            for u, v in pairs:
                if absent(R, i, j, u, v):
                    return i, j, u, v
        T, alias, fixed = fold(H, R, F + B)
        if not all(T):
            return
        basis = pivots(affine_rows(T))
        if 0 in basis:
            return
        if log is not None:
            log.append(
                (len(A), len(fixed), len(set(map(abs, alias.values()))), len(basis))
            )
        before = len(A)
        # Every surviving row of size at most two is also a binary constraint.
        for t in T:
            if len(t) <= 2:
                A.add((t[0], t[-1]))
        recorded = {}
        for x in sorted(set(map(abs, alias.values()))):
            f = reduce_bit(basis, 1 << x)
            if f < 2:
                u = x if f else -x
                A.add((u, u))
            elif f // 2 in recorded:
                y = recorded[f // 2]
                z = -x if f % 2 else x
                A.add(tuple(sorted((-y, z))))
                A.add(tuple(sorted((y, -z))))
            else:
                recorded[f // 2] = -x if f % 2 else x
        if len(A) > before:
            continue
        if trials and (move := project(T, E, log)):
            return move
        # Two deterministic candidates. Never infer failure from their rejection.
        pins = [
            x if reduce_bit(basis, 1 << x) % 2 else -x
            for x in sorted(set(map(abs, alias.values())))
        ]
        for test in ([], pins):
            w = solve_binary(H, B, test)
            if w is not None:
                y = tuple(int(i in w) for i in range(1, H + 1))
                if holds(y, F + B):
                    i, j = E[0]
                    return i, j, 1 - y[i], y[j]
        return
