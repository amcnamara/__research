"""Recover a Boolean word before proposing the next eligible exclusion.

Only the decoded clauses and binary history are read. The proof gives
a family where one of the starts works. Failure to verify is inconclusive.
All algebra in this implementation uses integers.
"""

from collections import Counter
from itertools import combinations

from implication_pair_selection import solve_binary


def reduced(F):
    return [tuple(sorted(set(C))) for C in F if not any(-x in C for x in C)]


def graph(F):
    """Choose the minority orientation. Count pairs in common negative clauses with multiplicity."""
    counts = Counter(x for C in F for x in C)
    names = sorted({abs(x) for x in counts})
    sign = {x: (1 if counts[x] <= counts[-x] else -1) for x in names}
    pos = {sign[x] * x: i for i, x in enumerate(names)}
    neighbours = [Counter() for _ in names]
    for C in F:
        if len(C) == 3 and all(-x in pos for x in C):
            for a, b in combinations(C, 2):
                i, j = pos[-a], pos[-b]
                neighbours[i][j] += 1
                neighbours[j][i] += 1
    B = [tuple(row.items()) for row in neighbours]
    d = max((sum(row.values()) for row in neighbours), default=0)
    return tuple(pos), B, d


def apply(B, x):
    return [sum(c * x[j] for j, c in row) for row in B]


def trial(x, F, A):
    return all(any(x[abs(a)] == (a > 0) for a in C) for rows in (F, A) for C in rows)


def recover_word(H, rows, history, log=None):
    """Return a checked dict indexed from 1. The two inputs are signed CNFs.
    Beyond the promise we may decline even on a satisfiable source.
    """
    F, A = reduced(rows), list(history)
    names, B, d = graph(F)
    if not names or not d:
        return
    if log is None:
        log = []
    n = len(B)
    h = n.bit_length()
    steps = 128 * (h + 8)
    for i in range(n):
        w = [int(j == i) for j in range(n)]
        for k in range(1, steps + 1):
            w = [d * u - y for u, y in zip(w, apply(B, w), strict=True)]
            if k != steps and k & (k - 1):
                continue
            for orientation in (1, -1):
                b = [int(orientation * t > 0) for t in w]
                for j in range(h + 1):
                    a = {abs(x): (t ^ (x < 0)) for x, t in zip(names, b, strict=True)}
                    if trial(a, F, ()):
                        # The promise forces the active word before the history.
                        # Any remaining coordinates are governed by 2-SAT.
                        keep = solve_binary(
                            H, A, [x if v else -x for x, v in a.items()]
                        )
                        if keep is None:
                            return
                        answer = {x: int(x in keep) for x in range(1, H + 1)}
                        assert trial(answer, F, A)
                        log.append((i, k, orientation, j))
                        return answer
                    nxt = [int(4 * s < d) for s in apply(B, b)]
                    if nxt == b:
                        break
                    b = nxt


def decoded(H, rows, history, eligible, log=None):
    """Adapter for the zero-based r1854 callback with a chronological history."""
    A = [((1 - 2 * u) * (i + 1), (1 - 2 * v) * (j + 1)) for i, j, u, v in history]
    x = recover_word(H, rows, A, log)
    if x and eligible:
        i, j = next(iter(eligible))
        return i, j, 1 - x[i + 1], x[j + 1]


def as_given(D, Z, J, table, eligible, tuples, earlier):
    """Use the existing signed program decoder, then read the actual rows."""
    from keeping_one_unseen_release_in_the_ternary_strip import identify
    from recovering_the_clause_matrix_of_a_single_ternary_strip import recover

    R = recover(D)
    if not R or not (data := identify(R.program)) or data[1]:
        return
    back = {name: key for key, name in table.items()}
    M = data[0].M
    return decoded(M.h, M.rows, [back[x] for x in J], eligible)
