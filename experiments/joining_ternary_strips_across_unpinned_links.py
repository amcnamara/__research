"""Complete a cyclic sequence of ternary strips, retaining ordered boundary values.

Only the number of unspecified matching links at one interface is capped.
The two reversed links are tried jointly, before applying this cap.
"""

from itertools import product
from math import gcd

from retaining_a_matching_of_requested_ternary_colours import close, trits
from retaining_a_matching_of_requested_ternary_colours import read as recover


def strips(n, k, parity):
    """Bottom positions, ordered so that the top feeds the next strip."""
    a = gcd(n, k + 1)
    return [
        [(1 - parity + 2 * k * r + (k + 1) * j) % n for j in range(n // a)]
        for r in range(a // 2)
    ]


def complete(keys, given, total):
    fixed = {j: given[j] for j in keys if j in given}
    free = [j for j in keys if j not in fixed]
    rem = (total - sum(fixed.values())) % 3
    if not free:
        return [] if rem else [fixed]
    return [
        fixed | dict(zip(free, (*x, (rem - sum(x)) % 3)))
        for x in product(trits, repeat=len(free) - 1)
    ]


def cycle(V, U, k, d, domains):
    # Domain i is the ordered assignment leaving strip i. Retain the
    # identity of the starting assignment until the cycle actually closes.
    current = {(a, a) for a in range(len(domains[-1]))}
    back = []
    for i, v in enumerate(V):
        edges = [[] for _ in domains[i - 1]]
        for b, X in enumerate(domains[i - 1]):
            for c, Y in enumerate(domains[i]):
                if (len(V) > 1 or b == c) and close(v, U, k, d, X | Y):
                    edges[b].append(c)
        parent = {(a, c): b for a, b in sorted(current) for c in edges[b]}
        if not parent:
            return
        back.append(parent)
        current = parent
    start = next((a for a, b in current if a == b), None)
    if start is None:
        return
    answer = {}
    c = start
    for i in reversed(range(len(V))):
        answer.update(domains[i][c])
        c = back[i][start, c]
    assert c == start
    for v in V:
        if not close(v, U, k, d, answer):
            raise AssertionError("lost a compatible boundary")
    return answer


def solve(U, k, d, g, h, S, fixed, log, cap=2):
    n = len(U)
    if n % 2 or k % 2 == 0 or not fixed:
        return
    parity = next(
        (
            a
            for a in range(2)
            if set(fixed) | {g, h} <= {U[i][0] for i in range(a, n, 2)}
        ),
        None,
    )
    if parity is None:
        return
    V = strips(n, k, parity)
    right = [[U[(i + k) % n][0] for i in v] for v in V]
    unknown = [sum(e not in fixed and e not in (g, h) for e in keys) for keys in right]
    if max(unknown) > cap:
        return
    offsets = [
        sum(
            d[U[i - k][0]] + d[U[i - k - 1][1]] + d[U[i - 1][1]] + d[U[i][0]] for i in v
        )
        % 3
        for v in V
    ]
    assert sum(offsets) % 3 == 0
    log.append(("strips", k, len(V), len(V[0]), sum(unknown), max(unknown)))
    for t in trits:
        u = (-S - t) % 3
        if fixed.get(g, t) != t or fixed.get(h, u) != u:
            continue
        given = fixed | {g: t, h: u}
        for first in trits:
            total = first
            domains = []
            for fee, keys in zip(offsets, right):
                total = (total + fee) % 3
                choices = complete(keys, given, total)
                if not choices:
                    break
                domains.append(choices)
            else:
                answer = cycle(V, U, k, d, domains)
                if answer is not None:
                    assert len(answer) == 2 * n and all(
                        answer[e] == x for e, x in given.items()
                    )
                    return answer
    return False


def read(C, J, log=None, cap=2):
    """Return a verified word, False for impossible, None outside the chart."""
    return recover(C, J, log, cap, backend=solve)
