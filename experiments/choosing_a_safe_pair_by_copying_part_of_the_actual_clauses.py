"""A safe prohibition from a signed literal substitution, with no model.

Names in the CNF are positive integers. theta[i] = (j,f) represents
x_i <- x_j XOR f. Index 0 denotes the constant zero. Missing entries
are copied unchanged. Neither the hidden block type nor any generating
label is an argument. Failure of any search is inconclusive.
"""

from collections import defaultdict
from itertools import chain

from choosing_a_pair_without_finding_a_propagation_witness import (
    forbidden,
    pivots,
    reduce_bit,
)


def scopes(rows):
    grouped = defaultdict(set)
    for r in rows:
        if any(-i in r for i in r):
            continue
        S = tuple(sorted({abs(p) for p in r}))
        grouped[S].add(frozenset(-p for p in r if p < 0))
    return dict(grouped)


def is_xor(B):
    return len(B) == 4 and len({len(p) % 2 for p in B}) == 1


def images(rows, theta):
    for r in rows:
        q = set()
        for p in r:
            i, f = theta.get(abs(p), (abs(p), 0))
            neg = (p < 0) ^ f
            if not i:
                if neg:
                    break
                continue
            u = -i if neg else i
            if -u in q:
                break
            q.add(u)
        else:
            yield frozenset(q)


def certified(rows, move, theta):
    """Every clause maps to true or to an actual clause. The ban maps to true."""
    rows = list(rows)
    source = {frozenset(r) for r in rows}
    return not list(images([forbidden(*move)], theta)) and all(
        r in source for r in images(rows, theta)
    )


def component(root, touch):
    if not 0 < len(touch[root]) < 4:
        return
    S = {root}
    E = set()
    border = set()
    stack = [root]
    while stack:
        i = stack.pop()
        for row in touch[i]:
            E.add(row)
            for v in row:
                if len(touch[v]) >= 4:
                    border.add(v)
                elif v not in S:
                    S.add(v)
                    stack.append(v)
    return S, E, border


def match(touch, a, b):
    """Joint refinement on parity scopes. If colors tie, decline."""
    A = component(a, touch)
    B = component(b, touch)
    if A is None or B is None:
        return
    U, E, H = A
    V, D, K = B
    if U & V or H != K or len(U) != len(V) or len(E) != len(D):
        return
    colour = {i: int(i in {a, b}) for i in U | V}
    colour.update({i: k + 2 for k, i in enumerate(sorted(H))})
    for _ in range(len(colour) + 1):
        tags = {}
        order = {}
        for i, base in colour.items():
            t = (
                base,
                tuple(
                    sorted(
                        tuple(sorted(colour[j] for j in r))
                        for r in touch[i]
                        if r in E or r in D
                    )
                ),
            )
            tags[i] = order.setdefault(t, len(order))
        if len(order) == len(set(colour.values())):
            colour = tags
            break
        colour = tags
    dest = {colour[i]: i for i in U}
    if len(dest) == len(U) and set(dest) == {colour[i] for i in V}:
        return {i: dest[colour[i]] for i in V}


def orient(P, rows, history):
    """Find the polarity of the copy. An extra singleton can remain at the source."""
    table = scopes(rows)
    eq = []
    for S, C in table.items():
        if not any(i in P for i in S):
            continue
        M = {i: P.get(i, i) for i in S}
        if len(set(M.values())) != len(M):
            return
        T = table.get(tuple(sorted(M.values())), set())
        if len(S) == 3 and is_xor(C) and is_xor(T):
            rhs = (len(next(iter(C))) ^ len(next(iter(T)))) & 1
            eq.append(rhs | sum(1 << i for i in S if i in P))
        elif len(C) == len(T) == 1:
            c = next(iter(C))
            t = next(iter(T))
            for i, j in M.items():
                eq.append(((i in c) ^ (j in t)) | ((1 << i) if i in P else 0))
        else:
            return
    # Make the last history clause a tautology.
    u, v = history[-1]
    if P.get(abs(u), abs(u)) != P.get(abs(v), abs(v)):
        return
    eq.append((1 ^ (u < 0) ^ (v < 0)) | sum(1 << abs(i) for i in (u, v) if abs(i) in P))
    B = pivots(eq)
    if 0 in B:
        return
    theta = {i: (j, reduce_bit(B, 1 << i) & 1) for i, j in P.items()}
    live = {i for S in table for i in S}
    for r in history:
        for p in r:
            if abs(p) not in live:
                theta[abs(p)] = (0, int(p > 0))
    return theta


def copy_rule(rows, history, eligible):
    """One-based rows and history clauses, not labels of the test generator."""
    if not history or len(history[-1]) != 2:
        return
    touch = defaultdict(list)
    for S, C in scopes(rows).items():
        if len(S) == 3 and is_xor(C):
            for i in S:
                touch[i].append(S)
    v, w = sorted(map(abs, history[-1]))
    allowed = eligible if callable(eligible) else set(eligible).__contains__
    for a, b in ((v, w), (w, v)):
        P = match(touch, a, b)
        if not P:
            continue
        theta = orient(P, rows, history)
        if theta is None:
            continue
        for i, j in sorted(P.items()):
            z = theta[i][1] ^ 1
            move = (i, j, z, 0) if i < j else (j, i, 0, z)
            if allowed(move[:2]) and certified(chain(rows, history), move, theta):
                return move, theta


def decoded(rows, history, eligible):
    A = [forbidden(i + 1, j + 1, u, v) for i, j, u, v in history]
    E = eligible if callable(eligible) else set(eligible).__contains__
    r = copy_rule(list(rows), A, lambda p: E((p[0] - 1, p[1] - 1)))
    if r:
        (i, j, u, v), _ = r
        return i - 1, j - 1, u, v


def as_given(D, Z, J, table, eligible, tuples, earlier):
    """Callback in the r1854 public format."""
    from keeping_one_unseen_release_in_the_ternary_strip import identify
    from recovering_the_clause_matrix_of_a_single_ternary_strip import recover

    R = recover(D)
    if not R or not (data := identify(R.program)):
        return
    back = {key: p for p, key in table.items()}
    return decoded(data[0].M.rows, [back[k] for k in J], eligible)
