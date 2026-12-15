"""Find one pairing supporting all individual requests on a wheel expansion."""

from collections import defaultdict

import networkx as nx
from pairing_the_four_reversed_tails_on_actual_ternary_words import (
    columns,
    f,
    frames,
    legal,
    partitions,
    tests,
)
from reading_three_unavoidable_reversals_on_a_ternary_chart import options

# Remove zero from this signed-free chart. Its four dangling links
# (0,1,6,2) are the input, input, output, output of the replacement.
TILE = [6, 2, 7, 4, 1, 10, 11, 8, 0, 5, 3, 9]


def grow(A, N):
    def link(i, e):
        if e in (6, 2):
            return 10 * i + (4 if e == 6 else 0)
        if e in (0, 1):
            x = A[2 * i + e]
            return 10 * (x // 2) + (4 if x % 2 == 0 else 0)
        return 10 * i + e - 2

    return [link(i, e) for i in range(len(A) // 2) for e in TILE[2:]], {
        link(x // 2, 6 if x % 2 == 0 else 2) for x in N
    }


def route(Q, F, e, v):
    # Use one fixed pairing and one channel for the request.
    a, b, c, d = sorted(F)
    tail, head, _, _ = columns(Q)
    X = dict.fromkeys(tail, 0)
    unknown = set(tail) - F
    if e in F:
        X[e] = v
        X[{a: b, b: a, c: d, d: c}[e]] = -v % 3
    elif e in unknown:
        unknown.remove(e)
        X[e] = v
    path = [0]
    parent = {0: None}
    for i in path:
        for j in Q[i]:
            h = i ^ tail[j] ^ head[j]
            if j in unknown and h not in parent:
                path.append(h)
                parent[h] = j
    assert len(path) == len(Q)

    def surplus(i):
        x, y, z, t = Q[i]
        return (
            X[z] + X[t] - (1 - 2 * int(x in F)) * X[x] - (1 - 2 * int(y in F)) * X[y]
        ) % 3

    for i in path[:0:-1]:
        j = parent[i]
        X[j] = (surplus(i) * (1 - 2 * int(tail[j] == i))) % 3
    assert all(not surplus(i) for i in path)
    return X


def local(P, S, border):
    options_at = {i: options(P[i], set()) for i in S}
    table = {}
    active = None

    def rec(left, X):
        nonlocal active
        if not left:
            key = tuple(X[e] for e in border)
            table[key] = X
            if not any(key) and all(x for e, x in X.items() if e not in border):
                active = X
            return
        i = min(left, key=lambda i: len(set(P[i]) - X.keys()))
        for row in options_at[i]:
            if all(X.get(e, x) == x for e, x in row.items()):
                rec(left - {i}, X | row)

    rec(S, {})
    return table, active


def colour(path, ends, change):
    # Propagate the required change of sign across a connected component.
    todo = [next(iter(path))]
    spin = {todo[0]: 1}
    for i in todo:
        for j, e in ends[i]:
            if j not in path:
                continue
            w = spin[i] * (1 - 2 * int(e in change))
            if j not in spin:
                todo.append(j)
                spin[j] = w
            elif spin[j] != w:
                return
    if set(spin) == set(path):
        return spin


def adjacency(P, tail, head):
    return {i: [(i ^ tail[e] ^ head[e], e) for e in row] for i, row in enumerate(P)}


def solve(P, N, e, v, log):
    data = columns(P)
    if not data:
        return
    tail, head, _, _ = data
    D = adjacency(P, tail, head)
    H = {i: {j for j, _ in D[i]} for i in D}
    if any(i in H[i] or len(H[i]) != 4 for i in H):
        return
    blocks = [H[i] | {i} for i in H if all(len(H[i] & H[j]) == 2 for j in H[i])]
    if 5 * len(blocks) != len(P) or len(set().union(*blocks)) != len(P):
        return
    slot = {i: t for t, S in enumerate(blocks) for i in S}
    tmp = {}
    Q = []
    for S in blocks:
        change = colour(S, D, N)
        if not change:
            return
        tmp.update(change)
        ins = [j for i in S for j in P[i][:2] if tail[j] not in S]
        outs = [j for i in S for j in P[i][2:] if head[j] not in S]
        if len(ins) != 2 or len(outs) != 2:
            return
        Q.append(tuple(ins + outs))
    value = columns(Q)
    if not value:
        return
    a, b, _, _ = value
    G = nx.Graph(zip(a.values(), [b[j] for j in a]))
    if G.number_of_edges() != len(a) or nx.edge_connectivity(G) < 4:
        return
    M = {j for j in a if (tmp[tail[j]] != tmp[head[j]]) ^ (j in N)}
    test = tests(Q, M)
    if not test:
        return
    bit, T, count = test
    F = {j for j in a if T[0] & bit[j]}
    switch = colour(range(len(Q)), adjacency(Q, a, b), M ^ F)
    assert switch and len(F) == 4
    spin = {i: tmp[i] * switch[slot[i]] for i in D}
    assert {j for j in tail if (spin[tail[j]] != spin[head[j]]) ^ (j in N)} == F
    target = spin[tail[e]] * v % 3
    X = route(Q, F, e, target)
    for S, R in zip(blocks, Q):
        table, active = local(P, S, R)
        if len(table) != 27 or not active:
            return
        key = tuple(
            (X[j] * (-1 if p < 2 and j in F else 1)) % 3 for p, j in enumerate(R)
        )
        Z = table[key]
        if e in active and e not in R:
            assert not any(key)
            Z = {j: target * active[e] * x % 3 for j, x in active.items()}
        for j, x in Z.items():
            if j not in R:
                X[j] = x
    log.append(
        (
            "wheels",
            len(Q),
            count,
            tuple(sorted(F)),
            "marked" if e in F else "link" if e in a else "interior",
        )
    )
    Y = {j: spin[tail[j]] * t % 3 for j, t in X.items()}
    assert Y[e] == v and legal(P, N, Y)
    return Y


# Public chart normalization and lift as in d987fed17, with the
# boundary table replaced by the wheel recognition and tree solve.
def read(C, literal, log=None):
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
    if literal not in rare:
        return
    graph = f.identify(M.triples, parallel=True)
    if not graph:
        return
    sides, E = graph
    for cells in partitions(sides, E):
        num, D = frames(E, cells)
        if not num:
            continue
        rows = list(f.port_rows(E, D))
        eq, lines = f.equations(rows)
        center = f.solution(eq + lines)
        if center is None:
            continue
        P = [tuple(r) for _, r, _ in D]
        sign = defaultdict(lambda: 1)
        tail = {}
        for R, row in zip(P, rows):
            for i, (j, t) in enumerate(zip(R, row)):
                k = f.value(f.L(j + 1), t)
                sign[j] = sign[j] * k % 3
                if i >= 2:
                    tail[j] = k
        N = {j for j in sign if sign[j] == 2}
        need = [
            (j, x)
            for j in tail
            for (x, y), idx in E[j][2].items()
            if idx == rare[literal]
        ]
        if not need:
            continue
        ((e, x),) = need
        v = tail[e] * (x - f.value(f.L(e + 1), center)) % 3
        log.append(("chart", num, e, v))
        X = solve(P, N, e, v, log)
        if X is None:
            continue
        if X is False:
            return False
        answer = f.plus(
            center, f.total(*(f.L(j + 1, tail[j] * t) for j, t in X.items()))
        )
        J = f.lift(E, D, rows, answer)
        assert rare[literal] in J
        W = M.old_word(J, pay=False)
        assert W[abs(literal)] == int(literal > 0)
        assert all(any(W[abs(y)] == int(y > 0) for y in row) for row in C)
        return W
