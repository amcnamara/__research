"""One exterior reading and the possibility of pairing four reversals.

False certifies no matching word on a recognized chart, None declines.
In the log, forced=True means every solution defeats every minimum pairing.
All links are indexed occurrences. The solver can contract balanced sides of
two-edge cuts not containing the requested link in their interior.
"""

from collections import defaultdict
from itertools import combinations

import finding_a_cover_by_one_ternary_equation_per_square as f
from reading_overlapping_squares_of_a_ternary_transport import frames, partitions
from reading_three_unavoidable_reversals_on_a_ternary_chart import legal, options


def columns(P):
    tail = {j: i for i, R in enumerate(P) for j in R[2:]}
    head = {j: i for i, R in enumerate(P) for j in R[:2]}
    assert tail.keys() == head.keys() and len(tail) == 2 * len(P)
    parent = {0: None}
    order = [0]
    for u in order:
        for j in P[u]:
            v = u ^ tail[j] ^ head[j]
            if v not in parent:
                parent[v] = j
                order.append(v)
    if len(order) < len(P):
        return
    tree = set(parent.values())
    bit = {j: 1 << i for i, j in enumerate(tail)}
    col = {j: 0 if j in tree else bit[j] for j in tail}
    for u in order[:0:-1]:
        a = parent[u]
        for j in P[u]:
            if j != a:
                col[a] ^= col[j]
    return tail, head, col, bit


def retain(A, u, label):
    original = u
    while u:
        i = u.bit_length()
        if i not in A:
            A[i] = (u, original, label)
            return
        u ^= A[i][0]


def tests(P, N):
    """All minimum quadruple parity tests by two-pair joins.

    Each returned mask is itself a minimum quadruple. At most m retained.
    """
    data = columns(P)
    if data is None:
        return
    _, _, col, bit = data
    s = 0
    for j in N:
        s ^= col[j]
    single = set(col.values()) | {0}
    if s in single:
        return
    pairs = defaultdict(list)
    for a, b in combinations(col, 2):
        h = col[a] ^ col[b]
        if s ^ h in single:
            return
        pairs[h].append(bit[a] | bit[b])
    A = {}
    count = 0
    for h, L in pairs.items():
        M = pairs.get(h ^ s)
        if M is None or h > (h ^ s):
            continue
        count += len(L) * len(M)
        for a in L:
            retain(A, a | M[0], None)
        for b in M[1:]:
            retain(A, L[0] | b, None)
    if not count:
        return
    # Every quartet has exactly three partitions into two pairs.
    assert count % 3 == 0
    return bit, [u for _, u, _ in A.values()], count // 3


def reduce_one(P, N, e):
    """Output a smaller chart and a list of constant lifts at one virtual edge."""
    data = columns(P)
    if data is None:
        return
    tail, head, col, _ = data
    groups = defaultdict(list)
    for j, h in col.items():
        groups[h].append(j)
    for G in groups.values():
        for a, b in combinations(G, 2):
            for g, h in ((a, b), (b, a)):
                # g enters this side, h leaves it.
                origin = head[g]
                scale = {origin: 1}
                walk = [origin]
                ok = True
                for i in walk:
                    for j in P[i]:
                        if j in (g, h):
                            continue
                        v = i ^ tail[j] ^ head[j]
                        t = scale[i] * (2 if j in N else 1) % 3
                        if v in scale:
                            if scale[v] != t:
                                ok = False
                                break
                        else:
                            scale[v] = t
                            walk.append(v)
                    if not ok:
                        break
                if not ok or tail[e] in scale and e != h:
                    continue
                assert (
                    tail[g] not in scale and tail[h] in scale and head[h] not in scale
                )
                grow = {
                    j: scale[i] * (2 if g in N else 1) % 3
                    for i in walk
                    for j in P[i][2:]
                }
                Q = [
                    tuple(g if j == h else j for j in R)
                    for i, R in enumerate(P)
                    if i not in scale
                ]
                M = N - grow.keys() - {g}
                if (2 if h in N else 1) * grow[h] % 3 == 2:
                    M.add(g)
                return Q, M, g, grow


def spanning(P, N, e, v, bit, cap):
    """One support basis of actual partial words per boundary assignment."""
    todo = list(range(len(P)))
    boundary = set()
    one = 1 << len(bit)
    table = {(): {1: (one, one, {})}}
    width = peak = 0
    while todo:

        def change(i, boundary=boundary):
            B = boundary.copy()
            for j in P[i]:
                B.symmetric_difference_update((j,))
            return B

        i = min(todo, key=lambda i: (len(change(i)), e not in P[i], i))
        todo.remove(i)
        R = P[i]
        B = change(i)
        if len(B) > cap:
            return
        before, after = sorted(boundary), sorted(B)
        tmp = defaultdict(dict)
        for Y in options(R, N):
            if e in Y and Y[e] != v:
                continue
            added = sum(bit[j] for j in R[2:] if Y[j])
            for key, items in table.items():
                X = dict(zip(before, key))
                if any(j in X and t != X[j] for j, t in Y.items()):
                    continue
                K = tuple(Y[j] if j in Y else X[j] for j in after)
                for _, a, W in items.values():
                    retain(tmp[K], a | added, W | Y)
        table = tmp
        boundary = B
        peak = max(peak, sum(len(q) for q in tmp.values()))
        width = max(width, len(B))
    assert not boundary
    return [(a ^ one, W) for _, a, W in table.get((), {}).values()], width, peak


def tails(P, N, frame, X):
    """Switch the actual word, retaining original occurrence names."""
    tail, head, _, _ = columns(P)
    order = [0]
    signs = {0: 1}
    change = N.symmetric_difference(frame)
    for i in order:
        for j in P[i]:
            k = i ^ tail[j] ^ head[j]
            a = signs[i] * (2 if j in change else 1) % 3
            if k in signs:
                assert signs[k] == a
            else:
                signs[k] = a
                order.append(k)
    Y = {j: signs[tail[j]] * x % 3 for j, x in X.items()}
    assert legal(P, frame, Y)
    return tuple(Y[j] for j in frame)


def solve(P, N, e, v, log, cap=10, contract=True):
    N = set(N)
    P0, N0, e0, v0 = P, N, e, v
    history = []
    while contract:
        R = reduce_one(P, N, e)
        if not R:
            break
        P, N, g, grow = R
        if e in grow:
            e, v = g, grow[e] * v % 3
        history.append((g, grow))
    probe = tests(P, N)
    if not probe:
        return
    bit, T, count = probe
    log.append(("sizes", len(P0), len(P), count, len(T)))
    result = spanning(P, N, e, v, bit, cap)
    if result is None:
        return
    choices, width, peak = result
    log.append(("basis", width, peak, len(choices)))
    if not choices:
        return False
    X = choices[0][1]
    which = T[0]
    forced = True
    for m, Y in choices:
        witness = next((j for j in T if (m & j).bit_count() % 2 == 0), None)
        if witness is not None:
            X = Y
            which = witness
            forced = False
            break
    X = X.copy()
    for g, grow in reversed(history):
        X.update({j: X[g] * t % 3 for j, t in grow.items()})
    assert X[e0] == v0 and legal(P0, N0, X)
    frame = tuple(sorted(j for j in bit if bit[j] & which))
    vals = tails(P0, N0, frame, X)
    assert len(vals) == 4 and sum(vals) % 3 == 0 and (vals.count(0) == 1) == forced
    log.append(("representative", frame, vals))
    log.append(("forced", forced))
    return X


def read(C, literal, log=None, cap=10, contract=True):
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
        X = solve(P, N, e, v, log, cap, contract)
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
