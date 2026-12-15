"""Choose independent ternary lines inside the conservation space.

Rare input requests are checked on the original clauses. A global
inconsistency can give False. Missing independence gives None.
"""

from collections import deque
from itertools import combinations, product

from choosing_one_signed_cover_by_two_matching_parities import identify
from rainbow_matchings_in_the_compact_sat_source import RainbowSource
from transporting_ternary_colours_across_a_square_grid import search as grid_search
from transporting_ternary_colours_across_a_square_grid import slope


def plus(a, b):
    # Disjoint bit sets of positive and negative coefficients.
    x, y = a
    u, v = b
    return (
        (x & ~(u | v)) | (u & ~(x | y)) | (y & v),
        (y & ~(u | v)) | (v & ~(x | y)) | (x & u),
    )


def total(*terms):
    r = (0, 0)
    for a in terms:
        r = plus(r, a)
    return r


def L(i, a=1):
    return (int(a % 3 == 1) << i, int(a % 3 == 2) << i)


def reduce_row(basis, r):
    while x := r[0] | r[1]:
        i = x.bit_length() - 1
        if i not in basis:
            return i, r
        b = basis[i]
        r = plus(r, b if r[1] >> i else b[::-1])
    return -1, r


def add(basis, r):
    i, r = reduce_row(basis, r)
    if i >= 0:
        basis[i] = r[::-1] if r[1] >> i else r
    return i


def solution(equations):
    # Constant at bit zero. Other indices are one plus the external edge.
    B = {}
    for r in equations:
        if add(B, r) == 0:
            return None
    x, y = 1, 0
    for i, (p, q) in sorted(B.items()):
        z = (
            (p & y).bit_count()
            + (q & x).bit_count()
            - (q & y).bit_count()
            - (p & x).bit_count()
        ) % 3
        x |= int(z == 1) << i
        y |= int(z == 2) << i
    return x, y


def value(r, a):
    x, y = r
    p, q = a
    return (
        (p & x).bit_count()
        + (q & y).bit_count()
        - (p & y).bit_count()
        - (q & x).bit_count()
    ) % 3


def choose(base, lines):
    # Mod out linear conservation, retaining option labels as coordinates.
    m = len(lines)

    def coded(r, k=None):
        return tuple(
            ((v >> 1) << m) | (int(k is not None and j == 0) << (k or 0))
            for j, v in enumerate(r)
        )

    def insert(B, k):
        i, r = reduce_row(B, coded(lines[k], k))
        if i < m:
            return False
        B[i] = r[::-1] if r[1] >> i else r
        return True

    B = {}
    for r in base:
        add(B, coded(r))
    I, lengths = set(), []
    start = B.copy()
    for k in range(m):
        if k ^ 1 not in I and insert(B, k):
            I.add(k)
    lengths.append(len(I))
    while len(I) < m // 2:
        B = start.copy()
        for k in sorted(I):
            if not insert(B, k):
                raise AssertionError("dependent exchange path")
        prev = {k: None for k in range(m) if k not in I and k ^ 1 not in I}
        Q = deque(prev)
        while Q:
            j = Q.popleft()
            if j in I:
                neighbors = [j ^ 1]
            else:
                pivot, r = reduce_row(B, coded(lines[j]))
                if pivot >= m:
                    n = 0
                    while j is not None:
                        I.symmetric_difference_update([j])
                        j = prev[j]
                        n += 1
                    lengths.append(n)
                    break
                mask = r[0] | r[1]
                neighbors = [k for k in sorted(I) if (mask >> k) & 1]
            for k in neighbors:
                if k not in prev:
                    prev[k] = j
                    Q.append(k)
        else:
            break
    return sorted(I), lengths


def permutations():
    # Port order is x,y incoming and z,t outgoing.
    states = {}
    for a, b, c, d in product(range(3), repeat=4):
        pairs = [((a + 1) % 3, c), (b, d), (a, b), (c, d)]
        if any(x == y for x, y in pairs):
            continue
        key = tuple(3 - u - v for u, v in pairs)
        assert key not in states
        states[key] = (a, b, c, d)
    assert len(states) == 15
    for x, y, z, t in product(range(3), repeat=4):
        assert ((x, y, z, t) in states) == (
            (z + t - x - y) % 3 == 1 and ((y - x) % 3 == 1 or (z - t) % 3 == 1)
        )
    return states


STATES = permutations()


def compose(p, q):
    return tuple(p[i] for i in q)


def inv(p):
    return tuple(p.index(i) for i in range(3))


def perm(E, e):
    p = dict(E[e][2].keys())
    return tuple(p[i] for i in range(3))


def normalize(E, edges):
    a, b, c, d = [perm(E, e) for e in edges]
    right1 = inv(b)
    left1 = compose(right1, d)
    right0 = compose(left1, inv(c))
    S = compose(right0, a)
    if any(t == i for i, t in enumerate(S)):
        return None
    K = tuple(S[0] * i % 3 for i in range(3))
    return tuple(compose(K, h) for h in (right0, right1, (0, 1, 2), left1))


def squares(sides, E):
    # Parallel occurrences are distinguished even when the macro arcs repeat.
    V = [set() for _ in sides]
    N = [set() for _ in sides]
    A = {}
    for e, (u, v, _) in enumerate(E):
        N[u].add(v)
        N[v].add(u)
        V[u].add(e)
        V[v].add(e)
        A.setdefault((u, v), []).append(e)
    data = []
    used = set()
    for u, side in enumerate(sides):
        if side:
            continue
        for a, b in combinations(sorted(N[u]), 2):
            for v in sorted(N[a] & N[b]):
                if v <= u:
                    continue
                for edges in product(A[u, a], A[u, b], A[v, a], A[v, b]):
                    frames = normalize(E, edges)
                    if frames is None:
                        continue
                    if used.intersection((u, v, a, b)):
                        return None
                    used.update((u, v, a, b))
                    ports = tuple(next(iter(V[t] - set(edges))) for t in (a, b, u, v))
                    data.append((edges, ports, frames))
    return data if len(used) == len(sides) else None


def port_rows(E, data):
    for edges, ports, frames in data:

        def form(e, h):
            return plus(L(e + 1, h[1] - h[0]), L(0, h[0]))

        yield tuple(
            form(e, compose(h, perm(E, e)) if j < 2 else h)
            for j, (e, h) in enumerate(zip(ports, frames))
        )


def lift(E, data, rows, sol):
    J = set()
    for (inside, ports, frames), terms in zip(data, rows):
        key = tuple(value(r, sol) for r in terms)
        old = STATES[key]
        for j, e in enumerate(inside):
            x = frames[2 + j // 2].index(old[j])
            J.add(E[e][2][x, perm(E, e)[x]])
        for e in ports[2:]:
            x = value(L(e + 1), sol)
            J.add(E[e][2][x, perm(E, e)[x]])
    assert len(J) == len(E)
    return J


def equations(rows):
    C, lines = [], []
    for x, y, z, t in rows:
        C.append(total(z, t, x[::-1], y[::-1], L(0, -1)))
        lines.extend((total(y, x[::-1], L(0, -1)), total(z, t[::-1], L(0, -1))))
    return C, lines


def translate(E, J, request):
    if request is None or request in J:
        return J
    Q, direction = [0], {0: 1}
    adj = {}
    for e, (u, v, p) in enumerate(E):
        a = perm(E, e)
        sign = (a[1] - a[0]) % 3
        adj.setdefault(u, []).append((v, sign))
        adj.setdefault(v, []).append((u, sign))
        if request in p.values():
            start = u
            dx = next(x for (x, y), j in p.items() if j == request) - next(
                x for (x, y), j in p.items() if j in J
            )
    for u in Q:
        for v, sign in adj[u]:
            c = direction[u] * sign % 3
            if v in direction:
                if direction[v] != c:
                    return None
            else:
                direction[v] = c
                Q.append(v)
    k = dx * direction[start]
    return {
        p[(x + k * direction[u]) % 3, (y + k * direction[v]) % 3]
        for u, v, p in E
        for (x, y), j in p.items()
        if j in J
    }


def complete(E, data, request, log):
    rows = list(port_rows(E, data))
    C, lines = equations(rows)
    trials = [C]
    if request is not None:
        for _, ports, _ in data:
            for e in ports[2:]:
                for (x, y), j in E[e][2].items():
                    if j == request:
                        trials.insert(0, C + [plus(L(e + 1), L(0, -x))])
    for base in trials:
        I, steps = choose(base, lines)
        log.append(("rank", len(I), steps))
        if len(I) < len(data):
            continue
        s = solution(base + [lines[k] for k in I])
        if s is None:
            continue
        J = lift(E, data, rows, s)
        return translate(E, J, request)
    return None


def search(T, request, log, *, circuit=True):
    graph = identify(T, parallel=True)
    if graph is None:
        return None
    sides, E = graph
    d = slope(sides, E, request)
    log.append(("slope", d))
    if d is False:
        return False
    data = squares(sides, E)
    if data is None:
        return None
    J = complete(E, data, request, log)
    if J is None and circuit:
        return grid_search(T, request, log)
    return J


def read(C, literal=None, log=None, *, circuit=True):
    try:
        M = RainbowSource(C)
    except ValueError:
        return None
    rare = {}
    for i, (core, (bit, mask)) in enumerate(zip(M.source.cores, M.local)):
        j = bit.bit_length() - 1
        rare[core.sites[j] * (-1 if mask & bit else 1)] = i
    if literal is not None and literal not in rare:
        return None
    J = search(
        M.triples, rare.get(literal), log if log is not None else [], circuit=circuit
    )
    if not J:
        return J
    W = M.old_word(J, pay=False)
    assert literal is None or W[abs(literal)] == int(literal > 0)
    assert all(any(W[abs(x)] == int(x > 0) for x in row) for row in C)
    return W
