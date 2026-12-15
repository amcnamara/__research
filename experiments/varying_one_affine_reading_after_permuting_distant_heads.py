"""Vary one linear reading on stretches with distant permuted heads.

Each returned triple is a complete affine line of legal tail assignments.
The lines can have different origins. The graph and offsets are recovered
by the public rejoining reader before it calls solve.
"""

from reading_a_ternary_arc_without_a_common_centre import legal
from spanning_positive_tours_after_permuting_separated_heads import chart


def shifts(delta, H):
    S, _, m, U, *_ = H
    for j, d in enumerate(m):
        # Vertex i has T=t+C[i]. The jump to the left uses A[i],
        # the jump to the right D[i]. C[d+1] also charges the seam.
        C = [0, 0]
        A = [0]
        start = S[j - 1] + 1
        for i in range(1, d + 1):
            a = delta[U[(start + i) % len(U)][0]]
            b = delta[U[(start + i - 1) % len(U)][1]]
            A.append((C[i] + a - b) % 3)
            C.append((C[i] + a + b) % 3)
        D = C[1 : d + 1]
        need = [(D[i] + A[i + 1]) % 3 for i in range(d)]
        pair = None
        first = {}
        for i, w in enumerate(need):
            h = first.setdefault(w, i)
            if h + 1 < i:
                pair = (w, h, i)
                break
        yield C, A, D, pair


def tree(V, initial=()):
    """Extend a specified forest and return a rooted spanning tree."""
    parent = list(range(1 + max(V)))
    adj = [[] for _ in parent]

    def root(x):
        while parent[x] != x:
            x = parent[x]
        return x

    for j in (*initial, *range(len(V))):
        x, y = V[j - 1], V[j]
        a, b = root(x), root(y)
        if a != b:
            parent[a] = b
            adj[x].append((y, j))
            adj[y].append((x, j))
    walk = [0]
    seen = {0}
    T = []
    for x in walk:
        for y, j in adj[x]:
            if y not in seen:
                seen.add(y)
                walk.append(y)
                T.append((x, y, j))
    assert len(seen) == len(adj)
    return T


def sides(Q, T, free):
    """Cover every join between unrestricted paths without using free."""
    F = [(i + 1) % len(Q) for i in Q]
    U = {j for x, y, j in T} | {free}
    # By default assign a join to its predecessor. Reverse this convention
    # along the run just after free. There is no full F-orbit inside U.
    side = {j: 1 for j in U if j != free}
    i = F[free]
    while i in U:
        assert i != free and side[i] == 1
        side[i] = -1
        i = F[i]
    return side


def state(H, data, T, free, side, x):
    """Set a chord flux or change one tree potential. Both operations are affine."""
    S, Q, m, _, V, R, _ = H
    k = len(S)
    F = [(j + 1) % k for j in Q]
    # outflow minus inflow at a quotient vertex equals its incoming charge.
    t = [None] * k
    bal = [0] * len(R)
    edges = {j for a, b, j in T}
    for j in range(k):
        bal[V[j]] += data[j][0][-1]
        if j not in edges:
            t[j] = x if j == free else data[j][3][0]
            bal[V[j - 1]] -= t[j]
            bal[V[j]] += t[j]
    for a, b, j in reversed(T):
        t[j] = (bal[b] if b == V[j - 1] else -bal[b]) % 3
        bal[a] += bal[b]
    assert bal[0] % 3 == 0

    u = [None] * k
    for root in R:
        i = root
        u[i] = 0
        while True:
            v = (u[i] + t[F[i]] - t[i] - data[i][0][-1]) % 3
            i = Q[i]
            if i == root:
                assert v == 0
                break
            u[i] = v
    # Meet a designated endpoint by propagating all the way from the other.
    # In the tree-only case leave the free edge's potential difference open.
    p = [0] * len(R)
    for a, b, j in T:
        if j == free:
            p[b] = p[a] + x
            continue
        _, A, D, _ = data[j]
        ramp = m[j] * t[j] + sum(A) if side[j] == 1 else -m[j] * t[j] - sum(D)
        diff = ramp + u[j - 1] - u[j]
        p[b] = (p[a] + (diff if b == V[j] else -diff)) % 3
    return t, [(v + p[V[i]]) % 3 for i, v in enumerate(u)]


def fill(H, data, side, free, t, u, split=0, pulse=None):
    S, _, m, U, *_ = H
    X = {}
    for j, d in enumerate(m):
        C, A, D, pair = data[j]
        f = t[j]
        B = [u[j - 1]] + [None] * (d - 1) + [u[j]]
        left, right = -1, d
        if j == free:
            lo = hi = split
            if pulse is not None:
                i, x = pulse
                lo, hi = i - 1, i + 1
                B[i], B[i + 1] = x, (x + f + A[i + 1]) % 3
                assert (B[i] - B[i + 1] - f - D[i]) % 3 == 0
        elif j in side:
            lo = hi = d - 1 if side[j] == 1 else 0
        else:
            # Start independently from both boundary readings. The two
            # nonadjacent agreeing jumps let the runs turn toward each end.
            w, left, right = pair
            assert w == f and left + 1 < right
            lo = hi = left + 1
        for i in range(1, lo + 1):
            B[i] = (B[i - 1] + (-f - D[i - 1] if i <= left else f + A[i])) % 3
        for i in range(d - 1, hi, -1):
            B[i] = (B[i + 1] + (-f - A[i + 1] if i > right else f + D[i])) % 3
        for i in range(1, d + 1):
            a, b = U[(S[j - 1] + 1 + i) % len(U)]
            X[a] = (f + C[i] - B[i] - B[i - 1]) % 3
            X[b] = B[i]
    return X


def generate(H, data):
    S, Q, m, _, V, _, circuits = H
    T = tree(V)
    for a, b, free in T:
        side = sides(Q, T, free)
        yield [
            fill(H, data, side, free, *state(H, data, T, free, side, x))
            for x in range(3)
        ]
    done = set()
    for support in circuits:
        active = {j for j, w in enumerate(support) if w}
        for free in sorted(active - done) or [min(active)]:
            T = tree(V, sorted(active - {free}))
            assert (active - {free}) <= {j for a, b, j in T} and free not in {
                j for a, b, j in T
            }
            side = sides(Q, T, free)
            vals = [state(H, data, T, free, side, x) for x in range(3)]
            for r in range(1 if free in done else 3):
                yield [fill(H, data, side, free, *v, split=r) for v in vals]
            if free not in done:
                done.add(free)
                _, A, D, _ = data[free]
                for i in range(1, m[free] - 1):
                    v = vals[(D[i] + A[i + 1]) % 3]
                    yield [
                        fill(H, data, side, free, *v, pulse=(i, x)) for x in range(3)
                    ]
    assert len(done) == len(S)


def lines(P, delta, H, data):
    for i, triple in enumerate(generate(H, data)):
        assert all(legal(P, delta, X) for X in triple)
        if not i:
            yield [{e: (v + x) % 3 for e, v in triple[0].items()} for x in range(3)]
        yield triple


def acquire(P, delta):
    for rev in (False, True):
        B = [(c, d, a, b) for a, b, c, d in P] if rev else P
        H = chart(B)
        if H is None:
            continue
        z = {e: -v % 3 for e, v in delta.items()} if rev else delta
        data = list(shifts(z, H))
        if all(r[-1] for r in data):
            return B, z, H, data, rev


def measurement(P, delta, coeff, target, log):
    if sum(delta.values()) % 3:
        return False
    got = acquire(P, delta)
    if got is None:
        return
    B, d, H, data, rev = got
    w = list(coeff)
    v = (target + (sum(c * delta[e] for e, c in w) if rev else 0)) % 3
    fixed = None
    for i, line in enumerate(lines(B, d, H, data)):
        a = [sum(c * X[e] for e, c in w) % 3 for X in line]
        if a[0] != a[1]:
            assert len(set(a)) == 3
            log.append(("lines", len(P), len(H[0]), rev, i, tuple(a)))
            Y = line[a.index(v)]
            break
        if not i:
            fixed = line[0], a[0]
    else:
        Y, only = fixed
        if v != only:
            return False
        log.append(("fixed", len(P), len(H[0]), rev, only))
    X = {e: (b - delta[e]) % 3 for e, b in Y.items()} if rev else Y
    assert legal(P, delta, X) and (sum(c * X[e] for e, c in w) - target) % 3 == 0
    return X


def solve(P, delta, e, g, h, t, log):
    return measurement(P, delta, [(j, 1) for j in (e, g, h)], t, log)
