"""One linear measurement on a ternary tour with separated changes of head.

Inputs are cells (in0,in1,out0,out1), with wire names in any order.
A declined chart, including an isolated circuit in the quotient, gives None.
"""

from reading_a_ternary_arc_when_two_negative_links_cancel import normalize
from reading_a_ternary_arc_when_two_negative_links_cancel import read as acquire
from separating_ternary_arcs_by_the_parity_of_crossing_chords import tour
from testing_two_first_visits_on_a_single_tour import simple


def shapes(P):
    T = tour(P)
    if not T or not simple(P):
        return
    n = len(P)
    W, E = T
    # Even visits are the outgoing pairs, odd visits the intervening heads.
    for step in (1, -1):
        inv = {W[2 * i * step]: i for i in range(n)}
        p = [inv[W[((2 * i + 1) * step) % (2 * n)]] for i in range(n)]
        S = [i for i in range(n) if p[i] != (i + 2) % n]
        if not S:
            continue
        lengths = [(i - S[j - 1]) % n for j, i in enumerate(S)]
        if min(lengths) < 3:
            continue
        index = {i: j for j, i in enumerate(S)}
        Q = [index[(p[i] - 2) % n] for i in S]
        # b_i leads forward to odd visit i, a_i backward to i-1.
        U = [
            (
                E[(2 * i * step - (step == 1)) % (2 * n)],
                E[(2 * i * step - (step == -1)) % (2 * n)],
            )
            for i in range(n)
        ]
        yield S, Q, lengths, U


def orbits(Q):
    k = len(Q)
    V = [-1] * k
    roots = []
    for i in range(k):
        if V[i] < 0:
            j = i
            while V[j] < 0:
                V[j] = len(roots)
                j = Q[j]
            roots.append(i)
    return V, roots


def circuits(Q, V):
    """A generating set of simple circulations, none a full F-orbit."""
    k = len(V)
    tree = [[] for _ in range(max(V) + 1)]
    basis = []
    for j, y in enumerate(V):
        x = V[j - 1]
        walk = [y]
        seen = {y: None}
        for a in walk:
            for b, e, w in tree[a]:
                if b not in seen:
                    seen[b] = (a, e, w)
                    walk.append(b)
        if x not in seen:
            tree[x].append((y, j, 1))
            tree[y].append((x, j, 2))
        else:
            z = [0] * k
            z[j] = 1
            while x != y:
                x, e, w = seen[x]
                z[e] = w
            basis.append(z)

    F = [(i + 1) % k for i in Q]

    def special(t):
        return all(not w or t[F[i]] for i, w in enumerate(t))

    out = []
    for t in basis:
        if not special(t):
            out.append(t)
            continue
        # The shared part of the two tree paths is itself a path.
        for s in basis:
            if s is t:
                continue
            a = next((x * y for x, y in zip(t, s) if x and y), None)
            if a is not None:
                z = [(x - a * y) % 3 for x, y in zip(t, s)]
                assert not special(s) and not special(z)
                out.append(z)
                break
        else:
            return
    return out


def chart(P):
    for S, Q, m, U in shapes(P):
        V, R = orbits(Q)
        C = circuits(Q, V)
        if C is not None:
            return S, Q, m, U, V, R, C


def seam(Q, V, R, m, t, free):
    """Cover the joins in each active run, leaving 'free' unconstrained."""
    k = len(Q)
    F = [(j + 1) % k for j in Q]
    offset = [None] * k
    for a in R:
        i = a
        offset[a] = 0
        while True:
            z = (offset[i] + t[F[i]] - t[i]) % 3
            i = Q[i]
            if i == a:
                assert z == 0
                break
            offset[i] = z
    left = set()
    i = free
    while t[F[i]]:
        i = F[i]
        left.add(i)
    side = [0] * k
    adj = [[] for _ in R]
    for i, w in enumerate(t):
        if w and t[F[i]]:
            if F[i] in left:
                side[F[i]] = -1
            else:
                side[i] = 1
    assert not side[free]
    for i, s in enumerate(side):
        if s:
            x, y = V[i - 1], V[i]
            z = (s * m[i] * t[i] + offset[i - 1] - offset[i]) % 3
            adj[x].append((y, z))
            adj[y].append((x, -z))
    levels = {}
    for i in range(len(R)):
        if i not in levels:
            levels[i] = 0
            queue = [i]
            for x in queue:
                for y, z in adj[x]:
                    a = (levels[x] + z) % 3
                    if y in levels:
                        assert a == levels[y]
                    else:
                        levels[y] = a
                        queue.append(y)
    u = [(offset[j] + levels[V[j]]) % 3 for j in range(k)]
    return u, side


def basis(P, H):
    """Generate n+O(k) explicit words spanning every conserved assignment."""
    S, Q, m, U, V, R, C = H
    k = len(S)
    n = len(U)

    def word(t, u, side=None, free=None, split=None, pulse=None):
        X = {}
        for j, d in enumerate(m):
            # Internal positions 1,...,d-1. A split assigns a left and right run.
            at = S[j - 1] + 1
            r = 1 if not t[j] else (d - 1 if side[j] == 1 else 0)
            if j == free:
                r = split
            b = u[j - 1]
            for i in range(1, d + 1):
                a, q = U[(at + i) % n]
                c = (u[j - 1] + i * t[j] if i <= r else u[j] + (d - i) * t[j]) % 3
                if pulse and j == pulse[0] and i in (pulse[1], pulse[1] + 1):
                    c = 1
                X[a] = (t[j] - b - c) % 3
                X[q] = b = c
        assert len(X) == 2 * n
        assert all(
            (X[a] + X[b] - X[c] - X[d]) % 3 == 0 and (X[a] == X[b] or X[c] == X[d])
            for a, b, c, d in P
        )
        return X

    zero = [0] * k
    for i in range(len(R)):
        yield word(zero, [int(x == i) for x in V])
    for j, d in enumerate(m):
        for i in range(1, d - 1):
            yield word(zero, zero, pulse=(j, i))

    done = set()
    for t in C:
        extra = [j for j, w in enumerate(t) if w and j not in done]
        if not extra:
            i = next(i for i, w in enumerate(t) if w)
            yield word(t, *seam(Q, V, R, m, t, i))
        for j in extra:
            done.add(j)
            u, side = seam(Q, V, R, m, t, j)
            r = next(i for i in (1, 2) if (u[j - 1] - u[j] + (2 * i - m[j]) * t[j]) % 3)
            yield word(t, u, side, j, r)
            yield word(t, u, side, j, r - 1)
    assert done == set(range(k))


def measurement(P, coeff, target, log=None):
    H = chart(P)
    if H is None:
        return
    if not target % 3:
        return {j: 0 for r in P for j in r[2:]}
    w = list(coeff)
    for i, X in enumerate(basis(P, H)):
        s = sum(X[j] * q for j, q in w) % 3
        if s:
            if log is not None:
                log.append(("stretch", len(P), len(H[0]), len(H[5]), i))
            return {j: x * s * target % 3 for j, x in X.items()}
    return False


def solve(P, e, g, h, v, log):
    X = measurement(P, [(i, 1) for i in (e, g, h)], v, log)
    if X:
        return normalize(X, e, g, h, v)
    return X


def read(C, literal, log=None):
    return acquire(C, literal, log, backend=solve)


def compatible(P, H, e, g, h, k, v, log):
    """Use at most two basis words on a common choice of equality per cell."""
    previous = []
    for i, X in enumerate(basis(P, H)):
        p = (X[g] + X[h] + X[k]) % 3
        q = (X[e] - X[k]) % 3
        if not p and not q:
            continue
        if not p:
            log.append(("one", len(P), i))
            return {j: ((x - X[k]) * q * v) % 3 for j, x in X.items()}
        # Scale to p=1. A compatible pair with different q can cancel p.
        q = q * p % 3
        A = sum(1 << l for l, (a, b, c, d) in enumerate(P) if X[a] != X[b])
        B = sum(1 << l for l, (a, b, c, d) in enumerate(P) if X[c] != X[d])
        for t, r, L, R, Y in previous:
            if q == r or A & R or B & L:
                continue
            log.append(("pair", len(P), t, i))
            return {
                j: ((p * (x - X[k]) - Y[j] + Y[k]) * (q - r) * v) % 3
                for j, x in X.items()
            }
        previous.append((i, q, A, B, {j: x * p % 3 for j, x in X.items()}))


def three_tail(P, N, e, v, log):
    """Callback on the switched drawing. A failure to find a word declines."""
    for k in N:
        if k == e and v:
            continue
        g, h = sorted(set(N) - {k})
        swap = {g: h, h: g}
        R = [(swap.get(a, a), swap.get(b, b), c, d) for a, b, c, d in P]
        H = chart(R)
        if H is None:
            continue
        X = compatible(R, H, e, g, h, k, v, log)
        if X:
            assert X[k] == 0 and X[e] == v and (X[g] + X[h]) % 3 == 0
            return X
