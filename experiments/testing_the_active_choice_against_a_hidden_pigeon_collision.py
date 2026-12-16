"""A conditional obstruction from graph pigeonhole clauses.

This file tests the actual guarded printer, restrictions to the chosen
graph principle, and a public bypass. The degree bound in the growing
proof uses boundary expansion, not a claim about these small graphs.
"""

from collections import Counter
from itertools import combinations, product
from random import Random

import choosing_the_next_pair_from_unfinished_signed_clauses as path
from sifting_live_prefixes_with_products_of_unfinished_clauses import verifies
from testing_parity_equations_on_unfinished_clause_products import encode


def graph(n, seed=1870):
    """Three matchings and one extra pigeon. Distinct neighbours here."""
    rng = Random(seed)
    P = [list(range(n))]
    assert n >= 3
    for _ in range(2):
        while True:
            y = rng.sample(range(n), n)
            if all(all(y[i] != row[i] for i in range(n)) for row in P):
                break
        P.append(y)
    return list(zip(*P, strict=True)) + [(0, 1, 2)]


def base(G):
    A = (len(G) - 1) * 3 + 1
    special = (-1, -A)
    pair = []
    for j in range(len(G) - 1):
        E = [
            3 * i + a + 1
            for i, row in enumerate(G)
            for a, u in enumerate(row)
            if u == j
        ]
        pair.extend((-u, -v) for u, v in combinations(E, 2))
    C = []
    for i in range(len(G)):
        E = tuple(range(3 * i + 1, 3 * i + 4))
        C.append(E)
        pair.extend((-u, -v) for u, v in combinations(E, 2))
    assert pair.count(special) == 1
    C.extend(pair)
    assert [
        c for c in C if not verifies([c], [int(j % 3 == 0) for j in range(3 * len(G))])
    ] == [special]
    return C, special


class Guard:
    def __init__(self, G, a, b, h=1):
        r = len(a) // 2
        assert len(a) == len(b) == 2 * r and r >= 2
        self.h = h
        self.C = []
        self.bits = []
        self.pads = []

        def new(value):
            self.bits.append(int(value))
            return len(self.bits)

        x = [new(p ^ q) for p, q in zip(a, b, strict=True)]
        y = [new(q) for q in b]

        def block(value):
            return tuple(new(value if i == 0 else 0) for i in range(h))

        phi = [block(i % 3 == 0) for i in range(3 * len(G))]
        z = [block(1) for _ in range(len(y) + len(phi))]
        self.X = x
        self.Y = y
        self.z = z
        self.phi = phi
        self.H, pair = base(G)

        def emit(c):
            if len(c) == 2:
                assert h == 1
                U = block4()
                self.C.append(c + (U[0],))
            else:
                assert len(c) >= 3
                self.C.append(c)

        def block4():
            U = tuple(new(0) for _ in range(4))
            self.pads.extend(U)
            self.C.extend(encode(list(combinations(U, 3)), [0] * 4))
            return U

        def masks(B, value):
            return [
                tuple(-u if c else u for u, c in zip(B, w, strict=True))
                for w in product(range(2), repeat=h)
                if sum(w) % 2 == value
            ]

        def atom(v, t):
            return v if t else -v

        for row in self.H:
            A = [masks(phi[abs(v) - 1], int(v < 0)) for v in row]
            if row == pair:
                A.append(masks(z[0], 0))
            for p in product(*A):
                emit(sum(p, ()))
        for i, B in enumerate(z):
            Z = z[(i + 1) % len(z)]
            for M in masks(B, 1):
                for N in masks(Z, 0):
                    emit(M + N)
                # Fix extra shares at the next site on the active choice.
                for e in Z[1:]:
                    emit(M + (-e,))
                if i < len(y):
                    emit(M + (atom(y[i], b[i]),))
                    for T in encode([(x[i], y[i])], [a[i]]):
                        emit(M + T)
                else:
                    j = i - len(y)
                    for k, e in enumerate(phi[j]):
                        emit(M + (atom(e, k == 0 and j % 3 == 0),))
        self.n = len(self.bits)
        # Natural order on the relabelled input starts and ends with marks.
        self.order = x[:r] + list(range(2 * r + 1, self.n + 1)) + x[r:]
        assert verifies(self.C, self.bits)
        self.audit()

    def audit(self):
        seen = Counter(v for c in self.C for v in c)
        assert all(seen[x] and seen[-x] for x in range(1, self.n + 1))
        assert all(len(set(map(abs, c))) == len(c) for c in self.C)
        assert all(3 <= len(c) <= 3 * self.h for c in self.C)
        if self.h == 1:
            frozen = {frozenset(c) for c in self.C}
            assert len(frozen) == len(self.C)
            for c in frozen:
                assert all((c - {v}) | {-v} not in frozen for v in c)
        P = list(range(self.n + 1))

        def root(i):
            while i != P[i]:
                i = P[i]
            return i

        for c in self.C:
            for v in c[1:]:
                P[root(abs(v))] = root(abs(c[0]))
        assert len({root(i) for i in range(1, self.n + 1)}) == 1

    def renumber(self, order):
        assert sorted(order) == list(range(1, self.n + 1))
        f = dict(zip(order, range(1, self.n + 1), strict=True))
        C = [tuple((1 if v > 0 else -1) * f[abs(v)] for v in c) for c in self.C]
        return C, tuple(self.bits[v - 1] for v in order)

    def restrict(self, fixed):
        # Positive absolute names as keys. Indeterminates tagged +/- graph indices.
        S = dict(fixed)
        for v in self.pads:
            assert not S.get(v, 0)
            S[v] = 0
        for B in self.z + self.phi:
            assert any(j not in S for j in B)
            q = sum(S.get(j, 0) for j in B) % 2
            t = next(i for i in B if i not in S)
            for i in B:
                S.setdefault(i, 0)
            S[t] = q
        live = {}
        for u, B in enumerate(self.phi, 1):
            # Change one initially free position to the new bit, complemented if needed.
            t = next(i for i in B if i not in fixed)
            live[t] = -u if S[t] else u
        for v in self.X + self.Y:
            S.setdefault(v, 0)
        actual = []
        for row in self.C:
            if any(v not in live and S[v] == int(a > 0) for a in row for v in [abs(a)]):
                continue
            out = tuple(
                (1 if a > 0 else -1) * live[abs(a)] for a in row if abs(a) in live
            )
            actual.append(out)
        assert Counter(actual) == Counter(self.H)


def affine_units(rows):
    """One round on complete printed parity triples. No guessed signs."""
    forbid = {}
    for row in rows:
        if len(row) != 3 or len(set(map(abs, row))) != 3:
            continue
        v = sorted(row, key=abs)
        key = tuple(map(abs, v)), sum(u < 0 for u in v) % 2
        forbid.setdefault(key, set()).add(tuple(v))
    B = {}
    for (support, a), table in forbid.items():
        if len(table) != 4:
            continue
        v = (a ^ 1) + sum(1 << i for i in support)
        while v:
            p = v.bit_length() - 1
            if not p:
                return None
            if p not in B:
                B[p] = v
                break
            v ^= B[p]
    units = {}
    for p, v in sorted(B.items()):
        tmp = v ^ (1 << p)
        while tmp > 1:
            q = tmp.bit_length() - 1
            if q not in B:
                break
            tmp ^= B[q]
        if tmp <= 1:
            units[p] = tmp
    return units


class Trials:
    def __init__(self, n, C):
        self.n = n
        self.C = C
        self.occ = {}
        self.lit = []
        for i, c in enumerate(C):
            row = frozenset(c)
            for x in row:
                self.occ.setdefault(x, []).append(i)
            self.lit.append(row)
        self.empty = any(not c for c in self.lit)
        self.units = [next(iter(c)) for c in self.lit if len(c) == 1]
        fixed = affine_units(C)
        self.start = (
            None
            if fixed is None
            else self.push(
                [v if b else -v for v, b in fixed.items()] + self.units, frozenset()
            )
        )
        self.seeds = 0
        self.clashes = 0

    def push(self, stack, initial):
        # A residual clause is changed only by making one of its literals false.
        if self.empty:
            return None
        out = set(initial)
        while stack:
            v = stack.pop()
            if -v in out:
                return None
            if v in out:
                continue
            out.add(v)
            for j in self.occ.get(-v, ()):
                c = self.lit[j]
                if not c.isdisjoint(out):
                    continue
                cand = None
                for x in c:
                    if -x not in out:
                        if cand is not None:
                            break
                        cand = x
                else:
                    if cand is None:
                        return None
                    stack.append(cand)
        return frozenset(out)

    def all(self):
        if self.start is None:
            return
        yield self.start
        for c in self.C:
            for i in range(len(c)):
                seed = [v if j == i else -v for j, v in enumerate(c)]
                self.seeds += 1
                live = self.push(seed, self.start)
                if live is None:
                    self.clashes += 1
                else:
                    yield live

    def collect(self):
        # Retain by domain alone. When two candidates tie keep both.
        best = {}
        for w in self.all():
            key = sum(1 << abs(v) for v in w)
            if key not in best:
                if any(key & a == key for a in best):
                    continue
                best = {a: t for a, t in best.items() if a & key != a}
            best.setdefault(key, set()).add(w)
        return [w for group in best.values() for w in group]


def solve(n, C, log=None):
    A = Trials(n, C)
    winners = A.collect()
    if log is not None:
        log.append((A.seeds, A.clashes, len(winners), sorted(map(len, winners))))
    united = frozenset().union(*winners)
    if len(united) != n or any(-i in united for i in united):
        return None
    word = tuple(int(i in united) for i in range(1, n + 1))
    if not verifies(C, word):
        return None
    return None, word


def link(arms):
    """Identify the marks of a row with its two neighbours' marks."""
    r = len(arms)
    assert r
    names = {}
    values = {}
    clauses = []
    domain = []
    for j, G in enumerate(arms):

        def name(i, G=G, j=j):
            if i in G.X:
                s = G.X.index(i)
                t = len(G.X) // 2
                return ((j + s // t) % r, s % t, "port")
            return (j, i, "private")

        idx = {}
        for i, v in enumerate(G.bits, 1):
            u = names.setdefault(name(i), len(names) + 1)
            assert values.setdefault(u, v) == v
            idx[i] = u
        clauses.extend(
            tuple(idx[abs(v)] * (1 if v > 0 else -1) for v in c) for c in G.C
        )
        domain.append({idx[i] for i in idx if i not in G.pads})
    pads = {i for i in values if not any(i in d for d in domain)}
    return clauses, tuple(values.values()), [d | pads for d in domain]


def shuffle(C, w, D, rng):
    n = len(w)
    names = rng.sample(range(1, n + 1), n)
    names = [i * rng.choice([-1, 1]) for i in names]
    V = [None] * n
    for i, v in enumerate(names):
        V[abs(v) - 1] = w[i] ^ int(v < 0)
    C = [
        tuple((1 if v > 0 else -1) * names[abs(v) - 1] for v in rng.sample(c, len(c)))
        for c in C
    ]
    rng.shuffle(C)
    return C, tuple(V), [frozenset(abs(names[i - 1]) for i in B) for B in D]


def make(n, r, h, rng, w):
    b = [rng.randrange(2) for _ in w]
    a = [u ^ v for u, v in zip(w, b, strict=True)]
    return Guard(graph(n, r + 1870), a, b, h)


def checks():
    rng = Random(1870)
    for h, n in [(1, 3), (1, 9), (2, 4), (3, 5), (4, 7)]:
        G = make(n, h, h, rng, [1, 0, 1, 1])
        for _ in range(80):
            fixed = {u: rng.randrange(2) for u in G.X + G.Y}
            for B in G.z + G.phi:
                fixed.update({i: rng.randrange(2) for i in rng.sample(B, h - 1)})
            G.restrict(fixed)
        print("restrictions", h, n, G.n, len(G.C), len(G.H), 80)
    for r, h in [(2, 1), (3, 1), (7, 1), (2, 2), (4, 2), (2, 3)]:
        W = [[rng.randrange(2) for _ in range(2)] for _ in range(r)]
        A = [make(3 + i % 2, i, h, rng, W[i] + W[(i + 1) % r]) for i in range(r)]
        C, w, D = link(A)
        for j in range(2):
            C, w, D = shuffle(C, w, D, rng)
            L = Trials(len(w), C)
            winners = L.collect()
            assert len(winners) == r
            assert {frozenset(map(abs, x)) for x in winners} == set(D)
            assert max(map(len, winners)) < len(w)
            assert verifies(C, w) and solve(len(w), C) == (None, w)
        print(
            "cycle",
            r,
            h,
            len(w),
            len(C),
            L.seeds,
            L.clashes,
            len(winners),
            max(map(len, winners)),
        )
    # Negative controls include opposite units, duplicate literals and empty inputs.
    for _ in range(200):
        n = rng.randrange(0, 9)
        C = [
            tuple(
                rng.choice([-1, 1]) * rng.randint(1, n)
                for _ in range(rng.randrange(5 if n else 1))
            )
            for _ in range(rng.randrange(15))
        ]
        ans = solve(n, C)
        assert ans is None or verifies(C, ans[1])
        for s in product(range(2), repeat=n):
            if verifies(C, s):
                assert all(s[abs(v) - 1] == int(v > 0) for v in Trials(n, C).start)


def signs():
    rng = Random(181)
    for h in [1, 2]:
        for targets in [[1, 0, 1, 1], [0, 1, 0, 0]]:
            G = make(3, 0, h, rng, targets)
            C, w = G.renumber(G.order)
            active(G.n, C, w)
    W = [[1, 0], [1, 1]]
    A = [make(3, i, 1, rng, W[i] + W[(i + 1) % 2]) for i in range(2)]
    C, w, _ = shuffle(*link(A), rng)
    active(len(w), C, w)


def active(n, C, w):
    T = path.Calls(n, C)
    log = []

    def use(k, A):
        assert k == n and A == C
        return solve(k, A, log)

    u = 2
    a, F = path.decode(T.H, u, T.run(u))
    Y, ok = path.labels(a, F, T.t, use)
    assert ok and all(Y.get(i, 0) == b ^ w[0] for i, b in enumerate(w))
    x = {i: b ^ w[0] for i, b in Y.items()}
    assert verifies(T.P, x)
    assert all(abs(v) - 1 in Y for c in T.P for v in c)
    cut = path.edge(T.D, 2, Y[1])
    # Check every endpoint used by packed clauses and both adjacent buffers.
    for i, b in Y.items():
        assert all(
            (x.get(j, w[0]), x.get(k, w[0])) != (p, q)
            for j, k, p, q in [path.edge(T.D, 2 * i, b), path.edge(T.D, 2 * i + 1, b)]
        )
    if w[:2] == (1, 0):
        assert cut == (1, T.D + 1, 1, 1)
        assert path.edge(T.D, 2, 0) == (1, T.D + 1, 0, 1)
    print("signed", n, len(C), T.H, T.queries, cut, log[0], flush=True)


if __name__ == "__main__":
    checks()
    signs()
