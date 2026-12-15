"""A section onto ALL signed words for each compatible matrix assignment.

Rows have at most four active rails. The choices are the full sequences
of flags (at most four rises), local realizations, and private core words.
One bit reads at most one row of active rails and one further rail.
"""

from collections import defaultdict
from functools import cache
from itertools import product

from answering_small_public_views_of_the_matching_program import Scopes, independent
from finding_a_cover_by_one_ternary_equation_per_square import STATES
from keeping_one_unseen_release_in_the_ternary_strip import identify
from lifting_arbitrary_partial_words_on_a_programmed_strip import Restrictions
from programming_a_single_ternary_strip_by_matching_requests import prescribe, values
from recovering_the_clause_matrix_of_a_single_ternary_strip import recover
from releasing_one_vertex_of_a_programmed_matching import valid
from retaining_a_matching_of_requested_ternary_colours import step
from routing_low_degree_queries_to_active_ternary_sites import (
    ImpossibleTrace,
    blocks,
    cost,
)


def layout(P):
    """Start, length, entry type, rail, row. Separate every padding column."""
    k = P.shape[0]
    start = 0

    def gaps(a, b):
        if a < b:
            assert b - a >= 4
            yield a, 4, "A", -1, -1
            for i in range(a + 4, b):
                yield i, 1, "A", -1, -1

    for i in range(len(P.signs)):
        v = 3 * i * k
        pieces = [(v + k + 4, 1, "up", -1, i), (v + k + 5 + 18 * P.B, 1, "down", -1, i)]
        for j in range(P.B):
            a = v + 5 + 18 * j
            pieces.extend(
                (
                    (a, 3, "A", -1, i),
                    (a + 8, 4, "A", j, i),
                    (a + k, 18, "E", j, i),
                    (a + 2 * k + 6, 4, "A", j, i),
                )
            )
        for a, m, g, j, r in sorted(pieces):
            yield from gaps(start, a)
            yield a, m, g, j, r
            start = a + m
    yield from gaps(start, len(P.shape[2]))


def local_words(R, fixed):
    """All private choices of one given edge colour, in received polarity."""
    P = R.program
    owners = {}
    for e, occ in enumerate(P.options):
        for j in occ:
            for v in P.M.source.cores[j].sites:
                owners[v] = e
    local = defaultdict(list)
    for r in P.C:
        i = owners[abs(r[0])]
        if all(owners[abs(j)] == i for j in r):
            local[i].append(r)
    slots = {R.names[j]: v for j, v in fixed.items() if j in R.names}

    @cache
    def all_words(e, c):
        choices = []
        for t, j in enumerate(P.options[e]):
            rare, mask = P.M.local[j]
            choices.append(
                [
                    (a ^ mask)
                    for a in range(8)
                    if (a == rare if t == c else not a & rare)
                ]
            )
        assert len(local[e]) == 13
        out = []
        for w in product(*choices):
            y = {
                v: (bits >> r) & 1
                for j, bits in zip(P.options[e], w, strict=True)
                for r, v in enumerate(P.M.source.cores[j].sites)
            }
            if valid(y, local[e]) and all(slots.get(j, b) == b for j, b in y.items()):
                out.append(y)
        return out

    return owners, all_words


@cache
def paths(facts, before, after):
    data = [(before, ())]
    for u, v, d, p, q in facts:
        T = step(u, v, d, p, q)
        data = [(n, h + ((s, n, b),)) for s, h in data for n, b in T[s]]
    return tuple(h for s, h in data if s == after)


class Strip:
    def __init__(self, R, fixed):
        self.Q = Restrictions(R, fixed)
        P = self.P = R.program
        k, U, V, Q, _d, gates = P.shape
        self.link, self.local = local_words(R, fixed)
        self.X = [
            prescribe(gates, Q, P.signs, P.rows) | values(gates, [b] * P.B)
            for b in (0, 1)
        ]
        n = len(U)
        self.pieces = list(layout(P))
        self.place = {e: a for a, m, *_ in self.pieces for e in range(a, a + m)}
        self.by = {a: (m, g, j, i) for a, m, g, j, i in self.pieces}
        self.edge = {}
        for a, v in enumerate(V):
            for u in (v, (v + k) % n):
                for e in list(U[u]) + [2 * n + 4 * u + j for j in range(4)]:
                    self.edge[e] = (self.place[a], a)
        self.hit = {self.edge[e][0] for e in self.Q.allowed}
        self.needed = defaultdict(set)
        for a in self.hit:
            _, g, j, i = self.by[a]
            if g == "E":
                self.needed[i].add(j)
        self.tape = {("core", e): range(16) for e in range(6 * n)}
        self.tape.update({("pad", i): range(2) for i in R.unused})
        for i, row in enumerate(P.rows):
            assert len(row) <= 4
            self.tape["flags", i] = range(
                len(self.flags(i, lambda j, i=i: int(P.signs[i] > 0), False))
            )
        for a, m, g, j, i in self.pieces:
            sizes = [
                len(self.options(a, t, x, y))
                for t in range(1 + (j >= 0))
                for x, y in (product(range(2), repeat=2) if g == "E" else [(0, 0)])
            ]
            self.tape["path", a] = range(max(1, max(sizes)))

    def facts(self, a, t):
        k, U, V, _Q, d, _ = self.P.shape
        x = self.X[t]
        return tuple(
            (
                d[U[v - k - 1][1]],
                d[U[v - 1][1]],
                d[U[v][0]],
                (x[U[v - k][0]] + d[U[v - k][0]]) % 3,
                x[U[(v + k) % len(U)][0]],
            )
            for v in V[a : a + self.by[a][0]]
        )

    def colour(self, e, t, path):
        k, U, V, _Q, _d, _ = self.P.shape
        n = len(U)
        a, h = self.edge[e]
        v = V[h]
        top = (v + k) % n
        X, Z, b = path[h - a]
        q = self.X[t][U[top][0]]
        if e < 2 * n:
            if e in U[v]:
                return Z[0] if e % 2 == 0 else (b + 2) % 3
            return Z[1] if e % 2 == 0 else (q + 2) % 3
        i, l = divmod(e - 2 * n, 4)
        u, w, d0, p, _ = self.facts(a, t)[h - a]
        if i == v:
            return STATES[(X[0] + u) % 3, (p + 1) % 3, Z[0], (b + 2) % 3][l]
        assert i == top
        return STATES[(X[1] + w) % 3, (b + d0 + 1) % 3, Z[1], (q + 2) % 3][l]

    def options(self, a, t, x=0, y=0):
        _, g, _, i = self.by[a]

        def flag(b):
            h = self.P.signs[i] * (b + 1)
            return (-h % 3, h % 3)

        A = (1, 1)
        left = flag(x) if g == "E" else flag(1) if g == "down" else A
        right = flag(y) if g == "E" else flag(0) if g == "up" else A
        all_paths = paths(self.facts(a, t), left, right)
        if a in self.hit:
            return [
                p
                for p in all_paths
                if all(
                    self.colour(e, t, p) in W
                    for e, W in self.Q.allowed.items()
                    if self.edge[e][0] == a
                )
            ]
        return all_paths

    def flags(self, i, bit, filtering=True):
        s = self.P.signs[i]
        history = [(0,)]
        for j in range(self.P.B):
            active = j in self.P.rows[i] and bit(j) == (s > 0)
            a = (3 * i + 1) * self.P.shape[0] + 5 + 18 * j
            history = [
                h + (b,)
                for h in history
                for b in (0, 1)
                if (not b or h[-1] or active)
                and (
                    not filtering
                    or j not in self.needed[i]
                    or self.options(a, bit(j), h[-1], b)
                )
            ]
        return [z for z in history if z[-1]]

    def permits(self, bit):
        for a in self.hit:
            _, g, j, _ = self.by[a]
            if g != "E" and not self.options(a, bit(j) if j >= 0 else 0):
                return False
        return all(self.flags(i, bit) for i in self.needed)

    def reader(self, bit, ask):
        def choose(k, L):
            if not L:
                raise ImpossibleTrace(k)
            return L[0] if len(L) == 1 else L[ask(k) % len(L)]

        @cache
        def flags(i):
            return choose(("flags", i), self.flags(i, bit))

        @cache
        def trace(a):
            _, g, j, i = self.by[a]
            t = bit(j) if j >= 0 else 0
            x, y = flags(i)[j : j + 2] if g == "E" else (0, 0)
            return t, choose(("path", a), self.options(a, t, x, y))

        @cache
        def local(e):
            t, w = trace(self.edge[e][0])
            return choose(("core", e), self.local(e, self.colour(e, t, w)))

        @cache
        def raw(i):
            if i in self.Q.fixed:
                return self.Q.fixed[i]
            if i in self.Q.raw.unused:
                return ask(("pad", i))
            v = self.Q.raw.names[i]
            return local(self.link[v])[v]

        return raw

    def chart(self, bits, ask):
        n = self.P.B // 2
        return self.reader(lambda j: bits(1 + j % n) ^ int(j >= n), ask)

    def recover(self, bit, ask):
        raw = self.reader(bit, ask)
        R = self.Q.raw
        W = {v: raw(v) for v in R.names.keys() | R.unused}
        assert self.Q.fixed.items() <= W.items() and valid(W, R.D)
        return W


def read(D, fixed, tests, linear=(), targets=None, stats=None, field=3):
    """Explicit reference implementation. Costs grow rapidly with degree.

    Tests are F2 or F3 polynomials on original names. Each must vanish.
    Ternary affine rows use Z then T. targets additionally fixes individual T trits.
    """
    R = recover(D)
    if R is None:
        return
    data = identify(R.program)
    if not data:
        return
    A, observed = data
    targets = {} if targets is None else targets.copy()
    L = A.length
    linear = list(linear)
    for i, z in observed.items():
        if i < L:
            linear.append(({i: 1}, z))
        elif targets.setdefault(i - L, z) != z:
            return False
    linear = independent(L + A.M.h, linear)
    if linear is False:
        return False
    view = Strip(R, fixed)
    slots = view.Q.touched
    M = A.M
    K = Scopes(M)
    missed = False
    d = cost(tests)
    for b in product((0, 1), repeat=len(slots)):
        val = dict(zip(slots, b, strict=True))
        required = {1 + i % M.B: z ^ int(i >= M.B) for i, z in val.items()}

        def rail(j, w=required):
            return w[1 + j % M.B] ^ int(j >= M.B)

        if any(rail(i) != val[i] for i in slots) or not view.permits(rail):
            continue
        for T in blocks(A, required, targets, linear, d, K, field):
            if T is None:
                missed = True
                break
            T.tape.update(view.tape)
            result = T.search(tests, view.chart, stats, field)
            if result:
                w, ask = result
                return view.recover(lambda i, B=w: B[1 + i % M.B] ^ int(i >= M.B), ask)
    return None if missed else False
