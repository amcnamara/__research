"""Characteristic three on the actual unfinished rows. Independent bit planes.

At each position carry the raw singleton / product columns in clause
order. No parity rows, labels of planted solutions or Fourier basis are
available to the procedure. A separate check below uses parity equations.
"""

from itertools import combinations, product
from random import Random

import sifting_live_prefixes_with_products_of_unfinished_clauses as two


def add(x, y):
    a, b = x
    c, d = y
    v = ~(a | b)
    u = ~(c | d)
    return (a & u) | (v & c) | (b & d), (b & u) | (v & d) | (a & c)


def neg(x):
    return x[1], x[0]


def restrict(x, mask):
    return x[0] & mask, x[1] & mask


zero = (0, 0)


def pivot(x):
    return (x[0] | x[1]).bit_length() - 1


def insert(B, v):
    while v != zero:
        p = pivot(v)
        if p not in B:
            B[p] = neg(v) if v[1] >> p else v
            return True
        v = add(v, B[p] if v[1] >> p else neg(B[p]))
    return False


def rows(values):
    B = {}
    for v in values:
        insert(B, v)
    return tuple(B.values())


def contains(space, v):
    return not insert({pivot(x): x for x in space}, v)


def preimage(S, T, f):
    """Take the kernel modulo an independent target basis."""
    B = {pivot(t): (zero, t) for t in T}
    for v in S:
        x, y = v, f(v)
        while y != zero:
            p = pivot(y)
            if y[1] >> p:
                x, y = neg(x), neg(y)
            if p not in B:
                B[p] = (x, y)
                break
            u, w = B[p]
            x, y = add(x, neg(u)), add(y, neg(w))
        else:
            assert x != zero
            yield x


def close(vec, low, mul):
    S = rows(vec)
    while S:
        old = len(S)
        R = rows(restrict(x, low) for x in S)
        for h in mul:

            def line(x, h=h):
                a, b = x
                return (
                    sum(((a >> j) & 1) << i for i, j in enumerate(h)),
                    sum(((b >> j) & 1) << i for i, j in enumerate(h)),
                )

            S = tuple(preimage(S, R, line))
        if len(S) == old:
            break
    return rows(S)


class Odd(two.Pass):
    def __init__(self, n, C, order, d=1, *, multiply=True):
        assert sorted(order) == list(range(1, n + 1))
        U, low, mul, touch = two.dictionary(len(C), d)
        self.start = U
        self.order = order
        self.options = []
        future = set(order)
        for name in order:
            future.remove(name)

            def trial(t, future=future):
                live, dead = U, 0
                for c, bits in zip(C, touch, strict=True):
                    if t in c:
                        live &= ~bits
                    elif not any(abs(w) in future for w in c):
                        dead |= bits
                return live, dead

            self.options.append((trial(-name), trial(name)))

        def sat(L):
            return close(L, low, mul) if multiply else rows(L)

        F = [() if any(not c for c in C) else ((U, 0),)]
        for pair in self.options:
            image = []
            for mask, dead in pair:
                ok = sat(preimage(F[-1], (), lambda x, dead=dead: restrict(x, dead)))
                image.extend(restrict(x, mask) for x in ok)
            F.append(rows(image))
        K = F.copy()
        self.branches = [None] * n
        for i in reversed(range(n)):
            blocks = []
            for mask, dead in self.options[i]:

                def step(x, mask=mask, dead=dead):
                    a, b = x
                    s = U.bit_length()
                    return (a & mask) | ((a & dead) << s), (b & mask) | (
                        (b & dead) << s
                    )

                blocks.append(sat(preimage(F[i], K[i + 1], step)))
            self.branches[i] = blocks
            K[i] = rows([*blocks[0], *blocks[1]])
        self.F, self.K = F, K

    def allows(self, i, b, x):
        return contains(self.branches[i][b], (x, 0))

    def frontier(self, pref=None):
        if pref is None:
            pref = [0] * len(self.order)
        now = [((), self.start)] if contains(self.K[0], (self.start, 0)) else []
        yield now
        for i, bit in enumerate(pref):
            after = []
            B = {}
            for w, x in now:
                for b in (bit, 1 - bit):
                    m, _ = self.options[i][b]
                    if self.allows(i, b, x) and insert(B, (x & m, 0)):
                        after.append((w + (b,), x & m))
            now = after
            yield now


def cross(n, C, order, d=1, *, multiply=True, pref=None):
    A = list(Odd(n, C, order, d, multiply=multiply).frontier(pref))
    B = list(
        Odd(n, C, order[::-1], d, multiply=multiply).frontier(
            None if pref is None else pref[::-1]
        )
    )
    for i in range(n + 1):
        for w, u in A[i]:
            for v, z in B[n - i]:
                if u & z & ((2 << len(C)) - 2):
                    continue
                s = [0] * n
                for j, b in zip(order, w + v[::-1], strict=True):
                    s[j - 1] = b
                assert two.verifies(C, s)
                return i, tuple(s)
    return None


def prohibit(names, w):
    return tuple((1 - 2 * b) * j for j, b in zip(names, w, strict=True))


def encode(E, a):
    return [
        prohibit(e, w)
        for e, b in zip(E, a, strict=True)
        for w in product(range(2), repeat=len(e))
        if sum(w) % 2 != b
    ]


def syndrome(E, w):
    return tuple(sum(w[v - 1] for v in s) % 2 for s in E)


def cyclic(n):
    return [tuple((i + j) % n + 1 for j in (0, 1, 3)) for i in range(n)]


def columns(B, d, E, C, P):
    """Independently compare all raw product coordinates to characters."""
    m = len(C)
    proj = [{abs(j): int(j < 0) for j in c if abs(j) in P} for c in C]
    expired = [len(x) == len(c) for x, c in zip(proj, C, strict=True)]
    rr = []
    links = {}
    for k in range(d + 1):
        for I in combinations(range(m), k):
            if any(expired[j] for j in I):
                rr.append(None)
                continue
            # Little-endian encoding of the domain and prescribed values.
            T = 0
            U = 0
            ok = True
            for j in I:
                for v, b in proj[j].items():
                    if T >> v & 1 and U >> v & 1 != b:
                        ok = False
                    T |= 1 << v
                    U |= b << v
            if not ok:
                rr.append(None)
                continue
            links.setdefault(T, {})[U] = len(rr)
            rr.append((T, U))

    def subsets(T):
        i = T
        while True:
            yield i
            if i == 0:
                break
            i = (i - 1) & T

    def sign(T, U):
        return -1 if (T & U).bit_count() % 2 else 1

    expressions = {}
    for T, where in links.items():
        assert len(where) == 1 << T.bit_count()
        for i in subsets(T):
            expressions.setdefault(i, [(p, sign(i, U)) for U, p in where.items()])
    J = {0}
    for e in E:
        if not set(e) <= P:
            R = sum(1 << v for v in set(e) & P)
            J.add(R)
    assert expressions.keys() == {
        s for choice in product(J, repeat=d) for s in subsets(union(choice))
    }
    raw = [
        tuple(((a >> i & 1) - (b >> i & 1)) % 3 for a, b in B) for i in range(len(rr))
    ]
    L = len(B)
    chars = {
        S: tuple(sum(sign * raw[p][j] for p, sign in expr) % 3 for j in range(L))
        for S, expr in expressions.items()
    }
    for val, spec in zip(raw, rr, strict=True):
        if spec is None:
            assert not any(val)
        else:
            T, U = spec
            for j in range(L):
                t = sum(chars[S][j] * sign(S, U) for S in subsets(T))
                assert (t - (1 << T.bit_count()) * val[j]) % 3 == 0
    kinds = set()
    for v in chars.values():
        if any(v):
            kinds.add(min(v, tuple((-x) % 3 for x in v)))
    assert len(kinds) == L
    return chars


def union(arr):
    p = 0
    for x in arr:
        p |= x
    return p


def compare(n, E, w, order, d):
    C = encode(E, syndrome(E, w))
    B = Odd(n, C, order, d)
    A = two.Pass(n, C, order, d)
    solutions = [u for u in product(range(2), repeat=n) if two.verifies(C, u)]
    assert A.exact(solutions) is None
    # The live branch must contain a planting in the actual raw basis.
    for u in solutions:
        x = B.start
        for i, j in enumerate(order):
            assert B.allows(i, u[j - 1], x)
            x &= B.options[i][u[j - 1]][0]
    zeros = 0
    for i in range(n + 1):
        P = set(order[:i])
        for S in [B.F[i], B.K[i]]:
            chars = columns(S, d, E, C, P)
            assert all(any(v) for v in chars.values())
        if i == n:
            break
        for S in B.branches[i]:
            zeros += sum(not any(v) for v in columns(S, d, E, C, P).values())
    return zeros


def checks():
    rng = Random(835)
    sets = dead = 0
    for n in range(1, 9):
        for k in range(20):
            E = [
                rng.sample(range(1, n + 1), rng.randint(1, min(4, n)))
                for _ in range(rng.randint(0, n + 2))
            ]
            w = rng.choices((0, 1), k=n)
            order = rng.sample(range(1, n + 1), n)
            d = 1 + (k < 6)
            dead += compare(n, E, w, order, d)
            sets += 4 * n + 2
    print("direct transforms", sets, "zero columns under branches", dead)


def cuts():
    E = cyclic(8)
    order = [1, 5, 2, 3, 6, 7, 4, 8]
    assert len(two.rows(sum(1 << v for v in e) for e in E)) == 8
    count = [0, 0, 0]
    for u in product(range(2), repeat=8):
        C = encode(E, syndrome(E, u))
        assert two.cross(8, C, order, 1)[1] == u
        bad = cross(8, C, order) is None
        both = u[0] == u[4] == u[3] == u[7] == 1
        assert both == bad
        for o in [order, order[::-1]]:
            T = Odd(8, C, o, 1)
            assert all(T.allows(0, b, T.start) for b in [0, 1])
            for b, c in product(range(2), repeat=2):
                assert T.allows(1, c, T.start & T.options[0][b][0])
            assert [w for w, _ in list(T.frontier())[2]] == [(0, 0), (0, 1), (1, 0)]
        count[0] += 1
        count[1] += bad
        count[2] += both
    w = (1, 0, 1, 1, 1, 1, 1, 1)
    compare(8, E, w, order, 2)
    C = encode(E, syndrome(E, w))
    assert cross(8, C, order) is None and cross(8, C, order, 2)[1] == w
    print("eight variables, planted, ternary misses, forced by first two cuts", count)
    print("changing the order", cross(8, C, list(range(1, 9))))


if __name__ == "__main__":
    checks()
    cuts()
