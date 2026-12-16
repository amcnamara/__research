"""An ordered test from an unknown clause list.

A bit of the state is one if a clause has not yet been paid by a true
literal. Coordinates are products of at most d such bits. Track linear
spaces forward and backward. Before a push through either assignment,
require earlier factors of a newly unpaid closed clause to vanish.
Saturate on each branch separately, before taking their span.
"""

from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product
from random import Random


def insert(B, v):
    while v:
        p = v.bit_length() - 1
        if p not in B:
            B[p] = v
            return True
        v ^= B[p]
    return False


def rows(values):
    B = {}
    for v in values:
        insert(B, v)
    return tuple(B.values())


def contains(space, v):
    return not insert({x.bit_length() - 1: x for x in space}, v)


def preimage(S, T, f):
    """Independent generating set for S intersect f^{-1}(T)."""
    B = {}
    for x, y in [*((0, r) for r in T), *((r, f(r)) for r in S)]:
        while y:
            i = y.bit_length() - 1
            if i not in B:
                B[i] = (x, y)
                break
            left, right = B[i]
            x ^= left
            y ^= right
        else:
            # Preconditions: T already a basis. The independent
            # input rows then ensure x is nonzero on each release.
            assert x
            yield x


@lru_cache(maxsize=4)
def dictionary(m, d):
    assert d >= 1
    I = [s for k in range(min(d, m) + 1) for s in combinations(range(m), k)]
    X = {s: i for i, s in enumerate(I)}
    small = [s for s in I if len(s) < d]
    low = (1 << len(small)) - 1
    mul = [[X[tuple(sorted(set(s) | {j}))] for s in small] for j in range(m)]
    touch = [sum(1 << i for i, s in enumerate(I) if j in s) for j in range(m)]
    return (1 << len(I)) - 1, low, mul, touch


def saturate(vectors, low, mul):
    S = rows(vectors)
    if low == 1:
        # With d=1 the projection is constant only. When that
        # projection vanishes, each contraction must also vanish.
        return S if any(x & 1 for x in S) else ()
    while S:
        old = len(S)
        R = rows(x & low for x in S)
        for h in mul:

            def sliced(x, h=h):
                return sum(((x >> j) & 1) << k for k, j in enumerate(h))

            S = tuple(preimage(S, R, sliced))
        if len(S) == old:
            break
    return rows(S)


class Pass:
    def __init__(self, n, C, order, d=2, *, multiply=True):
        """The order is a list of positive variable names, starting at 1."""
        assert sorted(order) == list(range(1, n + 1))
        slot = {a: i + 1 for i, a in enumerate(order)}
        U, low, mul, touch = dictionary(len(C), d)
        self.zero = any(not c for c in C)
        self.start = U
        self.order = order
        last = [max([slot[abs(x)] for x in c] + [0]) for c in C]

        def step(i, v):
            live = U
            closed = 0
            for j, c in enumerate(C):
                if v in c:
                    live &= ~touch[j]
                elif last[j] == i:
                    closed |= touch[j]
            return live, closed

        self.options = [(step(i, -a), step(i, a)) for i, a in enumerate(order, 1)]

        def close(L):
            return saturate(L, low, mul) if multiply else rows(L)

        F = [() if self.zero else (U,)]
        for pair in self.options:
            new = []
            for mask, out in pair:
                feasible = close(preimage(F[-1], (), lambda x, out=out: x & out))
                new.extend(mask & x for x in feasible)
            F.append(rows(new))

        K = F.copy()
        self.branches = [None] * n
        for i in reversed(range(n)):
            two = []
            for mask, out in self.options[i]:

                def transition(x, mask=mask, out=out):
                    return (x & mask) | ((x & out) << U.bit_length())

                two.append(close(preimage(F[i], K[i + 1], transition)))
            self.branches[i] = two
            K[i] = rows([*two[0], *two[1]])
        self.F = F
        self.K = K

    def frontier(self, pref=None):
        """Keep actual words. No extra computational access to completions."""
        if pref is None:
            pref = [0] * len(self.options)
        now = [((), self.start)] if contains(self.K[0], self.start) else []
        yield now
        for bit, pair, spaces in zip(pref, self.options, self.branches, strict=True):
            pivots = {}
            after = []
            for w, x in now:
                for b in (bit, 1 - bit):
                    mask, out = pair[b]
                    if x & out or not contains(spaces[b], x):
                        continue
                    if insert(pivots, x & mask):
                        after.append((w + (b,), x & mask))
            now = after
            yield now

    def exact(self, true_words):
        """Examine every prefix, including children not kept by the basis."""
        T = [((), self.start)]
        mismatch = None
        for i, (pair, spaces) in enumerate(
            zip(self.options, self.branches, strict=True)
        ):
            T = [
                (w + (b,), x & mask)
                for w, x in T
                for b, (mask, out) in enumerate(pair)
                if not x & out and contains(spaces[b], x)
            ]
            expected = {
                tuple(s[k - 1] for k in self.order[: i + 1]) for s in true_words
            }
            actual = {w for w, x in T}
            assert expected <= actual
            if expected != actual and mismatch is None:
                mismatch = i + 1, min(actual - expected)
        return mismatch


def verifies(C, s):
    return all(any(s[abs(v) - 1] == int(v > 0) for v in row) for row in C)


def cross(n, C, order, d=2, *, multiply=True, pref=None):
    left = Pass(n, C, order, d, multiply=multiply)
    right = Pass(n, C, order[::-1], d, multiply=multiply)
    A = list(left.frontier(pref))
    B = list(right.frontier(None if pref is None else pref[::-1]))
    for i in range(n + 1):
        for w, u in A[i]:
            for v, z in B[n - i]:
                # Only singleton terms. Index zero is the constant.
                if (u & z) & ((2 << len(C)) - 2):
                    continue
                out = [0] * n
                for k, b in zip(order, w + v[::-1], strict=True):
                    out[k - 1] = b
                assert verifies(C, out)
                return (i, tuple(out))
    return None


def plane(drop=-1, names=range(1, 8)):
    """Drop the negative first triple for three forced ones."""
    T = [0, *names]
    return [
        tuple(s * T[int(v)] for v in e)
        for s in [1, -1]
        for e in ("123", "145", "167", "246", "257", "347", "356")
        if e != "123" or (drop != 0 and s != drop)
    ]


def compare():
    C = plane()
    true = [w for w in product(range(2), repeat=7) if verifies(C, w)]
    assert len(true) == 5
    r = Counter()
    for d, mult in ((1, True), (2, False), (2, True)):
        counts = Counter()
        for o in permutations(range(1, 8)):
            T = Pass(7, C, o, d, multiply=mult)
            failure = T.exact(true)
            counts[0 if failure is None else failure[0]] += 1
            avail = list(T.frontier())[-1]
            if avail:
                out = [0] * 7
                for j, v in zip(o, avail[0][0], strict=True):
                    out[j - 1] = v
                assert tuple(out) in true
            r[d, mult, bool(avail)] += 1
        print("orders", d, mult, sorted(counts.items()), flush=True)
        if (d, mult) == (2, True):
            assert counts == {0: 5040}
    print("forward", sorted(r.items()), flush=True)
    # The failure even using *all* products comes from the kernel
    # of a step, with two different parents sharing one dead child.
    o = (1, 2, 4, 3, 6, 7, 5)
    A = Pass(7, C, o, 13, multiply=False)
    print("all products before saturation", A.exact(true), flush=True)
    assert A.exact(true) == (1, (0,))


def twice():
    C = plane(0)
    true = [w for w in product(range(2), repeat=7) if verifies(C, w)]
    assert len(true) == 10
    counts = Counter()
    for o in permutations(range(1, 8)):
        A = Pass(7, C, o)
        mismatch = A.exact(true)
        counts[0 if mismatch is None else mismatch[0]] += 1
    assert counts == {0: 1584, 2: 384, 3: 1632, 4: 1440}
    print("orders at two missing rows", sorted(counts.items()))


def controls():
    rng = Random(1870)
    count = Counter()
    for n in range(7):
        for _ in range(80):
            C = [
                tuple(
                    rng.choice((-1, 1)) * rng.randrange(1, n + 1)
                    for _ in range(rng.randrange(1 if n else 0, 5 if n else 1))
                )
                for _ in range(rng.randrange(11))
            ]
            solutions = {w for w in product(range(2), repeat=n) if verifies(C, w)}
            o = rng.sample(range(1, n + 1), n)
            for d in (1, 2):
                T = Pass(n, C, o, d)
                ok = T.exact(solutions)
                hit = cross(n, C, o, d)
                if hit is not None:
                    assert hit[1] in solutions
                if ok is None:
                    assert bool(hit) == bool(solutions)
                count[d, bool(solutions), bool(hit)] += 1
    print("random controls", sorted(count.items()), flush=True)


if __name__ == "__main__":
    controls()
    compare()
    twice()
