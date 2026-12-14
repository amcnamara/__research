"""Direct truth-table verification of projected hidden-condition trials."""

from collections import Counter
from functools import lru_cache, reduce
from itertools import combinations
from math import comb, prod
from operator import or_

from check_public_translations_after_resolving_flag_values import encode
from keeping_an_extra_test_live_on_mixed_quadratic_rows import (
    acquire,
    column,
    descend,
    divide,
    first,
    multiply,
    projected,
    read,
    sections,
    transversal,
)
from probing_the_projection_of_a_large_guard_difference_space import blocks
from repairing_private_pairs_on_a_common_quadratic_space import mixed


@lru_cache(None)
def mono(n, a):
    return sum(1 << x for x in range(1 << n) if (x & a) == a)


def table(n, f):
    """The bit at position x is the polynomial evaluated at word x."""
    t = 0
    for a in f:
        t ^= mono(n, a)
    return t


def actions(terms):
    r = [0]
    for t in terms:
        r.extend([x ^ t for x in r])
    return r


def indices(t):
    while t:
        h = t & -t
        yield h.bit_length() - 1
        t ^= h


def periods(n, u):
    # Flat iff its translate through zero is closed under binary sum.
    if u.bit_count() not in {1 << n, 1 << (n - 1), 1 << (n - 2)}:
        return
    a = next(indices(u))
    A = sum(1 << (x ^ a) for x in indices(u))
    B = 1
    for y in indices(A):
        if B >> y & 1:
            continue
        B |= sum(1 << (x ^ y) for x in indices(B))
        if B & ~A:
            return
    assert A == B
    return B


class Tables:
    def __init__(self, n, F):
        self.n = n
        self.F = F
        self.m = len(F)
        self.whole = (1 << (1 << n)) - 1
        T = [table(n, f) for f in F]
        self.vectors = actions(T)
        assert len(set(self.vectors)) == 1 << self.m
        self.products = [(i, p) for i, t in enumerate(self.vectors) if i and (p := periods(n, t))]
        self.zero = self.whole ^ reduce(or_, T, 0)
        self.incoming = self.defect(0)

    def defect(self, mask):
        """Subtract the longest strict chain of common translation periods."""
        available = {p for i, p in self.products if not (mask & i).bit_count() % 2}

        @lru_cache(None)
        def chain(A):
            return max((1 + chain(A & p) for p in available if A & p != A), default=0)

        return self.m - bool(mask) - chain(self.whole)

    def trial(self, mask, w, h, call):
        d = self.defect(mask)
        K, p = divide(self.F, mask)
        truth = set(actions(table(self.n, f) for f in K))
        assert truth == {t for i, t in enumerate(self.vectors) if not (i & mask).bit_count() % 2}
        live = multiply(w, p ^ {0})
        good = self.whole ^ reduce(or_, truth, 0)
        M = table(self.n, w) & self.zero
        assert M == (table(self.n, live) & good)
        if call:
            tr = []
            x = descend(self.n, K, live, h - 1, tr, 0)
            if x is not None:
                assert M >> x & 1
            if d < h:
                assert (x is not None) == bool(M), (mask, w, d, h, tr)
        return d

    def check(self, ws, h, call=True):
        C = Counter()
        masks = list(projected(self.n, self.F, h))
        assert len(masks) == len({m[0] for m in masks})
        for mask, *_ in masks:
            for w in ws:
                charge = self.trial(mask, w, h, call)
            C[charge] += 1
        print(
            self.n,
            self.m,
            self.incoming,
            self.zero.bit_count(),
            [(self.zero & table(self.n, w)).bit_count() for w in ws],
            C,
            flush=True,
        )
        if self.incoming <= h and self.zero:
            assert any(d < h for d in C)
        return masks


def dense4():
    return [{1 << i | 1 << j} for i, j in combinations(range(4), 2) if j != 1]


def replicated(h, terminal=False, r=None):
    """h prefix flags for each of 2^(r-1) activations. Terminal adds two rows."""
    if r is None:
        r = h + 1
    assert 2 <= r <= h + 1
    N = h << (r - 1)
    F = []
    G = [0] * h
    for a in range(1 << (r - 1)):
        for i in range(h):
            x = 1 << (a * h + i)
            F.append({x | (1 << (N + j)) for j in indices(1 + 2 * a)})
            # First column is the all-ones word, remaining columns are units.
            for j in range(h) if not i else [i]:
                G[j] |= x
    n = N + r
    if terminal:
        F.extend([{(1 << n) | (1 << j)} for j in (N, N + 1)])
        n += 1
    for i, mask in enumerate(G):
        F.append({(1 << j) | (1 << (N + 1 + i % (r - 1))) for j in indices(mask)})
    return n, F


def rank(A):
    known = {0}
    for a in A:
        known |= {b ^ a for b in known}
    return len(known).bit_length() - 1


def predicted(h, mask):
    hits = [(mask >> (h * a)) & ((1 << h) - 1) for a in range(1 << h)]
    return h - 1 + sum(map(bool, hits)) - rank(hits)


def linear_rank(rows):
    pivots = {}
    for x in rows:
        while x and x.bit_length() in pivots:
            x ^= pivots[x.bit_length()]
        if x:
            pivots[x.bit_length()] = x
    return len(pivots)


def count(h):
    m = 1 << h
    return sum(comb(m, t) * prod(m - (1 << j) for j in range(t)) for t in range(1, h + 1))


def sharp():
    # Recover the projected rank from four evaluations per row/direction.
    def value(f, x):
        return sum((x & u) == u for u in f) % 2

    efforts = 0
    for h in range(1, 6):
        for r in range(2, h + 2):
            N = h << (r - 1)
            n, F = replicated(h, True, r)
            p = 1 << N
            assert n == N + r + 1
            # D_{e_0} spans the claimed label space, with no constant.
            labels = []
            for f in F:
                assert value(f, 1) == value(f, 0)
                labels.append(
                    sum((value(f, (1 << i) ^ 1) ^ value(f, 1 << i)) << i for i in range(n))
                )
            assert linear_rank(labels) == r
            assert all((v >> N) << N == v and v < 1 << (N + r) for v in labels)
            V = [1 << i for i in range(N)] + [1 << (n - 1)]
            X = [
                sum(
                    (value(f, v ^ p) ^ value(f, p) ^ value(f, v) ^ value(f, 0)) << j
                    for j, f in enumerate(F)
                )
                for v in V
            ]
            assert X == V[:N] + [1 << N]
            P = {k << (N + 1) for k in range(1, 1 << r)}
            # Compare with the public factors and derivative columns.
            assert set(transversal(n, F, P)) == set(V)
            for v, mask in zip(V, X, strict=True):
                C = column(F, v)
                assert all(z == 0 or z in P for z in C)
                assert sum(bool(z & (p << 1)) << j for j, z in enumerate(C)) == mask
            if h <= 2:
                assert first(n, F) is None
                widths = [size for _, _, _, size, _ in projected(n, F, h)]
                assert max(widths) == N + 1
            efforts += 1
    print("sharp dimensions", efforts, n, len(V), flush=True)


def small():
    ws = [{0}, {1}, {3}, {1, 2, 4, 8}, {5}]
    F = dense4()
    for G in (F, F + [F[0] ^ F[1], F[1]]):
        R, lost = sections(4, G, 2)
        assert not lost
        T = Tables(4, R)
        assert T.zero.bit_count() == 6 and T.incoming == 2
        masks = T.check(ws, 2)
        assert len(masks) == 25 and all(T.defect(a[0]) == 1 for a in masks)
    n, G = blocks(2)
    T = Tables(n, G)
    masks = T.check(ws, 2, False)
    assert T.incoming == 1 and T.zero.bit_count() == 122
    assert Counter(T.defect(x[0]) for x in masks) == {0: 4, 1: 42, 2: 36, 3: 4}
    assert [T.defect(i) for i in (2, 4, 7)] == [0, 1, 2]


def rare():
    n, F = replicated(2)
    T = Tables(n, F)
    assert len(T.products) == 14 and T.incoming == 2 and T.zero.bit_count() == 297
    W = {5}
    live = table(n, W) & T.zero
    assert live.bit_count() == 66 and live >> 5 & 1
    masks = {a[0] for a in T.check([{0}, {1}, {3}, W], 2, False)}
    assert Counter(T.defect(i) for i in masks) == {1: 67, 2: 198, 3: 116, 4: 3}
    assert set(range(1, 256)) <= masks
    D = Counter()
    for mask in range(1, 256):
        d = predicted(2, mask)
        assert T.defect(mask) == d
        D[d] += 1
    assert D == {1: 48, 2: 114, 3: 90, 4: 3}
    assert D[1] == count(2)
    print(
        "designated",
        dict(D),
        "eligible",
        [(h, count(h), (1 << (h << h)) - 1) for h in (2, 3, 4)],
        flush=True,
    )
    # Even with a survivor, the lower-budget recursion can fail at a bad mask.
    for mask in (5, 6, 21, 85):
        K, p = divide(F, mask)
        events = []
        x = descend(n, K, multiply(W, p ^ {0}), 1, events, 0)
        assert (x is not None) == (mask == 6)
        if x is not None:
            assert live >> x & 1
        print("live mask", mask, T.defect(mask), x, len(events), flush=True)


def signed():
    n, F = replicated(2)
    A = mixed(n, F + [F[0] ^ F[1], F[3]], 44)
    for b in (0, 1):
        rows, mark = encode(n, A, b, 51, preserve=True)
        d, H, expand, gates, free = acquire(rows)
        assert n == d and not free
        G, lost = sections(n, H, 2)
        assert not lost and len(G) == 10
        T = Tables(n, G)
        assert T.incoming == 2 and len(T.products) == 14 and T.zero.bit_count() == 297
        assert T.zero == T.whole ^ reduce(or_, (table(n, f) for f in H), 0)
        M = T.check([{0}, {1}, {5}], 2, False)
        assert len(rows) == 1285 and mark == 253
        assert Counter(T.defect(i[0]) for i in M) == {1: 67, 2: 198, 3: 116, 4: 3}
        status, word, tr = read(rows, width=0)
        assert status == "verified" and tr[0][0] in {"projection", "recovered"}
        assert T.defect(tr[0][5]) <= 1
        labels = {abs(i) for row in rows for i in row}
        answers = []
        for x in indices(T.zero):
            y = expand(x)
            assert set(y) == labels
            assert all(any(y[abs(i)] == (i > 0) for i in clause) for clause in rows)
            if y == word:
                answers.append(x)
        assert answers == [1339 if not b else 1083] and word[mark] == 1 - b
        print("signed", b, len(rows), mark, gates, word[mark], answers, len(M), flush=True)


def coordinate_recovery():
    # Any recovered coordinate retains precisely one affine half or every block.
    # On hit sets of size t the number of original masks is (2^h-1)^t.
    for h in (2, 3, 4):
        B = 1 << h
        halves = {
            sum(1 << a for a in range(B) if (c & (2 * a + 1)).bit_count() % 2)
            for c in range(1, 2 * B)
        }
        assert len(halves) == 2 * B - 1 and {u.bit_count() for u in halves} == {B, B // 2}
        passes = 0
        for S in range(1, 1 << B):
            if any(0 < (S & H).bit_count() <= h for H in halves):
                passes += (B - 1) ** S.bit_count()
        full = (1 << (B * h)) - 1
        one_half = sum(comb(B // 2, t) * (B - 1) ** t for t in range(1, h + 1))
        assert count(h) <= passes <= full
        assert passes * ((1 << (B * h // 2)) - 1) <= full * (2 * B - 1) * one_half
        print("product dimension with all coordinates", h, passes, full, flush=True)


if __name__ == "__main__":
    small()
    rare()
    sharp()
    coordinate_recovery()
    signed()
