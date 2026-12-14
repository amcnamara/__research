"""Original-cube audit of rank-one peeling and rank-two crossings.

Use exponential truth supports and normal spaces as the reference.
Check the public routines on the same words and every terminal chart.
"""
from collections import Counter, defaultdict
from functools import cache, reduce
from operator import or_

from recognizing_a_mixed_guard_span_with_one_extra_quadratic import recognize, chart
from choosing_two_affine_factors_by_their_common_difference import (
    choose, cut, dirs, first, propose, restrict, solve, triangular, trials, pullback)


def span(V):
    U = {0}
    for v in V:
        if v not in U:
            U |= {w ^ v for w in U}
    return frozenset(U)


def dim(S):
    k = len(S).bit_length()-1
    assert len(S) == 1 << k
    return k


def independent(rows):
    W = frozenset([0])
    out = []
    for w in rows:
        if w not in W:
            out.append(w)
            W = W | {x ^ w for x in W}
    return out


class Cube:
    def __init__(self, n, F):
        self.n = n
        self.X = tuple(range(1 << n))
        self.all = (1 << len(self.X))-1
        self.lines = {sum(((x & a).bit_count() % 2 == b) << x for x in self.X): a
                      for a in self.X for b in (0, 1)}
        self.terms = [a for a in self.X if a.bit_count() <= 2]
        self.F = F
        self.root = span(self.word(f) for f in F)
        self.terminal = set()
        self.peels = Counter()
        self.cross = Counter()

    def word(self, f):
        return sum((sum(x & t == t for t in f) % 2) << x for x in self.X)

    def anf(self, w):
        # Interpolate the low-weight evaluations of a quadratic.
        f = set()
        for t in self.terms:
            if (sum(x & t == x for x in f) ^ (w >> t)) & 1:
                f.add(t)
        assert self.word(f) == w
        return f

    @cache
    def diff(self, w, v):
        return w ^ sum((w >> (x ^ v) & 1) << x for x in self.X)

    @cache
    def facets(self, w):
        if not w or w == self.all:
            return ()
        Q = tuple(a for a in self.lines if a != self.all and not w & ~a)
        return Q if len(Q) in (1, 3) and reduce(int.__and__, Q) == w else ()

    def normal_rank(self, S):
        # Each extension must enlarge the affine support normal space.
        N = {frozenset(self.lines[a] for a in self.facets(w)) for w in S}

        @cache
        def longest(W):
            return max((1+longest(span(W | Q)) for Q in N if not Q <= W), default=0)
        return longest(frozenset([0]))

    @cache
    def deficiency(self, S):
        return dim(S)-self.normal_rank(S)

    def products(self, S):
        return tuple(sorted(w for w in S if self.facets(w) or w == self.all))

    def columns(self, S):
        # Retain original ambient periods, even after earlier cuts.
        byrank = defaultdict(dict)
        for v in self.X:
            D = frozenset(self.diff(w, v) for w in S)
            byrank[dim(D)][v] = D
        return byrank

    def kernel(self, S, v):
        return frozenset(w for w in S if not self.diff(w, v))

    def cuts(self, w, v):
        return tuple(h for h in self.facets(w) if self.diff(h, v))

    @cache
    def paths(self, S):
        J = self.columns(S)
        P = self.products(S)
        assert span(P) == S
        F = [self.anf(w) for w in independent(P)]
        # Does the public basis recover every rank-one direction up to periods?
        public = {v for U, _ in dirs(self.n, F, 1) for v in span(U)}-set(J[0])
        assert public == set(J[1])
        if not public:
            assert first(self.n, F) is None
            self.terminal.add(S)
            return 1
        assert first(self.n, F) in public
        hit = self.all ^ reduce(or_, S)
        self.peels["states"] += 1
        count = 0
        for v in J[1]:
            K = self.kernel(S, v)
            assert dim(K) == dim(S)-1 and self.deficiency(S) == self.deficiency(K)
            self.peels["directions"] += 1
            for w in P:
                if not self.diff(w, v):
                    continue
                cuts = self.cuts(w, v)
                assert cuts
                for h in cuts:
                    # A satisfying orbit gives a live representative.
                    assert self.diff(h, v) == self.all
                    child = self.all & ~h & ~reduce(or_, K)
                    assert child == hit & ~h and bool(child) == bool(hit)
                    self.peels["crossings"] += 1
                    count += self.paths(K)
        return count

    def plane_test(self, S):
        J = self.columns(S)
        assert not J[1]
        P = self.products(S)
        F = [self.anf(w) for w in independent(P)]
        hit = self.all ^ reduce(or_, S)
        groups = defaultdict(set)

        def signature(v):
            return tuple(self.diff(w, v) for w in P)
        for v, plane in J[2].items():
            groups[plane].add(signature(v))
        sizes = {plane: dim(set(codes) | {signature(0)}) for plane, codes in groups.items()}
        usable = Counter()
        alltrials = set()
        for v, plane in J[2].items():
            if sizes[plane] > 3:
                continue
            alltrials.add(signature(v))
            K = self.kernel(S, v)
            assert dim(K) == dim(S)-2
            safe = self.deficiency(K) == 0
            usable[(sizes[plane], safe)] += 1
            for w in P:
                d = self.diff(w, v)
                if not d:
                    continue
                cuts = self.cuts(w, v)
                assert cuts and reduce(or_, (self.all ^ h for h in cuts)) == self.all ^ w
                assert any(hit & ~h for h in cuts) == bool(hit)
                for h in cuts:
                    self.cross["all"] += 1
                    self.cross["miss"] += int(hit != 0 and hit & ~h == 0)
                    for u in S:
                        if self.diff(u, v) in (0, d):
                            continue
                        assert (self.all & ~reduce(or_, K) & ~h & ~u) == hit & ~h
                        self.cross["with leftover"] += 1
        if len(S) > 1 and hit and self.deficiency(S) <= 1:
            assert any(k[1] for k in usable)
        # Public quotient trial set, including repeated physical directions.
        for rows in [F, F[::-1]]:
            actual = set()
            for v, d, _, _ in trials(self.n, rows):
                assert sizes[J[2][v]] == d <= 3
                actual.add(signature(v))
                K, G, t = cut(self.n, rows, v)
                assert span(self.word(f) for f in K) == self.kernel(S, v)
                ok = self.deficiency(self.kernel(S, v)) == 0
                for g in G:
                    k, H, lift = restrict(self.n, K, [g])
                    assert triangular(k, H) == ok
                    if ok:
                        _, x, _ = choose(k, H, pullback(k, t, lift) ^ {0}, propose)
                        assert (x is not None) == bool(hit & ~self.word(g))
                        if x is not None:
                            assert hit >> lift(x) & 1
            assert actual == alltrials
        return sorted(sizes.values()), sorted(usable.items())

    def chart(self, section):
        pts = [x for x in self.X if section >> x & 1]
        a = pts[0]
        order = [a]
        for u in independent(x ^ a for x in pts):
            order.extend([x ^ u for x in order])
        assert sorted(order) == pts
        return tuple(order)

    def traverse(self):
        # This traversal counts choices on the actual sections rather
        # than separately counting all lifts of the same direction.
        hit = self.all ^ reduce(or_, self.root)
        end = Counter()
        answers = Counter()

        @cache
        def restrict_and_read(T, H):
            order = self.chart(H)
            n = dim(order)
            small = Cube(n, [])
            rows = []
            for w in independent(self.products(T)):
                z = sum((w >> x & 1) << i for i, x in enumerate(order))
                rows.append(small.anf(z))
            assert dim(T) == dim(span(small.word(f) for f in rows))
            status, x, _ = solve(n, rows, certify=True)
            if hit:
                assert status == "verified" and hit >> order[x] & 1
                return order[x]
            assert status == "empty" and x is None

        @cache
        def choices(S):
            return [(v, self.kernel(S, v), [h for w in self.products(S) if self.diff(w, v) for h in self.cuts(w, v)]) for v in self.columns(S)[1]]

        def descend(S, H):
            assert H & ~reduce(or_, S) == hit & H
            out = choices(S)
            if not out:
                assert S in self.terminal
                end[H] += 1
                answers[restrict_and_read(S, H)] += 1
                return
            count = 0
            for v, K, gates in out:
                if self.diff(H, v):
                    continue
                for h in gates:
                    count += 1
                    child = H & ~h
                    assert child.bit_count()*2 == H.bit_count()
                    descend(K, child)
            assert count
        descend(self.root, self.all)
        print("actual paths", end.total(), "sections", len(end),
              "verified words", len(set(answers)-{None}), flush=True)
        return answers

    def check(self):
        S = self.root
        control(self, self.F)
        hit = self.all ^ reduce(or_, S)
        paths = self.paths(S)
        T, = self.terminal
        planes = self.plane_test(T)
        assert self.deficiency(S) == self.deficiency(T)
        print(self.n, dim(S), hit.bit_count(), "rank1", dict(self.peels), "paths", paths,
              "core", dim(T), self.deficiency(T), "planes", planes, dict(self.cross), flush=True)
        return T


BASE = [{3, 5, 17}, {2, 18}, {4, 12, 20}, {24}, {8, 9, 12}]
SHARP = [{5}, {6, 18}, {12}, {24}, {17, 18}]


EXTENDED = SHARP+[{33}, {65}, {5}, set()]
CHAIN = BASE+[{96}, {65}, {5, 3, 17}, set()]


def signed(n, F, seed):
    from repairing_private_pairs_on_a_common_quadratic_space import mixed
    from check_public_translations_after_resolving_flag_values import encode
    from choosing_two_affine_factors_by_their_common_difference import acquire, read
    G = mixed(n, F, seed)
    for sign in (0, 1):
        rows, _ = encode(n, G, sign, 4, preserve=True)
        d, H, expand, gates, free = acquire(rows)
        print("print", sign, len(rows), d, gates, free, flush=True)
        assert read(rows, certify=True)[0] == "verified"
        cube = Cube(d, H)
        cube.check()
        answers = cube.traverse()
        assert answers.total() == 384
        for x in answers:
            word = expand(x)
            assert set(word) == {abs(y) for c in rows for y in c}
            assert all(any(word[abs(y)] == int(y > 0) for y in c) for c in rows)


def control(c, F):
    S = span(c.word(f) for f in F)
    h = c.normal_rank(S)
    out = recognize(c.n, F)
    assert (out is not None) == (dim(S)-h <= 1)
    if out is None:
        return
    assert len(out) == h
    slots = chart(c.n, out)
    assert [c.word(f) & c.word(g) for f, g in slots if g] == [c.word(p) for p, _ in out[::-1]]
    W = frozenset([0])
    for f, g in slots[::-1]:
        a = c.lines[c.word(f)]
        assert a not in W and c.lines[c.word(g)] in W
        W = span(W | {a})
    return len(out)


def bases(m):
    def sub(a, known):
        yield known
        for v in range(a, 1 << m):
            if not any((v >> (w.bit_length()-1)) & 1 for w in known):
                yield from sub(1 << v.bit_length(), known+[v])
    yield from sub(1, [])


def all_spaces():
    c = Cube(3, [])
    counts = Counter()
    for V in bases(len(c.terms)):
        F = [{t for i, t in enumerate(c.terms) if v >> i & 1} for v in V]
        S = span(c.word(f) for f in F)
        h = control(c, F)
        gap = c.deficiency(S)
        assert (h is not None) == (gap <= 1)
        counts[gap, bool(c.all ^ reduce(or_, S))] += 1
    assert counts.total() == 29212
    assert [counts[j, True]+counts[j, False] for j in range(5)] == [2739, 17082, 8729, 653, 9]
    print("three-bit row spaces", counts.total(), counts, flush=True)


def exceptional():
    assert control(Cube(0, []), []) == 0
    assert control(Cube(0, []), [{0}]) == 0
    assert control(Cube(2, []), [{0}, {1}, {3}]) == 2
    # xy+zt and its translate by x have polar rank four.
    assert control(Cube(4, []), [{1}, {3, 12}]) == 1
    assert control(Cube(4, []), [{1}, {2}, {8, 3}, {4, 9}]) is None

    # A satisfiable competing section from the six-bit control.
    F = [{9, 3, 5}, {10, 18, 6}, {4, 12, 36}, {40}, {48}, {0, 32, 4, 8, 40, 12, 16, 24}]
    c = Cube(6, F)
    c.check()
    assert c.traverse().total() == 4
    H = c.all ^ c.word({2, 4, 8})
    order = c.chart(H)
    d = Cube(5, [])
    restricted = [d.anf(sum((c.word(f) >> x & 1) << k for k, x in enumerate(order))) for f in F]
    S = span(d.word(f) for f in restricted)
    assert (d.all ^ reduce(or_, S)).bit_count() == 10 and d.deficiency(S) == 2
    assert control(d, restricted) is None
    print("bad section", len(S), "rows in span, 10 solutions, deficiency 2")


if __name__ == "__main__":
    all_spaces()
    exceptional()
    for n, F, k in [(5, BASE, 1), (5, SHARP, 1), (2, [{1, 3}, {2}, {1}], 1),
                    (2, [{1, 3}, {2}, {0, 1}], 1), (8, EXTENDED, 384), (8, CHAIN, 64)]:
        c = Cube(n, F)
        T = c.check()
        if F in (EXTENDED, CHAIN):
            assert T == span(c.word(f) for f in F[:5])
        assert c.traverse().total() == k
    signed(8, EXTENDED, 21)
