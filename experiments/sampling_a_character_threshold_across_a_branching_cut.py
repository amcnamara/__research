"""A public threshold over attainable slots, using an explicit binary tree.

Subtree states include the XOR syndrome on the printed slots. One integer
draw descends through left and right environments without any rejection.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import permutations
from random import Random
import sys

from controlled_sweeps_across_mounted_copy_cycles import CASES, source, bad
from sampling_a_prefix_through_shared_coherent_memory import original_scores
from sampling_a_fixed_threshold_of_dependent_public_characters import (
    actual, checks, compressed, law, projection, reduce_row, truth, tv,
)


def span(rows):
    basis = {}
    for v in rows:
        x, _ = reduce_row(v, basis)
        if x:
            basis[x.bit_length()-1] = x, 0
    return basis


def flat(t):
    if isinstance(t, int):
        return (t,)
    a, b = t
    return flat(a)+flat(b)


def balanced(xs):
    assert xs
    a = len(xs)//2
    return xs[0] if not a else (balanced(xs[:a]), balanced(xs[a:]))


def cut_rank(cols, sides):
    sides = set(sides)
    return (len(span(cols[j] for j in sides))
            + len(span(v for j, v in enumerate(cols) if j not in sides))
            - len(span(cols)))


def shape_width(cols, shape):
    if isinstance(shape, int):
        return cut_rank(cols, [shape])
    return max(cut_rank(cols, flat(shape)), *(shape_width(cols, t) for t in shape))


def path_width(cols, order):
    def ranks(xs):
        basis = {}
        yield 0
        for i in xs:
            v, _ = reduce_row(cols[i], basis)
            if v:
                basis[v.bit_length()-1] = v, 0
            yield len(basis)
    f, g = list(ranks(order)), list(ranks(reversed(order)))
    return max(a+b-f[-1] for a, b in zip(f, reversed(g)))


def nz(values):
    return [(i, a) for i, a in enumerate(values) if a]


class Cut:
    def __init__(self, shape, h, weights, delta):
        self.shape = shape
        sites = set(flat(shape))
        self.n = len(sites)
        outside = span(x for j, x in enumerate(h) if j not in sites)
        self.terminal = isinstance(shape, int)
        if self.terminal:
            c, w = h[shape], weights[shape]
            choices = [(0, 0, w, 1), (1, c, -w, 1)]
        else:
            self.a, self.b = (Cut(t, h, weights, delta) for t in shape)
            choices = (((i, j), s ^ t, x+y, self.a.num[i]*self.b.num[j])
                       for i, (s, x) in enumerate(self.a.state)
                       for j, (t, y) in enumerate(self.b.state))
        by = defaultdict(Counter)
        edges, ok = {}, {}
        for key, s, x, num in choices:
            if s not in ok:
                ok[s] = not reduce_row(s, outside)[0]
            if ok[s]:
                edges[key] = s, x
                by[s][x] += num
        rounded = {s: compressed(data, delta) for s, data in by.items()}
        states = Counter()
        for s, data in by.items():
            for x, c in data.items():
                states[s, rounded[s][x]] += c
        self.state, self.num = list(states), list(states.values())
        ids = {v: i for i, v in enumerate(self.state)}
        self.parent = {key: ids[s, rounded[s][x]] for key, (s, x) in edges.items()}
        self.merged = sum(map(len, by.values()))-len(states)
        self.maxsize, self.maxsyn = len(states), len(by)
        if not self.terminal:
            for child in (self.a, self.b):
                self.merged += child.merged
                self.maxsize = max(self.maxsize, child.maxsize)
                self.maxsyn = max(self.maxsyn, child.maxsyn)

    def value(self, slots):
        if self.terminal:
            return self.parent[slots >> self.shape & 1]
        return self.parent[self.a.value(slots), self.b.value(slots)]

    def draw(self, env, rank):
        """Return slot label, amplitude vector, rank inside label's interval."""
        assert 0 <= rank < sum(env[i][i]*c for i, c in enumerate(self.num)) << self.n
        if self.terminal:
            for b in (0, 1):
                a = [0]*len(self.num)
                for bit, i in self.parent.items():
                    a[i] += (-1)**(bit*b)
                v = sum(env[i][j]*x*y for i, x in nz(a) for j, y in nz(a))
                assert v >= 0
                if rank < v:
                    return b << self.shape, a, rank
                rank -= v
            raise AssertionError
        left, right = len(self.a.num), len(self.b.num)
        outer_l = [[0]*left for _ in range(left)]
        groups = [[] for _ in range(right)]
        for (i, j), h in self.parent.items():
            groups[j].append((i, h))
        for j, entries in enumerate(groups):
            factor = self.b.num[j] << self.b.n
            for i, u in entries:
                for k, v in entries:
                    outer_l[i][k] += factor*env[u][v]
        zl, vl, rank = self.a.draw(outer_l, rank)
        grouped = [[(u, vl[i]) for i, u in row if vl[i]] for row in groups]
        outer_r = [[sum(x*y*env[u][v] for u, x in a for v, y in b)
                    for b in grouped] for a in grouped]
        zr, vr, rank = self.b.draw(outer_r, rank)
        v = [0]*len(self.num)
        for (i, j), u in self.parent.items():
            v[u] += vl[i]*vr[j]
        assert rank < sum(env[i][j]*x*y for i, x in nz(v) for j, y in nz(v))
        return zl ^ zr, v, rank


class Tree:
    def __init__(self, shape, cols, weights, bias=0, *, epsilon=0, positive=True):
        m = len(cols)
        assert m > 0 and len(weights) == m and sorted(flat(shape)) == list(range(m))
        assert all(isinstance(v, int) and v >= 0 for v in cols)
        assert all(isinstance(w, int) for w in [*weights, bias]) and 0 <= epsilon <= 1
        self.cols = tuple(cols)
        self.rank, h = checks(cols)
        self.size = 1 << (m+self.rank)
        self.root = Cut(shape, h, weights, F(epsilon)**2/(4*(2*m-1)))
        assert sum(self.root.num) == 1 << self.rank
        self.out = [1 if v+bias >= int(not positive) else -1 for s, v in self.root.state]
        self.env = [[x*y for x in self.out] for y in self.out]

    def sign(self, x):
        slots = sum(((c & x).bit_count() & 1) << j for j, c in enumerate(self.cols))
        return self.out[self.root.value(slots)]

    def interval(self, rank):
        z, v, offset = self.root.draw(self.env, rank)
        mass = sum(x*y for x, y in zip(v, self.out))**2
        assert 0 <= offset < mass
        return z, rank-offset, mass

    def unrank(self, rank):
        return projection(self.cols, self.interval(rank)[0])

def family(h, sparse=False):
    """All nonzero vectors or a one/two-site restriction on the ternary tree."""
    cols, vertices, edges = [], [], []
    def append(v, w=None):
        start = len(cols)
        for x in range(1, 1 << h):
            if sparse and x.bit_count() > (2 if w is None else 1):
                continue
            cols.append((x << (v*h)) ^ ((x << (w*h)) if w is not None else 0))
        return balanced(tuple(range(start, len(cols))))
    def build(level):
        v = len(vertices)
        u = append(v)
        vertices.append((v, flat(u)))
        if level:
            for _ in range(3):
                child = len(vertices)
                edge = append(v, child)
                edges.append((v, child, flat(edge)))
                u = u, (edge, build(level-1))
        return u
    shape = build(h)
    return tuple(cols), shape, vertices, edges


def certify(h, cols, vertices, edges, order):
    """Extract h disjoint crossing edges from any ordering of the actual columns."""
    pos = {c: i for i, c in enumerate(order)}
    event = {}
    for v, points in vertices:
        basis = {}
        for j in sorted(points, key=pos.get):
            r, _ = reduce_row(cols[j], basis)
            if r:
                basis[r.bit_length()-1] = r, 0
            if len(basis) == h:
                event[v] = pos[j]
                break
    children = defaultdict(list)
    for v, w, _ in edges:
        children[v].append(w)
    def witness(v):
        if not children[v]:
            return event[v], v, []
        (x, a, _), (y, b, mid), (z, c, _) = sorted(witness(w) for w in children[v])
        assert x < y < z
        def path(u, target):
            if u == target:
                return [u]
            for w in children[u]:
                r = path(w, target)
                if r:
                    return [u]+r
            return []
        chain = path(v, a)[:0:-1] + path(v, c)
        e = next((j, k) for j, k in zip(chain, chain[1:])
                 if event[j] <= y < event[k])
        return y, b, mid+[e]
    cut, _, match = witness(0)
    assert len(match) == h and len({v for e in match for v in e}) == 2*h
    chosen = []
    for v, w in match:
        points = next(p for u, x, p in edges if {u, x} == {v, w})
        for i in range(h):
            u, z = 1 << (v*h+i), 1 << (w*h+i)
            cross = next(j for j in points if cols[j] == (u ^ z))
            chosen.append(z if pos[cross] <= cut else u)
    left, right = (span(cols[j] for j in side)
                   for side in (order[:cut+1], order[cut+1:]))
    assert len(set(chosen)) == h*h
    assert all(not reduce_row(x, b)[0] for x in chosen for b in (left, right))
    assert len(left)+len(right)-len(span(cols)) >= h*h
    return cut, match


def tests_width(sparse=False):
    for h in (1, 2, 3):
        cols, shape, vs, es = family(h, sparse)
        if sparse:
            assert all(x.bit_count() in (1, 2) for x in cols)
            assert len(cols) == len(vs)*h*(h+1)//2+len(es)*h
        else:
            assert len(cols) == (3**(h+1)-2)*((1 << h)-1)
        w = shape_width(cols, shape)
        assert w == h
        rng = Random(146)
        widths = []
        for j in range(12):
            order = list(range(len(cols)))
            if j:
                rng.shuffle(order)
            certify(h, cols, vs, es, order)
            widths.append(path_width(cols, order))
        print("height, length, tree, path minimum bound, printed, shuffled range",
              h, len(cols), w, h*h, widths[0], min(widths[1:]), max(widths[1:]), flush=True)
        if h <= 2:
            weights = [(-1)**j*(1+j%3) for j in range(len(cols))]
            t = Tree(shape, cols, weights)
            assert t.root.maxsyn == 1 << h
            print("tree sample", h, t.rank, t.root.maxsize,
                  t.unrank(t.size//3), flush=True)

def proof_intervals(t, signal, *, probes=None):
    """Each interval corresponds to a normalized slot amplitude, including aliases."""
    from quantum_source_fingerprint import fwht
    order = flat(t.root.shape)
    transform = fwht(signal)
    base = 0
    seen = 0
    for i in range(1 << len(order)):
        z = sum((i >> j & 1) << slot for j, slot in enumerate(reversed(order)))
        raw = projection(t.cols, z)
        num = transform[raw] << t.rank
        a, rem = divmod(num, len(signal))
        assert rem == 0
        mass = a*a
        ranks = [base, base+mass-1] if probes is None and mass else (probes or [])
        for rank in ranks:
            if base <= rank < base+mass:
                assert t.interval(rank) == (z, base, mass)
                seen += 1
        base += mass
    assert base == t.size and (probes is None or seen == len(probes))
    return seen


def examples(physical):
    answers = []
    for mode in CASES:
        rows = source(3, mode)
        costs = original_scores(rows, mode, 6) if physical else None
        def verified(y):
            x = tuple(y >> j & 1 for j in range(6))
            return not (costs[x] if physical else bad(rows, x))
        answers.append({i for i in range(64) if verified(i)})
    assert answers == [{35}, {28, 35}, set()]
    cols = [1, 2, 64, 67]
    w = (1 << 1000)-19
    weights = [w, 3*w, w, 3*w]
    total = 0
    for positive in (True, False):
        t = Tree(((0, 1), (2, 3)), cols, weights, positive=positive)
        cnt = dict(zip(t.root.state, t.root.num))
        assert cnt[0, 0] == 4
        accepted = sum(s for (h, x), s in cnt.items() if x >= int(not positive))
        unrestricted = truth([1, 2, 4, 8], weights, positive=positive).count(1)
        assert (accepted, unrestricted) == ((6, 10) if positive else (2, 6))
        printed = truth(cols, weights, positive=positive)
        expected = law(printed)
        assert [actual(expected, v) for v in answers] == [F(1, 2), F(1, 2), 0]
        for x in permutations(range(4)):
            t = Tree((x[:2], x[2:]), cols, weights, positive=positive)
            total += proof_intervals(t, printed)
    print("double-branch endpoint checks", total, flush=True)
    rng = Random(374)
    cols = [1 << j for j in range(12)]+[4095]
    weights = [rng.getrandbits(999)+2**999 for _ in cols]
    bias = -sum(w*(-1)**((c & 35).bit_count() % 2) for c, w in zip(cols, weights))
    t = Tree((balanced(tuple(range(11))), (11, 12)), cols, weights, bias, epsilon=F(3, 4))
    ref = truth(cols, weights, bias)
    approx = [t.sign(i) for i in range(4096)]
    d = sum(x != y for x, y in zip(ref, approx))
    err = tv(law(ref), law(approx))
    assert all(x >= y for x, y in zip(ref, approx))
    assert d == 10 and err == F(7429, 262144) and err**2 <= F(d, 1024) <= F(9, 16)
    assert t.root.a.merged == 1638 and t.root.merged == 2253
    probes = [0, t.size//3, t.size-1]+[rng.randrange(t.size) for _ in range(9)]
    proof_intervals(t, approx, probes=probes)
    print("rounded", t.root.maxsize, t.root.merged, d, err,
          [str(actual(law(approx), v)) for v in answers], t.interval(t.size//3),
          flush=True)

    count = 0
    for n in range(1, 8):
        for _ in range(10):
            cols = [rng.randrange(16) for _ in range(n)]
            weights = [rng.randrange(-8, 9) for _ in cols]
            order = list(range(n))
            rng.shuffle(order)
            shape = balanced(order)
            t = Tree(shape, cols, weights)
            assert t.root.maxsyn == 1 << shape_width(cols, shape)
            count += proof_intervals(t, truth(cols, weights))
    print("further endpoints", count)


if __name__ == "__main__":
    tests_width()
    tests_width(sparse=True)
    examples("--physical" in sys.argv)
