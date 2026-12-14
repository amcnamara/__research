"""Change a supplied binary tree of amplitudes using only its factors and the
new leaf grouping. Exact rational arithmetic for the real-valued tests.
Dense vectors, entangled-pair data and Schmidt ranks are test oracles only.
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from random import Random
import sys

from compressing_many_dense_sign_phases_under_a_true_state_tail_bound import (
    fwht, isolated, mesh, mul, rounded, score, span, tr, unit, verifier,
)


def balanced(xs):
    if len(xs) == 1:
        return xs[0]
    m = len(xs)//2
    return balanced(xs[:m]), balanced(xs[m:])


@lru_cache(None)
def mask(t):
    if isinstance(t, int):
        return 1 << t
    return mask(t[0]) | mask(t[1])


def nodes(t):
    if not isinstance(t, int):
        for u in t:
            yield from nodes(u)
    yield t


def join(x, y):
    if x is None or y is None:
        return y if x is None else x
    return x, y


def replace(t, src, dst):
    if mask(t) == mask(src):
        assert t == src
        return dst
    if not mask(t) & mask(src):
        return t
    return tuple(replace(x, src, dst) for x in t)


def moves(s, u):
    """Local changes as (old top, new top, tips, newly joined cuts).
    An unchanged grouping at a mixed node can also refresh child bases.
    """
    assert mask(s) == mask(u)
    if isinstance(u, int):
        assert s == u
        return
    left, right = map(mask, u)

    def split(x):
        if not mask(x) & right:
            return x, None
        if not mask(x) & left:
            return None, x
        a, b = yield from split(x[0])
        c, d = yield from split(x[1])
        low, high = join(a, c), join(b, d)
        tips = tuple(v for v in (a, b, c, d) if v is not None)
        new = tuple((v, g) for v, g in ((low, left), (high, right)) if v not in tips)
        yield (join(a, b), join(c, d)), (low, high), tips, new
        return low, high

    low, high = yield from split(s)
    yield from moves(low, u[0])
    yield from moves(high, u[1])


def plan(s, u):
    """Audit every stored cut and the two multiplicity ledgers."""
    old, target = [tuple(map(mask, nodes(t))) for t in (s, u)]
    assert len(set(old)) == len(set(target)) == 2*mask(s).bit_count()-1
    assert mask(s) == mask(u)
    pairs = {x & y for x in old for y in target}
    seen = set()
    usage = Counter()
    target_use = Counter()
    t = s
    for before, after, tips, new in moves(s, u):
        x = next(x for x in old if x & mask(before) == mask(before))
        t = replace(t, before, after)
        assert all(mask(v) in pairs for v in nodes(t))
        for v, y in new:
            assert x & y == mask(v) and (x, y) not in seen
            seen.add((x, y))
            usage[x] += 1
            target_use[y] += 1
        yield t, before, after, tips, new
    assert t == u
    assert all(usage[x] <= max(0, x.bit_count()-2) for x in old)
    assert all(target_use[y] <= y.bit_count()-1 for y in target)


def kron(a, b):
    return [[x*y for x in row for y in r] for row in a for r in b]


def width(k, t):
    return len(k[mask(t)][0])


def fuse(axis, coords, k):
    j = 0
    for v in axis:
        j = j*width(k, v) + coords[v]
    return j


def reroute(k, before, after, tips):
    """One exact block contraction, retaining the upward leg."""
    old, new = [tuple(x for x in nodes(t) if x in tips) for t in (before, after)]
    assert set(old) == set(new) == set(tips) and len(tips) <= 4

    def combine(t):
        if t in tips:
            return unit(width(k, t))
        return mul(kron(combine(t[0]), combine(t[1])), k[mask(t)])

    core = combine(before)
    axes = [range(width(k, x)) for x in new]
    permuted = [core[fuse(old, dict(zip(new, v)), k)] for v in product(*axes)]
    for x in before:
        if x not in tips:
            del k[mask(x)]
    for x in after:
        if x not in tips:
            k[mask(x)] = unit(width(k, x[0])*width(k, x[1]))
    k[mask(after)] = permuted


def enlarged(k, t, pins=None):
    if isinstance(t, int):
        if pins is not None and t in pins:
            return [[1-pins[t], 0], [0, pins[t]]]
        return unit(2)
    return kron(inside(k, t[0], pins), inside(k, t[1], pins))


def inside(k, t, pins=None):
    a = k[mask(t)]
    return mul(tr(a), mul(enlarged(k, t, pins), a))


def outside(k, t, v):
    """Gram from every part outside v, with all prior changes included."""
    z = [[F(1)]]
    while t != v:
        a = k[mask(t)]
        c = mul(mul(a, z), tr(a))
        l, r = t
        nr = width(k, r)
        if mask(v) & mask(l):
            t = l
            g = inside(k, r)
            def ix(i, j):
                return i*nr+j
        else:
            t = r
            g = inside(k, l)
            def ix(i, j):
                return j*nr+i
        pairs = [(i, j, m) for i, row in enumerate(g) for j, m in enumerate(row) if m]
        inds = range(width(k, t))
        z = [[sum(m*c[ix(i, b)][ix(j, d)] for b, d, m in pairs)
              for j in inds] for i in inds]
    return z


def compress(k, t, v, tau, stats):
    """Only v and its parent change. The parent need not be canonical."""
    a = k[mask(v)]
    p = next(x for x in nodes(t) if not isinstance(x, int) and v in x)
    g = enlarged(k, v)
    c = mul(mul(a, outside(k, t, v)), tr(a))
    b, h = span(g, c, tau, stats)
    k[mask(v)] = b
    gram = mul(tr(b), mul(g, b))
    assert all(sum(abs(y-(i == j)) for j, y in enumerate(row)) <= 3*tau*tau/256
               for i, row in enumerate(gram))
    change = kron(*(mul(h, a) if w == v else unit(width(k, w)) for w in p))
    k[mask(p)] = mul(change, k[mask(p)])
    stats["cuts"] += 1


def convert(k, s, u, tau, stats, audit=None):
    """A locally rounded conversion with a common input scale near one."""
    k = dict(k)
    assert set(k) == set(map(mask, nodes(s))) and width(k, s) == 1
    assert F(1, 4) <= inside(k, s)[0][0] <= 4
    for x in nodes(s):
        if x != s:
            compress(k, s, x, tau, stats)
    t = s
    for newtree, before, after, tips, new in plan(s, u):
        if audit:
            prev = audit(k, t)
        reroute(k, before, after, tips)
        t = newtree
        assert set(k) == set(map(mask, nodes(t)))
        if audit:
            assert prev == audit(k, t)
        stats["moves"] += 1
        stats["raw"] = max(stats["raw"], *(width(k, x) for x in nodes(t)))
        for x, _ in new:
            compress(k, t, x, tau, stats)
        stats["bond"] = max(stats["bond"], *(width(k, x) for x in nodes(t)))
    assert t == u and F(1, 4) <= inside(k, u)[0][0] <= 4
    return k


def quantile(k, t, z):
    """Prefix quantile for the integer order of original wire masks."""
    mass = inside(k, t)[0][0]
    z *= mass
    out = 0
    pins = {}
    for j in sorted((x for x in nodes(t) if isinstance(x, int)), reverse=True):
        pins[j] = 0
        m = inside(k, t, pins)[0][0]
        if z >= m:
            pins[j] = 1
            out |= 1 << j
            z -= m
    assert 0 <= z < inside(k, t, pins)[0][0]
    return out

def amplitudes(k, t):
    """Dense reference, using the given bit names instead of a traversal order."""
    def visit(v):
        core = k[mask(v)]
        if isinstance(v, int):
            return {0: core[0], 1 << v: core[1]}
        a, b = map(visit, v)
        cols = tr(core)
        return {x | y: [sum(u*w*z for (u, w), z in zip(product(r, s), col) if u and w and z)
                        for col in cols] for x, r in a.items() for y, s in b.items()}
    tab = visit(t)
    return [tab[i][0] for i in range(len(tab))]


def bell_edges(t):
    return tuple(i for i in range((mask(t).bit_length()+1)//2)
                 if (mask(t) >> (i*2) & 3) in (1, 2))


def bell_state(t):
    # Use only to generate a supplied signed tensor network for the old layout.
    n = mask(t).bit_length()
    assert n % 4 == 0 and mask(t) == (1 << n)-1
    k = {}
    for v in nodes(t):
        if isinstance(v, int):
            a = unit(2)
            if v == 0:
                a[1][1] = -1
        else:
            l, r = map(bell_edges, v)
            boundary = bell_edges(v)
            a = []
            for x in product(range(2), repeat=len(l)):
                for y in product(range(2), repeat=len(r)):
                    row = [0]*(1 << len(boundary))
                    vals = dict(zip(l+r, x+y))
                    if all(vals[j] == bit for j, bit in zip(l, x)):
                        u = 0
                        for i in boundary:
                            u = 2*u+vals[i]
                        row[u] = F(1, 1 << (n//4)) if v == t else F(1)
                    a.append(row)
        k[mask(v)] = a
    return k


def flip_and_read(k, t):
    """Multiply the width-two OR sign then apply one Hadamard on each site."""
    out = {}
    for v in nodes(t):
        core = k[mask(v)]
        if isinstance(v, int):
            out[mask(v)] = [
                [y for x in core[0] for y in (x, 0)],
                [y for x in core[1] for y in (0, x)]]
        else:
            a = []
            for i, b, j, c in product(range(width(k, v[0])), range(2),
                                      range(width(k, v[1])), range(2)):
                row = core[i*width(k, v[1])+j]
                if v == t:
                    a.append([row[0]*(1 if b|c else -1)])
                else:
                    a.append([z if e == (b|c) else 0 for z in row for e in range(2)])
            out[mask(v)] = a
    learned = SignTable(t, isolated(mask(t).bit_count(), 0), lambda _: (0,))
    assert learned.phase(k) == out
    for j in range(mask(t).bit_length()):
        out[1 << j] = mul([[1, 1], [1, -1]], out[1 << j])
    return out


def stats():
    return dict(raw=0, bond=0, discarded=0, lost=0, power=0, cuts=0, moves=0)


def crossings():
    for n in (16, 32, 64, 128):
        a = list(range(n))
        a[1], a[n//2] = a[n//2], a[1]
        order = [0, 1, n//4, n//4+1] + list(range(4, n//4))
        order += [2, 3] + list(range(n//4+2, n//2))
        b = [j for i in order for j in (2*i, 2*i+1)]
        i, j = b.index(3), b.index(4)
        b[i], b[j] = 4, 3
        x, y = map(balanced, (a, b))
        geometry(x, y)


def geometry(x, y):
    def peaks(t):
        return max(1 << len(bell_edges(v)) for v in nodes(t))
    n = mask(x).bit_count()
    bad = balanced(list(range(0, n, 2))+list(range(1, n, 2)))
    assert peaks(x) == peaks(y) == 4 and peaks(bad) == 1 << (n//2)
    peak, cuts, moves_count = 0, 2*n-2, 0
    for t, _, _, _, new in plan(x, y):
        moves_count += 1
        peak = max(peak, peaks(t))
        cuts += len(new)
    assert peak == 16 and cuts <= (2*n-2)*n
    print("geometry", n, (4, 4), peak, peaks(bad), moves_count, cuts)


def measured(k, t, truth, files):
    """Compare all probabilities, conditional draws and original verified mass."""
    p = flip_and_read(k, t)
    truth = fwht([-truth[0]]+truth[1:])
    def law(a):
        d = F(sum(z*z for z in a))
        return {j: z*z/d for j, z in enumerate(a)}
    exact = law(truth)
    seen = law(amplitudes(p, t))
    tv = sum(abs(z-seen[j]) for j, z in exact.items())/2
    hit = score(exact, files)
    assert all(abs(a-b) <= tv for a, b in zip(hit, score(seen, files)))
    for j in range(8):
        q = F(2*j+1, 16)
        word = quantile(p, t, q)
        assert 0 <= q - sum(seen[i] for i in range(word)) < seen[word]
    return tv, hit


def full(files):
    x = (((0,6),((2,3),(4,5))), ((1,7),((8,9),(10,11))))
    y = (((2,4),((0,1),(6,7))), ((3,5),((8,9),(10,11))))
    geometry(x, y)
    k = bell_state(x)
    truth = amplitudes(k, x)
    assert all(z == (F(1-2*(i & 1), 8) if i >> 1 & 1365 == i & 1365 else 0)
               for i, z in enumerate(truth))
    info = stats()
    p = convert(k, x, y, F(1, 2**20), info)
    assert amplitudes(p, y) == truth
    tv, hit = measured(p, y, truth, files)
    print("signed", info, "TV", float(tv), "hit", hit)
    assert info["bond"] == 16 and tv == 0 and hit == [F(121,1024), F(121,512), 0]


def smooth(files):
    # No simultaneous small direction in either original tree.
    # The compound tail first occurs at the newly joined cut {1,3}.
    s, u = (0,(1,(2,3))), (2,(3,(0,1)))
    q = F(1, 4096)
    k = bell_state(s)
    for j in (0, 2):
        k[1 << j][1][1] *= q
    k[mask(s)] = [[2*z/(1+q*q) for z in row] for row in k[mask(s)]]
    truth = amplitudes(k, s)
    assert truth[0] == 1/(1+q*q) and truth[15] == -q*q/(1+q*q)
    assert inside(k, s) == [[1]]
    record = []

    def logged(state, t):
        r = amplitudes(state, t)
        record.append((info["cuts"], info["discarded"], r))
        return r

    info = stats()
    tau = F(1, 2**18)
    p = convert(k, s, u, tau, info, logged)
    assert record[0][:2] == (6, 0) and record[4][:2] == (7, 1)
    assert abs(record[0][2][15]) > q*q/2 and record[4][2][15] == 0
    assert next(mask(a) for _, _, _, _, new in plan(s, u) for a, _ in new) == 10
    assert info["discarded"] == 2
    for i in range(7):
        p = convert(p, u, s, tau, info, amplitudes)
        s, u = u, s
    tv, hit = measured(p, u, truth, files)
    print("perturbed", info["moves"], info["cuts"], info["discarded"],
          float(info["lost"]), float(tv), list(map(float, hit)))
    assert 0 < tv < F(12, 10**11)
    assert hit[0] == hit[1] > F(1, 20) and hit[-1] == 0
    assert info["discarded"] == 16 and info["cuts"] == 72


def general():
    # Arbitrary signed, noncanonical cores. Check all intermediate local
    # contractions before rounding against a fresh dense evaluation.
    rng = Random(713)
    count = 0
    for n in range(3, 6):
        old = list(range(n))
        rng.shuffle(old)
        s = balanced(old)
        new = list(range(n))
        rng.shuffle(new)
        u = new.pop()
        for j in new:
            u = (u, j)
        k = {}
        for t in nodes(s):
            m = 2 if isinstance(t, int) else width(k, t[0])*width(k, t[1])
            b = 1 if t == s else rng.choice((2, 3))
            k[mask(t)] = [[F(rng.choice((-3, -2, 1, 2))) for _ in range(b)] for _ in range(m)]
        z = inside(k, s)[0][0]
        assert z > 0
        k[mask(s)] = [[rounded([x], z, mesh(2**55))[0]] for (x,) in k[mask(s)]]
        truth = amplitudes(k, s)
        info = stats()
        p = convert(k, s, u, F(1, 4096), info, amplitudes)
        error = sum((x-y)**2 for x, y in zip(truth, amplitudes(p, u)))
        assert error <= (info["cuts"] * F(8, 4096))**2
        count += info["moves"]
    print("general local contractions", count)


class SignTable:
    """A sign phase on the new tree. Exterior tests use the already
    computed representatives of disjoint subtrees, even on zero-amplitude rows.
    """
    def __init__(self, t, score_function, draws, refresh=True):
        self.t = t
        self.reps, self.table, self.panels = {}, {}, {}
        active = set()
        for v in nodes(t):
            if isinstance(v, int):
                candidates = [0, mask(v)]
            else:
                a, b = v
                active.difference_update(v)
                candidates = [x | y for x in self.reps[a] for y in self.reps[b]]
            if v == t:
                self.table[v] = tuple(score_function(x) for x in candidates)
                return
            panel = []
            for z in draws(v):
                u = z & ~mask(v)
                if refresh:
                    for done in active:
                        i = self.index(done, z)
                        assert not (mask(done) & mask(v))
                        u = (u & ~mask(done)) | self.reps[done][i]
                panel.append(u)
            self.panels[v] = tuple(panel)
            ids, reps, row = {}, [], []
            for x in candidates:
                key = tuple(score_function(x | u) for u in panel)
                if key not in ids:
                    ids[key] = len(reps)
                    reps.append(x)
                row.append(ids[key])
            self.table[v] = tuple(row)
            self.reps[v] = tuple(reps)
            active.add(v)

    def index(self, v, x):
        if isinstance(v, int):
            j = x >> v & 1
        else:
            a, b = v
            j = self.index(a, x)*len(self.reps[b])+self.index(b, x)
        return self.table[v][j]

    def phase(self, k):
        """Form the tensor product with the deterministic transitions."""
        out = {}
        for v in nodes(self.t):
            a, rule = k[mask(v)], self.table[v]
            if isinstance(v, int):
                pairs = ((a[i], rule[i]) for i in range(2))
            else:
                left, right = v
                w = width(k, right)
                d = len(self.reps[right])
                pairs = ((a[i*w+j], rule[b*d+c]) for i, b, j, c in product(
                    range(width(k, left)), range(len(self.reps[left])),
                    range(w), range(d)))
            if v == self.t:
                out[mask(v)] = [[row[0]*value] for row, value in pairs]
            else:
                labels = range(len(self.reps[v]))
                out[mask(v)] = [[z if r == value else 0 for z in row for r in labels]
                                for row, value in pairs]
        return out


def sibling(files):
    from sampling_dense_quadratic_signs_with_few_real_directions import Quadratic

    # Start with |11+> in a different grouping. Global scale is immaterial.
    s, u = (0, (2, 1)), ((0, 1), 2)
    k = {mask(v): [[F(1)]] for v in nodes(s)}
    k[1] = [[0], [1]]
    k[2] = [[0], [1]]
    k[4] = [[F(3, 4)], [F(3, 4)]]
    p = convert(k, s, u, F(1, 4096), stats())
    sign = Quadratic(((0,1,0), (1,0,0), (0,0,0)), (-3,-3,6), -1, False)
    assert all(sign.score(i) == 4*((i & 1) + (i >> 1 & 1) + (i & 1)*(i >> 1 & 1)
                                    - 3*(i >> 2 & 1)) for i in range(8))

    def exact(_):
        # Each panel contains both equiprobable input words before projection.
        rows = [quantile(p, u, F(j, 4)) for j in (1, 3)]
        assert rows == [3, 7]
        return rows

    for refresh in (False, True):
        d = SignTable(u, sign, exact, refresh)
        assert d.panels[1] == ((0, 4) if refresh else (1, 5))
        assert len(d.reps[1]) == 1+int(refresh)
        outgoing = d.phase(p)
        assert amplitudes(outgoing, u) == [a*d.index(u, i)
                                            for i, a in enumerate(amplitudes(p, u))]
        outgoing[4] = mul([[1, 1], [1, -1]], outgoing[4])
        word, = (j for j, a in enumerate(amplitudes(outgoing, u)) if a)
        assert word == (7 if refresh else 3)
        hit = score({word ^ 6: F(1)}, files)
        print("siblings", refresh, d.panels[1], word, hit)
        assert hit == [int(refresh), int(refresh), 0]


if __name__ == "__main__":
    crossings()
    general()
    files = verifier("--physical" in sys.argv)
    sibling(files)
    smooth(files)
    full(files)
