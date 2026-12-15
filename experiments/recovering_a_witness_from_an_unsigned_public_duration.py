"""One trial of conditional extraction from an unsigned elapsed-time signal.

A receiver needs the exposed proper clauses, a bounded simulator of the
proposed timer, a legal source transformation, and known polynomial bounds.
No universal timer is assumed implemented here. The actual public signed
replay supplies a deterministic circuit statistic on a restricted family.
"""
from dataclasses import dataclass
from fractions import Fraction

from forced_public_choices_in_two_activation_halves import ternary
from naming_a_multiparty_dnf_term_in_public_clause_activations import public_rows, verify
from one_activation_body_for_all_hashes_and_parity_masks import Alphabet, HashBody, parity
from reading_a_surviving_bit_by_splitting_public_multiplication_maps import header, support


def ok(clauses, x):
    return all(any((x >> (abs(v)-1) & 1) ^ (v < 0) for v in c) for c in clauses)


def scoped(n, clauses, equations):
    """Canonical proper encoding of the selected affine constraints."""
    rows = set(clauses)
    last = n
    for eq in equations:
        names = [i+1 for i in support(eq >> 1)]
        if not names and not eq & 1:
            continue
        while len(names) > 3:
            last += 1
            rows.update(parity_gate([*names[:2], last], 0, last))
            names[:2] = [last]
        rows.update(parity_gate(names, eq & 1, last))
    return last, sorted(rows)


def parity_gate(names, b, n):
    for bad in range(1 << len(names)):
        if parity(bad) != b:
            row = tuple(-i if bad >> j & 1 else i for j, i in enumerate(names))
            yield from ternary(row, n)


def product_gate(t, a, b, n):
    yield tuple(sorted((t,-a,-b), key=abs))
    yield from ternary((-t, a), n)
    yield from ternary((-t, b), n)


def bound(n):
    return max(3, n.bit_length()**2-1)


def short_list(field, t, w):
    """Parity in the first bit need not be odd. Leave one place for zero."""
    if not w:
        return []
    ans = field.unpack(w | 1, t)
    if not ans:
        return []
    if not w & 1:
        ans = sorted(set(ans) ^ {0})
    return ans


@dataclass
class Chart:
    n: int
    clauses: tuple
    length: int
    rows: tuple
    pair: bool
    project: object

    def check(self, x):
        return 0 <= x < 1 << self.n and ok(self.clauses, x)

    def decode(self, mode, *, mask=False):
        """Return only checked original words. Decoding is input-only."""
        if mode == 0:
            return []
        if self.pair:
            # R uses (1,y). The mask block uses (E(y),1) for each y.
            w = mode & ((1 << (self.length+1))-1)
            lo = (w >> 1) & ((1 << self.n)-1)
            x = lo if w & 1 else (w >> (self.n+2))
            return [x] if self.check(x) else []
        if mask:
            f = Alphabet(self.length)
            t = bound(self.length)
            if mode >> (1+t*f.degree) != mode & 1:
                return []
            full = short_list(f, t, mode & ((1 << (1+t*f.degree))-1))
            # The projection applied to (1,y) returns the old tag.
            old = [self.project(1+2*y) >> 1 & ((1 << (self.n+1))-1)
                   for y in full if y < 1 << self.length and ok(self.rows, y)]
        else:
            old = short_list(Alphabet(self.n+1), bound(self.n+1), self.project(mode))
        return [x for x in {w & ((1 << self.n)-1) for w in old} if self.check(x)]


def pair_chart(n, clauses, *, bare=False):
    """The bare control deliberately removes the product names."""
    rows = set(clauses)
    last = n+1
    if not bare:
        last += n
        for i in range(1,n+1):
            rows.update(product_gate(n+1+i, n+1, i, last))
    return Chart(n, tuple(clauses), last, tuple(sorted(rows)), True, None)


def power_chart(n, clauses):
    """Append a free bit and make its entire inner tag a known linear projection.

    At three payload bits use the smaller complete squarefree monomial chart.
    Above that size pin the ordinary public body to a disabled zero query.
    """
    r = n+1
    if r == 4:
        names = sorted(range(1, 1 << r), key=lambda x: (x.bit_count(),x))
        loc = {x:i+1 for i,x in enumerate(names)}
        rows = set(clauses)
        for v in names[r:]:
            p = v & -v
            rows.update(product_gate(loc[v],loc[p],loc[v-p],len(names)))
        f = Alphabet(r)
        table = [f.tag(x, bound(r)) for x in range(1 << r)]
        for j in range(r):
            for z in range(1 << r):
                if z >> j & 1:
                    table[z] ^= table[z ^ (1 << j)]

        def project(mode):
            a = table[0] if mode & 1 else 0
            for i in support(mode >> 1):
                a ^= table[names[i]]
            return a

        return Chart(n, tuple(clauses), len(names), tuple(sorted(rows)), False, project)

    p = HashBody(r, clauses)
    rows = set(p.base)
    for i in range(1,p.mark+1):
        rows.update(ternary((-i,),p.n))
    # The AND gates with a mask argument identify the signed tag positions,
    # including repeated, complemented and constant arguments.
    ports = [op[2] for op in p.ops if op[0] == "and" and p.start < op[1] <= p.start+p.D]
    assert len(ports) == p.D and ports[0] == p.const

    def project(mode):
        return sum((((mode >> abs(j)) & 1) ^ ((mode & 1) if j < 0 else 0)) << i
                   for i,j in enumerate(ports))

    return Chart(n, tuple(clauses), p.n, tuple(sorted(rows)), False, project)


class Axis:
    """All probes change one legal row or the whole mask and its polarity."""
    def __init__(self, chart, body, data, i):
        self.chart = chart
        self.body = body
        self.data = data
        self.i = i
        self.mask = (i == body.q-1)
        self.d = 1+(body.D if self.mask else body.names)

    def history(self, y):
        assert 0 <= y < 1 << self.d
        u, v, A, h, z = self.data
        if self.mask:
            h, z = y & ((1 << self.body.D)-1), y >> self.body.D
        else:
            A = list(A)
            A[self.i] = y
        return self.body.history(u,v,A,h,z)

    def yield_words(self, mode):
        return self.chart.decode(mode, mask=self.mask)


def walsh(a):
    a = list(a)
    i = 1
    while i < len(a):
        for j in range(0,len(a),2*i):
            for k in range(j,j+i):
                u, v = a[k], a[k+i]
                a[k], a[k+i] = u+v, u-v
        i *= 2
    return a


def gl(axis, pulse, gain, rng):
    """List modes by shifted signs. gain is a positive rational at most one."""
    assert 0 < gain <= 1
    needed = 4*(axis.d+1)/Fraction(gain)**2
    count = (needed.numerator//needed.denominator+1).bit_length()
    points = [0]
    for _ in range(count):
        b = rng.getrandbits(axis.d)
        points += [x ^ b for x in points]
    heads = []
    for i in range(axis.d+1):
        flip = (1 << i) if i < axis.d else 0
        heads.append(walsh([0]+[pulse(axis.history(x ^ flip)) for x in points[1:]]))
    return {sum((1 << i) for i in range(axis.d) if heads[i][j]*s < 0)
            for j,s in enumerate(heads[-1]) if s}


def once(chart, simulate, cutoff, gain, rng):
    """One public trial. simulate(n,trials,cutoff) returns min(T,cutoff+1).

    All reader steps, including parsing, must be in T. Each replay is fresh.
    The simulator is a hypothesis. Capped execution requires no halting test.
    """
    p = HashBody(chart.length, chart.rows)
    data = (rng.getrandbits(p.width_bits),rng.getrandbits(p.width_bits),
            [rng.getrandbits(p.names+1) for _ in range(p.q-1)],
            rng.getrandbits(p.D),rng.getrandbits(1))
    axis = Axis(chart,p,data,rng.getrandbits(p.width_bits))
    key = rng.getrandbits((cutoff+1).bit_length())

    suffix = public_rows(p, None, (0,)*p.prefix)[0][p.mark:]
    def pulse(hist):
        # Only the history and marker change during one axis test.
        arms = tuple(tuple((i,1+x,1+x) for i,x in enumerate((*hist,b))) + suffix
                     for b in (0,1))
        dt = simulate(chart.length, arms, cutoff)
        assert 0 <= dt <= cutoff+1
        return (-1)**parity(dt & key)

    for mode in gl(axis,pulse,gain,rng):
        for x in axis.yield_words(mode):
            return x
    return None


def answer(n, trials, search, rng):
    """Restore the requested sign from a successful search or flip fairly."""
    p,hist,rows,h,z = header(n,trials)
    k, cs = scoped(n,p.source,rows)
    w = search(k, cs)
    if w is None or not 0 <= w < 1 << k or not ok(cs,w):
        return rng.getrandbits(1), None
    x = w & ((1 << n)-1)
    b = parity(h & p.field.tag(x,p.t)) ^ z
    assert verify(p,hist,b,trials[b],p.complete(hist,b,[x]))
    return b, x
