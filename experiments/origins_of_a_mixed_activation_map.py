"""Recognition certificates and origin equations for the fixed polar family.

The certificate verifier accepts arbitrary binary coefficient input.  The
origin equations apply to the enlarged family with a possible (a+1+r)
correction to each active row.  Outside that family they are a diagnostic.
"""
from dataclasses import dataclass
from itertools import combinations
from math import comb

from recovering_the_activated_cubic_system_from_one_hidden_map import (
    Span, bits, combine, contract, derived, fixed_size, multiply, on_cubics,
    point, recover, restrict, row_at, solver, support, values,
)


def synthesize(names, active, correction=()):
    """Canonical certificate rows. Only the controls use corrections."""
    N = len(names)
    n = fixed_size(N)
    a, b, r = names[:3]
    pairs = list(combinations(range(n), 2))
    triples = list(combinations(range(n), 3))
    keys = [()]+[(i,) for i in range(n)]+pairs+triples
    v = dict(zip(keys, [a]+names[3:-8*len(triples)], strict=True))
    active, correction = set(active), set(correction)
    if not correction <= active <= set(range(8*len(triples))):
        raise ValueError("bad activated slots")
    rows = [multiply(N, a, b) ^ 1]
    rows += [multiply(N, r, f) for f in v.values()]
    rows += [multiply(N, r, f) for f in names[-8*len(triples):]]
    for i in active:
        j, k = divmod(i, 8)
        for e in range(8):
            if e & k == k:
                rows[1+len(v)+i] ^= v[tuple(triples[j][u] for u in bits(e))]
        if i in correction:
            rows[1+len(v)+i] ^= a ^ r ^ 1
    rows += [v[i, j] ^ multiply(N, v[i,], v[j,]) for i, j in pairs]
    rows += [v[i, j, k] ^ multiply(N, v[i, j], v[k,]) for i, j, k in triples]
    return rows


def certifies(N, rows, names, active):
    """Check a complete legal chart, including the affine origin.

    Rank and containment test every coefficient (including the upper
    triangle and any otherwise ignored positions) in the physical basis.
    """
    rows, names, active = list(rows), list(names), list(active)
    if N < 18 or len(names) != N or not all(
            isinstance(x, int) and 0 <= x < 1 << (N+1) for x in names):
        return False
    if Span(x >> 1 for x in names).null:
        return False
    if not all(isinstance(i, int) for i in active):
        return False
    try:
        wanted = synthesize(names, active)
    except ValueError:
        return False
    if not all(isinstance(f, int) and 0 <= f and f.bit_length() <= 1+N+N*N
               for f in rows):
        return False
    public = Span(rows)
    return (len(public.basis) == len(wanted) and
            all(not public.residue(f) for f in wanted))


def shift(names, active, mask):
    """Translate every old bit, all its products and the slack indexing."""
    N = len(names)
    n = fixed_size(N)
    if not 0 <= mask < 1 << n:
        raise ValueError("not an old word")
    r = names[2]
    triples = list(combinations(range(n), 3))
    keys = [(i,) for i in range(n)]+list(combinations(range(n), 2))+triples
    slack = names[-8*len(triples):]
    v = dict(zip(keys, names[3:-len(slack)], strict=True))
    v[()] = 1 ^ r
    translated = list(names[:3])
    for scope in keys:
        f = 0
        for deleted in range(1 << len(scope)):
            if all(mask >> scope[k] & 1 for k in bits(deleted)):
                f ^= v[tuple(i for j, i in enumerate(scope) if not deleted >> j & 1)]
        translated.append(f)

    def index(i):
        return i ^ sum(((mask >> k) & 1) << j for j, k in enumerate(triples[i//8]))

    translated.extend(slack[index(i)] for i in range(len(slack)))
    return translated, {index(i) for i in active}


@dataclass
class OriginTest:
    chart: object
    a: int
    toggle: int
    syndrome: int
    minus_anchor: list

    def equations(self):
        masks, rows = self.chart.cubics()
        return masks, tuple(f ^ ((self.syndrome >> j) & 1) for j, f in enumerate(rows))

    def is_origin(self, x):
        # The linear part a is normalized to read one at a completed anchor.
        c = self.chart
        if not 0 <= x < 1 << c.N or values([c.center], x) != c.offset:
            return False
        if not values([self.a], x ^ c.complete(0)):
            return False
        return not values(self.minus_anchor, point(c.N, x))

    def full_origin(self, t):
        x = self.chart.complete(t) ^ self.toggle
        if not self.is_origin(x):
            raise ValueError("wrong origin reading")
        return x

    def readings(self, cap):
        """Finite control only. A large decision requires an external solver."""
        if 1 << self.chart.n > cap:
            raise ValueError("exhaustion cap")
        masks, rows = self.equations()
        return [x for x in range(1 << self.chart.n)
                if not values(rows, on_cubics(masks, x))]


def origin_test(N, rows):
    """The only input is the received map. No markings or names are needed."""
    c = recover(N, rows)
    r = c.center
    j = next(bits(r))
    restricted = [restrict(N, f, r, j, c.offset) for f in c.rows]
    images = Span(f >> (N+1) for f in restricted)
    stars = [combine(c.rows, m) for m in images.null]
    d, = solver(N, [r]+[row_at(f >> (N+1), N, j) for f in stars]).null
    contractions = [contract(f >> (N+1), N, d) for f in c.rows]
    a, = Span(contractions).basis
    minus_anchor = derived(c.rows, contractions)

    # The same pre-restriction filter as the parent, now without the anchor.
    carrier = Span(support(N, images.basis)+[r])
    clean = derived(minus_anchor, (carrier.residue(row_at(f >> (N+1), N, j))
                                   for f in minus_anchor))
    outputs = Span(restrict(N, f, r, j, c.offset) for f in clean).basis
    if len(outputs) != comb(c.n, 2)+comb(c.n, 3):
        raise ValueError("wrong nonanchor dimension")

    # Flip a and preserve every old bit and every product definition as a
    # function. First enter their common radical, then correct the constants.
    remaining = support(N, [f >> (N+1) for f in outputs])
    fixed = solver(N, [r, a]+c.variables+remaining)
    base = fixed.solve(2)

    def diff(z):
        return values(outputs, point(N, z) ^ 1)

    delta = Span(diff(z) for z in fixed.null)
    toggle = base ^ combine(fixed.null, delta.solve(diff(base)))
    syndrome = values(c.affine, point(N, toggle) ^ 1)
    return OriginTest(c, a, toggle, syndrome, minus_anchor)
