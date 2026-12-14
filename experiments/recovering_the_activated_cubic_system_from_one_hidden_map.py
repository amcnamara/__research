"""Read the fixed polar family from one binary quadratic coefficient matrix.

Each row is an integer with bit 0 constant, then N linear coefficients,
then the N by N symmetric zero-diagonal polar matrix (row major).
The chart uses no variable labels, activation masks or reference polynomials.
"""
from dataclasses import dataclass
from itertools import combinations
from math import comb


def bits(x):
    while x:
        low = x & -x
        yield low.bit_length()-1
        x ^= low


def dot(x, y):
    return (x & y).bit_count() & 1


def values(rows, point):
    return sum(dot(r, point) << i for i, r in enumerate(rows))


def combine(rows, mask):
    y = 0
    for i in bits(mask):
        y ^= rows[i]
    return y


class Span:
    def __init__(self, rows):
        self.pivots = {}
        self.null = []
        for i, x in enumerate(rows):
            if not x:
                self.null.append(1 << i)
                continue
            k = 1 << i
            while x:
                j = x.bit_length()
                if j not in self.pivots:
                    self.pivots[j] = (x, k)
                    break
                u, v = self.pivots[j]
                x ^= u
                k ^= v
            if not x:
                self.null.append(k)

    @property
    def basis(self):
        return [x for x, _ in self.pivots.values()]

    def solve(self, x):
        k = 0
        while x:
            j = x.bit_length()
            if j not in self.pivots:
                raise ValueError("target outside image")
            u, v = self.pivots[j]
            x ^= u
            k ^= v
        return k

    def residue(self, x):
        for j in sorted(self.pivots, reverse=True):
            if (x >> (j-1)) & 1:
                x ^= self.pivots[j][0]
        return x


def solver(N, rows):
    return Span(values(rows, 1 << j) for j in range(N))


def wedge(N, a, b):
    return sum(b << (j*N) for j in bits(a)) ^ sum(a << (j*N) for j in bits(b))


def multiply(N, a, b):
    """The two affine factors use bit 0 as the constant."""
    x, y = a >> 1, b >> 1
    return ((wedge(N, x, y) << (N+1)) ^ ((x & y) << 1) ^
            (a if b & 1 else 0) ^ (b if a & 1 else 0) ^ (a & b & 1))


def point(N, x):
    tri = sum((x & ((1 << i)-1)) << (i*N) for i in bits(x))
    return (tri << (N+1)) | (x << 1) | 1


def row_at(P, N, j):
    return (P >> (N*j)) & ((1 << N)-1)


def contract(P, N, v):
    y = 0
    for i in bits(v):
        y ^= row_at(P, N, i)
    return y


def support(N, polars):
    # Take a basis in each coordinate direction first to avoid storing
    # large combination masks for a very redundant spanning list.
    space = []
    for i in range(N):
        space = Span(space+[row_at(P, N, i) for P in polars]).basis
    return space


def derived(rows, images):
    return [combine(rows, code) for code in Span(images).null]


def restrict(N, f, r, j, t):
    # Project v onto r(v)=t by changing just bit j.
    factor = ((row_at(f >> (N+1), N, j) << 1) | ((f >> (j+1)) & 1))
    return f ^ multiply(N, (r << 1) | t, factor)


def inside(N, H, L, P):
    """All v in H with l wedge v in P for every l in L."""
    C = list(H)
    for w in L:
        C = derived(C, (P.residue(wedge(N, w, x)) for x in C))
    return C


def fixed_size(N):
    n = 3
    while 3+n+comb(n, 2)+9*comb(n, 3) < N:
        n += 1
    if N != 3+n+comb(n, 2)+9*comb(n, 3):
        raise ValueError("bad number of coordinates")
    return n


@dataclass
class Layer:
    N: int
    rows: list
    directions: list
    image: Span

    @classmethod
    def make(cls, N, rows, fixed):
        # On fixing these covectors the layer is affine with fixed linear
        # part. Record it by differences, including Boolean square terms.
        directions = solver(N, fixed).null
        image = Span(values(rows, point(N, v) ^ 1) for v in directions)
        if len(image.pivots) != len(rows):
            raise ValueError("loss of independent outputs")
        return cls(N, rows, directions, image)

    def update(self, x):
        rhs = values(self.rows, point(self.N, x))
        return x ^ combine(self.directions, self.image.solve(rhs))


@dataclass
class Chart:
    N: int
    n: int
    rows: list
    center: int
    offset: int
    variables: list
    pins: Span
    required: int
    layers: tuple
    affine: list
    stats: dict

    def project(self, x):
        return values(self.variables, x)

    def complete(self, t):
        if t < 0 or t >= 1 << self.n:
            raise ValueError("bad old point")
        x = self.pins.solve(self.required ^ t)
        for layer in self.layers:
            x = layer.update(x)
        return x

    def verify(self, x):
        return 0 <= x < 1 << self.N and not values(self.rows, point(self.N, x))

    def lift(self, t):
        x = self.complete(t)
        if not self.verify(x):
            raise ValueError("not a common zero")
        return x

    def cubics(self):
        # Coefficients indexed by square-free old masks through size three.
        masks, images = [], {}
        for d in range(4):
            for choice in combinations(range(self.n), d):
                mark = sum(1 << i for i in choice)
                y = values(self.affine, point(self.N, self.complete(mark)))
                sub = mark
                while sub:
                    sub = (sub-1) & mark
                    y ^= images[sub]
                images[mark] = y
                masks.append(mark)
        return tuple(masks), tuple(sum(((images[m] >> i) & 1) << j
                                       for j, m in enumerate(masks))
                                   for i in range(len(self.affine)))


def recover(N, rows):
    n = fixed_size(N)
    rows = list(rows)
    if any(not isinstance(f, int) or f < 0 or f.bit_length() > 1+N+N*N for f in rows):
        raise ValueError("malformed binary coefficient string")
    rows = Span(rows).basis
    if len(rows) != N-1+comb(n, 2)+comb(n, 3):
        raise ValueError("wrong equation count")
    polars = [f >> (N+1) for f in rows]
    ranks = [len(Span(row_at(P, N, i) for P in polars).pivots) for i in range(N)]
    r = sum(1 << i for i, rank in enumerate(ranks) if rank >= N-2)
    if not r:
        raise ValueError("missing center")
    j = next(bits(r))
    zero = [restrict(N, f, r, j, 0) for f in rows]
    desc = [f >> (N+1) for f in zero]
    P = Span(desc)
    central = [combine(rows, w) for w in P.null]
    if len(central) != N-2:
        raise ValueError("wrong star size")
    affine = [Span(restrict(N, f, r, j, t) for f in central).basis for t in (0, 1)]
    t = min((0, 1), key=lambda b: len(affine[b]))
    if len(affine[1-t]) != N-2 or len(affine[t]) >= N-2:
        raise ValueError("center sides not separated")
    H = support(N, P.basis)
    carrier = Span(H+[r])
    lift = derived(rows, (carrier.residue(row_at(Q, N, j)) for Q in polars))
    structural = Span(restrict(N, f, r, j, t) for f in lift).basis
    if len(structural) != len(P.pivots):
        raise ValueError("noncentral section failed")
    # The kernel of the star endpoints is the b-direction.
    d, = solver(N, [r]+[row_at(f >> (N+1), N, j) for f in central]).null
    forms = [f >> (N+1) for f in structural]
    a, = Span(contract(Q, N, d) for Q in forms).basis
    D = inside(N, H, [a], P)
    if len(D) != 2:
        raise ValueError("anchor not a plane")
    anchor = combine(structural, Span(forms).solve(wedge(N, *D)))
    anchor_pins = solver(N, D)
    target, = [h for h in range(4) if not dot(anchor, point(N, anchor_pins.solve(h)))]
    normal = [point(N, w) ^ 1 for w in solver(N, H).null]
    keep = derived(structural, (contract(f >> (N+1), N, d) |
                               (values(normal, f) << N) for f in structural))
    L = support(N, [f >> (N+1) for f in keep])
    X = inside(N, H, L, P)
    if len(L) != n-1 or len(X) != n or len(keep) != comb(n-1, 2):
        raise ValueError("wrong hidden clique")
    # Fixed pairs now determine H. Directions perpendicular to H
    # affect only the remaining independent outputs of the structural rows.
    fixed = X+D+[r]
    first = Layer.make(N, keep, fixed)
    outside = Span(values(normal, f) for f in structural)
    second_rows = [combine(structural, k) for _, k in outside.pivots.values()]
    if len(second_rows) != comb(n, 3)+n-1:
        raise ValueError("wrong free outputs")
    second = Layer.make(N, second_rows, H+[r])
    stats = dict(ranks=tuple(ranks), sizes=tuple(map(len, affine)), carrier=len(H),
                 clique=len(L), layers=(len(first.rows), len(second.rows)),
                 slack=len(second.image.null))
    return Chart(N, n, rows, r, t, X, solver(N, fixed),
                 (target << n) | (t << (n+2)), (first, second), affine[t], stats)


def on_cubics(masks, t):
    return sum(1 << j for j, m in enumerate(masks) if t & m == m)


def bounded_word(chart, budget):
    """Tests on the recovered relation, with an explicit refusal outcome.

    A NO on this interface requires the generating promise.
    """
    masks, rows = chart.cubics()
    affine = derived(rows, [row >> (chart.n+1) for row in rows])
    pins = solver(chart.n, [row >> 1 for row in affine])
    try:
        seed = pins.solve(values(affine, 1))
    except ValueError:
        return "NO", None, 0
    width = 1 << len(pins.null)
    if width > budget:
        return "OPEN", None, width
    for code in range(width):
        t = seed ^ combine(pins.null, code)
        if not values(rows, on_cubics(masks, t)):
            return "YES", chart.lift(t), width
    return "NO", None, width
