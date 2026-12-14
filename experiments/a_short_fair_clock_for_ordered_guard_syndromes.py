"""Pack independent binary selector monomials into Frobenius orbits.

This is a change to the random activities. The supplied order, forward
products, and witness rule are those of one_guard_readouts_by_binary_group_products.
None on an individual target is a miss.
"""

from functools import lru_cache
from secrets import randbits

from one_guard_readouts_by_binary_group_products import Algebra, Evaluation


@lru_cache(None)
def tower(d):
    """Binary field with a trace-one high basis bit, d a power of two."""
    if d <= 0 or d & (d - 1):
        raise ValueError("need a power-of-two extension degree")
    if d == 1:
        return int.__and__
    h = d // 2
    old = tower(h)
    beta = 1 << (h - 1)
    mask = (1 << h) - 1

    @lru_cache(8192)
    def multiply(x, y):
        if not x or not y:
            return 0
        if x == 1 or y == 1:
            return x * y
        a, b = x & mask, x >> h
        c, e = y & mask, y >> h
        # (a+bZ)(c+eZ), with Z^2 = Z + beta.
        ac = old(a, c)
        return (ac ^ old(beta, old(b, e))) | ((ac ^ old(a ^ b, c ^ e)) << h)

    return multiply


@lru_cache(16)
def normal(d):
    times = tower(d)
    u = 1 << (d - 1)
    basis = []
    for _ in range(d):
        basis.append(u)
        u = times(u, u)
    assert u == basis[0]
    return tuple(basis)


def parameters(m, extra=0):
    """Bits for error at most 2^(-2-extra) per feasible target.

    With extra equal to the number of output bits the same run lists
    every feasible target with joint failure at most 1/4.
    """
    if min(m, extra) < 0:
        raise ValueError("nonnegative sizes required")
    d = 1 << (2 * (m + extra) + 5).bit_length()
    w = ((1 << m) - 1) // d
    r = (w - 1).bit_length() + 2 + extra if w else 0
    assert d - r - 2 > r and w * (4 << extra) <= 1 << r
    return d, r


def point(d, r, seed):
    if not 0 <= seed < 1 << r or d - r - 2 <= r:
        raise ValueError("bad orbit parameters")
    # Unique longest cyclic run of zeros between the two fixed ones.
    B = normal(d)
    x = B[d - 1] ^ B[r]
    while seed:
        h = seed & -seed
        x ^= B[h.bit_length() - 1]
        seed ^= h
    return x


def squares(x, m, times):
    for _ in range(m):
        yield x
        x = times(x, x)


class TowerGroup(Algebra):
    def __init__(self, k, d):
        self.size = 1 << k
        self.q = 1 << d
        self.mul = tower(d)


class OrbitEvaluation(Evaluation):
    """One packed forward pass using a caller-selected seed.

    Use parameters(m,extra) for the exact seed width. The extension is
    constructed by doubling, never by scanning 2^d binary polynomials.
    """

    def __init__(self, rows, tests, seed, extra=0):
        self.rows = tuple(rows)
        self.tests = tuple(tests)
        m = len(self.rows)
        d, r = parameters(m, extra)
        if any(not 0 <= a < 1 << m or b not in (0, 1) for a, b in self.rows + self.tests):
            raise ValueError("bad affine form")
        if any(a & ((2 << j) - 1) for j, (a, _) in enumerate(self.rows)):
            raise ValueError("guard must read later bits only")
        group = self.group = TowerGroup(len(self.tests), d)
        self.target = sum((1 ^ b) << i for i, (_, b) in enumerate(self.tests))
        linked = [[] for _ in self.rows]
        for j, (a, _) in enumerate(self.rows):
            while a:
                bit = a & -a
                linked[bit.bit_length() - 1].append(j)
                a ^= bit
        self.out = group.delta()
        self.unit = []
        self.on = []
        p = point(d, r, seed)
        for i, t in enumerate(squares(p, m, group.mul)):
            col = sum(((a >> i) & 1) << j for j, (a, _) in enumerate(self.tests))
            u = group.delta(col)
            for j in linked[i]:
                u = group.convolution(u, self.unit[j])
            self.on.append(u)
            z = group.selector(u, t)
            self.unit.append(z)
            if self.rows[i][1]:
                self.out = group.convolution(self.out, z)


def evaluate(rows, tests, draw=randbits, *, extra=0):
    """Return the evaluation. Call .witness() or .witness(t) on its output."""
    _, r = parameters(len(rows), extra)
    return OrbitEvaluation(rows, tests, draw(r) if r else 0, extra)


def blocks(rows, tests, draw=randbits, *, width=None):
    """Logarithmic field degree with a linear number of random bits.

    The parent's search for a field is polynomial at logarithmic width.
    """
    m = len(rows)
    b = max(1, m.bit_length()) if width is None else width
    if b < 1:
        raise ValueError("positive block size required")
    size = min(m, b)
    total = sum((1 << min(size, m - i)) - 1 for i in range(0, m, b))
    d = max(1, (4 * total - 1).bit_length())
    times = Algebra(0, d).mul
    activities = [u for i in range(0, m, b) for u in squares(draw(d), min(size, m - i), times)]
    return Evaluation(rows, tests, activities, d)
