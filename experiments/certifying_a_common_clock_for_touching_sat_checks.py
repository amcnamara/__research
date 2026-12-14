"""Certify exact positive simultaneous times from a rational starting box.

Only Python integer arithmetic and fractions enter the decisions. All
intervals are closed, on the common grid 2^-340. A single duration affects
all three frequencies. Each column of the seed file is a whole schedule.
"""

from fractions import Fraction as F
from math import factorial, isqrt
from pathlib import Path


STEPS = 1134
SCALE = 1 << 340
HOT, COLD = F(3124503, 134217728), F(780069, 33554432)
ADJUST = ((0, 11, 246, 552, 553, 929), (0, 10, 39, 522, 562, 705))


def mul(a, b, c, d):
    ends = a*c, a*d, b*c, b*d
    return min(ends)//SCALE, -(-max(ends)//SCALE)


class Box:
    """Real and imaginary intervals, with positive real square roots and divisors."""

    __slots__ = ('a', 'b', 'c', 'd')

    def __init__(self, a, b, c=0, d=0):
        assert a <= b and c <= d
        self.a, self.b, self.c, self.d = a, b, c, d

    def __add__(self, other):
        q = box(other)
        return Box(self.a+q.a, self.b+q.b, self.c+q.c, self.d+q.d)

    __radd__ = __add__

    def __neg__(self):
        return Box(-self.b, -self.a, -self.d, -self.c)

    def __sub__(self, q):
        return self + (-q)

    def __rsub__(self, q):
        return -self + q

    def __mul__(self, other):
        if isinstance(other, int):
            if other < 0:
                return (-self)*(-other)
            return Box(self.a*other, self.b*other, self.c*other, self.d*other)
        q = box(other)
        a, b = mul(self.a, self.b, q.a, q.b)
        if self.c == self.d == q.c == q.d == 0:
            return Box(a, b)
        c, d = mul(self.c, self.d, q.c, q.d)
        e, f = mul(self.c, self.d, q.a, q.b)
        g, h = mul(self.a, self.b, q.c, q.d)
        return Box(a-d, b-c, e+g, f+h)

    __rmul__ = __mul__

    def __truediv__(self, other):
        q = box(other)
        assert q.c == q.d == 0 and q.a > 0
        return self * Box(SCALE**2//q.b, -((-SCALE**2)//q.a))

    def root(self):
        assert self.c == self.d == 0 and self.a >= 0
        return Box(isqrt(self.a*SCALE), isqrt(self.b*SCALE)+1)

    def abs1(self):
        return F(max(-self.a, self.b)+max(-self.c, self.d), SCALE)

    def coord(self, imag):
        return Box(self.c, self.d) if imag else Box(self.a, self.b)

    def midpoint(self):
        assert self.c == self.d == 0
        return F(self.a+self.b, 2*SCALE)


def box(x):
    if isinstance(x, Box):
        return x
    x = F(x)*SCALE
    return Box(x//1, -(-x//1))


I = Box(0, 0, SCALE, SCALE)
ERR = Box(-1, 1, -1, 1)
DIV = [None]+[box(F(1, j)) for j in range(1, 43)]
assert 2*SCALE < 32**43 * factorial(43)


def pulse(x):
    # exp(-ix) for real x. The omitted tail is <= 2 * (1/32)^43 / 43!.
    assert x.c == x.d == 0 and x.abs1() <= (1 << 20)
    if x.a == x.b == 0:
        return box(1)
    t = -I * (x / (1 << 25))
    p = box(1)
    for k in range(42, 0, -1):
        p = 1 + t*p*DIV[k]
    p += ERR
    for _ in range(25):
        p = p*p
    return p


def transpose(a):
    return list(zip(*a))


def mat(a, b):
    cols = transpose(b)
    return [[sum(x*y for x, y in zip(row, col, strict=True)) for col in cols] for row in a]


def left_diag(d, a):
    return [[v*x for x in row] for v, row in zip(d, a, strict=True)]


def basis(weight):
    w = box(weight)
    r, c = w.root(), (1+w).root()
    v = [[box(1)/c, r/c], [r/c, -box(1)/c]]
    p = (2*w).root()/(1+w)
    g = [[box(1)/(1+w), p, w/(1+w)],
         [p, (w-1)/(1+w), -p],
         [w/(1+w), -p, box(1)/(1+w)]]
    # Ratio of second to first entry in the lower excited eigenvector.
    lo = 89-(900-118*w/(1+w*w)).root()
    h = (1-w)*(2*w).root()/((118-lo)*(1+w*w)+(w-1)*(w-1))
    l = (1+h*h).root()
    v2 = mat(g, [[1, 0, 0], [0, box(1)/l, -h/l], [0, h/l, box(1)/l]])
    return (v, v2), ((box(0), box(60)), (box(0), lo, 178-lo))


def components(hot):
    (a, f), (b, g) = basis(HOT), basis(COLD)
    x = a[0][0][0]
    y = a[0][1][0]*(1+I)/box(2).root()
    initial = ([x, y], [x*x, box(2).root()*x*y, y*y])
    if not hot:
        a, f, b, g = b, g, a, f
    for j, start in enumerate(initial):
        goal = mat(transpose(a[j]), [[s] for s in start])
        # Residual v_l * goal_0 - v_0 * goal_l, for each l > 0.
        read = [[-goal[i][0]]+[goal[0][0] if k == i else box(0)
                                for k in range(1, len(goal))] for i in range(1, len(goal))]
        assert goal[0][0].a > SCALE//2
        q = mat(transpose(a[j]), b[j])
        yield read, (q, transpose(q)), (f[j], g[j])


def evaluate(hot, times):
    values, jac = [], []
    indices = ADJUST[hot]
    for read, swap, cost in components(hot):
        # Balanced products avoid interval blowup from long coordinate recurrences.
        def block(lo, hi):
            if hi == lo+1:
                eig = cost[lo % 2]
                z = [pulse(f*times[lo]) for f in eig]
                v = left_diag(z, swap[lo % 2])
                diff = {lo: left_diag([-I*f for f in eig], v)} if lo in indices else {}
                return v, diff
            mid = (lo+hi)//2
            a, da = block(lo, mid)
            b, db = block(mid, hi)
            return mat(a, b), ({j: mat(m, b) for j, m in da.items()} |
                               {j: mat(a, m) for j, m in db.items()})

        m, d = block(0, STEPS)
        values.extend(r[0] for r in mat(read, m))
        cols = [[r[0] for r in mat(read, d[j])] for j in indices]
        jac.extend(transpose(cols))
    return ([v.coord(i) for i in (0, 1) for v in values],
            [[v.coord(i) for v in row] for i in (0, 1) for row in jac])


def inverse(jac):
    rows = [[v.midpoint() for v in row]+[F(i == k) for k in range(6)]
            for i, row in enumerate(jac)]
    for i in range(6):
        pivot = rows[i][i]
        assert pivot
        rows[i] = [v/pivot for v in rows[i]]
        for j in range(6):
            if i != j:
                rows[j] = [x-rows[j][i]*y for x, y in zip(rows[j], rows[i])]
    return [r[6:] for r in rows]


def clocks():
    raw = Path(__file__).with_name('joint_signed_sat_clock_seed.tsv').read_text().splitlines()
    assert raw[0] == 'cold_first\thot_first' and len(raw) == STEPS+1
    data = [line.split('\t') for line in raw[1:]]
    assert all(len(row) == 2 for row in data)
    for col in transpose(data):
        yield list(map(F, col))


def certify(hot, times):
    assert min(times) > F(1, 20) and max(times) < 6400 and sum(times) < 4130000
    f, jac = evaluate(hot, times)
    a = inverse(jac)
    inv = max(sum(map(abs, row)) for row in a)
    res = max(v.abs1() for v in f)
    defect = max(sum((v-int(i == j)).abs1() for j, v in enumerate(row))
                 for i, row in enumerate(mat([[box(x) for x in r] for r in a], jac)))
    assert res < F(1, 2**160)
    assert inv < 2**15
    assert defect < F(1, 2**100)
    radius = F(1, 2**90)
    # The compound row norm of each read functional is <=1, and
    # the norm of either differentiated frequency is <=119.
    assert inv*res < radius/4
    assert defect+inv*36*119**2*radius < F(1, 4)
    print('hot first', bool(hot), 'sum', round(float(sum(times)), 8),
          'residual, inverse norm, defect', *(f'{float(v):.6g}' for v in (res, inv, defect)))
    return a


if __name__ == '__main__':
    for first_hot, hours in enumerate(clocks()):
        certify(first_hot, hours)
