"""A common Clifford decoder built from two quadratic inner descriptions.

Sign-independent synthesis is polynomial. Full vector tests cover short
instances only. Pass --physical to check all six-bit printed outputs.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random
import sys

from affine_charts_of_measured_clifford_witness_circuits import support, project
from contracting_two_quadratic_shores_at_the_first_control import (
    CASES, Reduction, bad, binary_phase, complement, dot, linear, original_scores,
    solve, source, walsh, words,
)


def basis(n):
    return [1 << i for i in range(n)]


def inverse(cols):
    n = len(cols)
    matrix = [sum(bool(x & bit) << k for k, x in enumerate(cols)) for bit in basis(n)]
    result = []
    for i in range(n):
        u, null = solve(n, [(row, int(i == j)) for j, row in enumerate(matrix)])
        assert not null
        result.append(u)
    return result


def polynomial(n, f):
    """Use a promised quadratic Boolean function at the origin, units and pairs."""
    b = f(0)
    singles = [i for i in basis(n) if f(i) ^ b]
    pairs = [i ^ j for i in basis(n) for j in basis(n) if i < j
             and f(i ^ j) ^ f(i) ^ f(j) ^ b]
    return tuple([0]*b + singles + pairs)


def sign_gates(terms):
    """Global constants are omitted from this common change of basis."""
    for mask in terms:
        if mask:
            i = (mask & -mask).bit_length()-1
            j = mask.bit_length()-1
            if i == j:
                yield ("Z", i)
            else:
                yield ("H", j)
                yield ("CX", i, j)
                yield ("H", j)


class Decoder:
    def __init__(self, m):
        if m.empty or m.r or m.gap:
            raise ValueError("no deterministic readout of the two corrected signs")
        self.m, self.h = m, m.h
        h = self.h
        x0, y0 = m.base & m.mask, m.base >> h
        IX = inverse([u & m.mask for u in m.X+m.common])
        IY = inverse([u >> h for u in m.Y+m.common])

        def left(x):
            code = linear(IX, x ^ x0)
            z, s = divmod(code, 1 << len(m.X))
            return m.address(z, s, 0)[2]

        def right(y):
            code = linear(IY, y ^ y0)
            z, t = divmod(code, 1 << len(m.Y))
            return m.address(z, 0, t)[3]

        self.p, self.q = polynomial(h, left), polynomial(h, right)
        def D(w):
            a, x = w & m.mask, w >> h
            return binary_phase(m.Q, a) ^ dot(a, linear(m.M, x)) ^ binary_phase(self.p, x)

        self.ref = polynomial(2*h, D)
        E = [i << h for i in basis(h)]
        A = [sum(i for i in basis(2*h) if D(i ^ j) ^ D(i) ^ D(j) ^ D(0)) for j in E]
        self.A = A
        self.offset = y0 ^ self.transpose(x0 << h)
        # Project onto A along a complement first taken from the other frequencies.
        span = A + complement(E, A)
        span += complement(basis(2*h), span)
        pi = inverse(span)
        def correction(s):
            k = linear(pi, s) & m.mask
            return D(k << h) ^ D(0) ^ dot(k, self.offset)
        self.phase = polynomial(2*h, correction)
        assert all(binary_phase(self.phase, u) == 0 for u in E+[i ^ j for i in E for j in E])
        assert all(binary_phase(self.phase, self.transpose_back(i)) ==
                   D(i << h) ^ D(0) ^ dot(i, self.offset)
                   for i in basis(h)+[a ^ b for a in basis(h) for b in basis(h)])

    def transpose_back(self, k):
        return linear(self.A, k)

    def transpose(self, w):
        return sum(dot(w, a) << i for i, a in enumerate(self.A))

    def read(self, w):
        return w >> self.h, self.transpose(w) ^ self.offset

    def gates(self):
        yield from sign_gates(self.ref)
        for i in range(2*self.h):
            yield ("H", i)
        yield from sign_gates(self.phase)
        for i in range(2*self.h):
            yield ("H", i)

    def chart(self):
        """Existing extractor at the reference phases followed by a copy of y."""
        h = self.h
        gates = [("H", i) for i in range(2*h)]
        gates.extend(sign_gates(self.ref))
        gates.extend(self.gates())
        for j, row in enumerate(self.A):
            gates.extend(("CX", i, 2*h+j) for i in range(2*h) if row >> i & 1)
            if self.offset >> j & 1:
                gates.append(("X", 2*h+j))
        chart = project(support(3*h, gates), range(h, 3*h))
        assert len(chart.directions) == 2*h-self.m.c
        dirs = self.m.X+self.m.Y+self.m.common
        assert not complement(list(chart.directions)+[chart.offset ^ self.m.base], dirs)
        return len(gates)


def vector(reader, f, g, omit=False):
    """Multiply both raw signed address vectors before the last control H."""
    m, h = reader.m, reader.h
    L = 1 << h
    numbers = range(L**2)
    d0 = [(-1)**(binary_phase(m.Q, w & m.mask) ^ dot(w & m.mask, linear(m.M, w >> h))
                 ^ f[w >> h]) for w in numbers]
    d1 = [(-1)**(binary_phase(m.R, w & m.mask) ^ dot(w & m.mask, linear(m.N, w >> h))
                 ^ g[w >> h]) for w in numbers]
    def apply(v):
        u = walsh(a*(-1)**binary_phase(reader.ref, w) for w, a in enumerate(v))
        return walsh(a*(-1)**(0 if omit else binary_phase(reader.phase, w)) for w, a in enumerate(u))
    left, right = apply([L*v for v in d0]), apply(walsh(d1))
    out = Counter()
    for w, (a, b) in enumerate(zip(left, right)):
        x, y = reader.read(w)
        l = f[x] ^ binary_phase(reader.p, x)
        r = g[y] ^ binary_phase(reader.q, y)
        if not omit:
            assert (a, b) == (L**3*(-1)**l, L**3*(-1)**r)
        for tap, u in enumerate((a+b, a-b)):
            out[x, y, tap] += u*u
    assert sum(out.values()) == 4*L**8
    return out


def emitted_matrix(reader):
    """Compare every basis column to the emitted H, Z and CX sequence."""
    gates = tuple(reader.gates())
    size = 1 << (2*reader.h)
    had = sum(g[0] == "H" for g in gates)
    assert had % 2 == 0
    global_phase = (-1)**((0 in reader.ref)+(0 in reader.phase))
    for j in range(size):
        v = [int(i == j) for i in range(size)]
        for gate in gates:
            mask = 1 << gate[1]
            if gate[0] == "Z":
                v = [-a if i & mask else a for i, a in enumerate(v)]
            elif gate[0] == "CX":
                v = [v[i ^ (1 << gate[2])] if i & mask else a for i, a in enumerate(v)]
            else:
                assert gate[0] == "H"
                for i in range(size):
                    if not i & mask:
                        v[i], v[i+mask] = v[i]+v[i+mask], v[i]-v[i+mask]
        column = walsh((-1)**(dot(i, j) ^ binary_phase(reader.phase, i)
                             ^ binary_phase(reader.ref, j)) for i in range(size))
        assert all(size*value == global_phase*column[i]*(1 << (had//2))
                   for i, value in enumerate(v))
    print("emitted matrix", len(gates), "gates", size, "basis columns")


def small():
    found = Counter()
    for packed in range(256):
        a, b, c, d = ((packed >> j) & 3 for j in (0, 2, 4, 6))
        m = Reduction(2, [3], [3], [a, b], [c, d])
        if m.r or m.gap:
            continue
        read = Decoder(m)
        read.chart()
        for f, g in product(range(16), repeat=2):
            vector(read, [(f >> x) & 1 for x in range(4)], [(g >> x) & 1 for x in range(4)])
        found[m.r, m.c] += 1
    assert found == {(0, 1): 9}
    print("width two", found, "sign pairs", 9*256)
    rnd = Random(9917)
    I = (1, 2, 4, 8)
    J, P = (2, 1, 8, 4), (6, 9, 1, 2)
    controls = [Reduction(4, [], [], I, I), Reduction(4, [3, 12], [3, 5, 10], I,
                  tuple(i ^ linear(P, j) for i, j in zip(I, J)))]
    for m in controls:
        assert m.r == m.c == m.d == 0
        read = Decoder(m)
        emitted_matrix(read)
        missed = 0
        for _ in range(64):
            f, g = ([rnd.randrange(2) for j in range(16)] for i in (0, 1))
            out, raw = vector(read, f, g), vector(read, f, g, True)
            assert sum(out[x, y, 0] for x, y in product(range(16), repeat=2)) == \
                sum(raw[x, y, 0] for x, y in product(range(16), repeat=2))
            missed += out != raw
        print("same full support", m.Q, m.R, "chart gates", read.chart(), "missed", missed)
        if m.Q:
            assert missed
    return controls

def shifted(k):
    """Intertwine the common/private words in both projections and translate one."""
    h, mask = 2*k, (1 << k)-1
    I = basis(k)
    T = [i ^ (i >> 1) for i in I]
    U = [i ^ ((i << 1) & mask) for i in I]
    assert all(dot(t, j) == dot(i, u) for t, i in zip(T, I) for u, j in zip(U, I))
    Q = [i ^ (i << k) for i in I]
    model = Reduction(h, Q+[1], Q, I+T, [i << k for i in U+I])
    assert (model.d, model.c, model.r, model.gap) == (h, k, 0, 0)
    read = Decoder(model)

    def left(x):
        u = x >> k
        return (x & mask) ^ linear(T, u), u

    def right(y):
        t = y & mask
        return t, (y >> k) ^ linear(U, t) ^ 1
    assert read.offset
    for w in [0]+basis(2*h):
        x, y = read.read(w)
        assert left(x)[0] == right(y)[1]
    return read, left, right


def signed(physical):
    k = 2
    read, left, right = shifted(k)
    emitted_matrix(read)
    print("shifted", read.offset, "reference chart gates", read.chart())
    def bits(x):
        return tuple((x >> i) & 1 for i in range(k))
    def args(i):
        return bits(i[0])+bits(i[1])
    for mode in CASES:
        rows = source(3, mode)
        first = [r for r in rows if all(v <= 2*k for v, bit in r)]
        second = [r for r in rows if all(v <= k or v > 2*k for v, bit in r)]
        f = [binary_phase(read.p, x) ^ int(bool(bad(first, args(left(x))+(0,)*k))) for x in range(16)]
        g = []
        for y in range(16):
            t, z = right(y)
            g.append(binary_phase(read.q, y) ^ int(not bad(second, bits(z)+(0,)*k+bits(t))))
        costs = original_scores(rows, mode, 6) if physical else {
            x: len(bad(rows, x)) for x in words(6)}
        def check(omit):
            mass = vector(read, f, g, omit)
            total = sum(mass.values())
            bins = Counter()
            for (x, y, b), prob in mass.items():
                z, u = left(x)
                t, w = right(y)
                assert z == w
                bins[bits(z)+bits(u)+bits(t), b] += F(prob, total)
            return (sum(w for (x, b), w in bins.items() if b),
                    sum(w for (x, b), w in bins.items() if b and not costs[x]), bins)
        a, p, joint = check(False)
        b, q, damaged = check(True)
        expected = {}
        for x in words(6):
            tap = int(bool(bad(first, x))) ^ int(not bad(second, x))
            expected[x, tap] = F(1, 64)
        assert joint == Counter(expected) and a == b
        tv = sum(abs(joint[i]-damaged[i]) for i in joint)/2
        print(mode, "tap", a, "verified", p, "without correction", q, "joint TV", tv, flush=True)


def impossible():
    """Extract all coefficients on 256 independent sign lists using the first outcome."""
    L = 4
    model = Reduction(2, [3], [3], [0, 0], [0, 0])
    assert model.gap == 0 and model.r == 2
    try:
        Decoder(model)
        raise AssertionError("accepted a rank-two sign interaction")
    except ValueError:
        pass
    kernel = Counter()
    perfect = 0
    for f, g in product(words(L), repeat=2):
        left = [(-1)**((a == 3) ^ f[x]) for x, a in product(range(L), repeat=2)]
        right = [(-1)**((b == 3) ^ g[y]) for y, b in product(range(L), repeat=2)]
        score = F(sum(a*b for a, b in zip(left, walsh(right))), 64)
        perfect += score == 1
        for x, y in product(range(L), repeat=2):
            kernel[x, y] += score*(-1)**(f[x] ^ g[y])/256
    assert perfect > 0 and all(kernel[x, y] == F((-1)**dot(x, y), 8) for x, y in kernel)
    assert sum(map(abs, kernel.values())) == 2
    print("rank two", perfect, "perfect choices, absolute kernel mass", sum(map(abs, kernel.values())))


if __name__ == "__main__":
    small()
    impossible()
    for k in (1, 3, 6, 10):
        reader, _, _ = shifted(k)
        print("shifted half", k, "reference chart gates", reader.chart())
    signed("--physical" in sys.argv)
