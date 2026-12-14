"""First-bit Forrelation with two quadratic conditional phases.

The affine and bilinear reductions are polynomial. Exhaustion and the direct
circuit simulator below are tests on short inputs. --physical scores all
six-bit output words on the archived signed clause files.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random
import sys

from controlled_sweeps_across_mounted_copy_cycles import CASES, bad, source, words
from sampling_a_prefix_through_shared_coherent_memory import original_scores
from ternary_stars_binary_gauss import binary_phase, gauss


def dot(x, y):
    return (x & y).bit_count() % 2


def linear(columns, x):
    z = 0
    while x:
        i = x & -x
        z ^= columns[i.bit_length()-1]
        x ^= i
    return z


def solve(n, equations):
    """One solution and a basis, or None."""
    pivots = {}
    for row, bit in equations:
        while row:
            j = row.bit_length()-1
            if j not in pivots:
                pivots[j] = row, bit
                break
            old, b = pivots[j]
            row, bit = row ^ old, bit ^ b
        else:
            if bit:
                return None

    def lift(x, affine):
        for j in sorted(pivots):
            row, bit = pivots[j]
            x ^= (dot(row, x) ^ (bit * affine)) << j
        return x
    return lift(0, True), [lift(1 << j, False) for j in range(n) if j not in pivots]


def complement(basis, sub):
    pivots = {}
    def insert(row):
        while row:
            j = row.bit_length()-1
            if j not in pivots:
                pivots[j] = row
                return True
            row ^= pivots[j]
        return False
    for row in sub:
        assert insert(row)
    return [z for z in basis if insert(z)]


class Reduction:
    """Coordinates (a,x) and (b,y) of h bits each. Local signs keyed by x,y."""
    def __init__(self, h, Q, R, M, N):
        self.h, self.mask = h, (1 << h)-1
        self.Q, self.R, self.M, self.N = map(tuple, (Q, R, M, N))
        assert len(M) == len(N) == h
        assert all(0 <= e <= self.mask for e in self.Q+self.R+self.M+self.N)
        assert all(v.bit_count() <= 2 for v in self.Q+self.R)
        T = set(Q) ^ {e << h for e in R} ^ {((1 << h)+1) << i for i in range(h)}
        self.terms, self.columns = T, self.M+tuple(c << h for c in N)
        rows = [sum(e ^ (1 << i) for e in T if e.bit_count() == 2 and e >> i & 1)
                for i in range(2*h)]
        radical = solve(2*h, ((r, 0) for r in rows))[1]
        self.d = len(radical)
        equations = [(sum(dot(e, c) << i for i, c in enumerate(self.columns)),
                      binary_phase(T, e) ^ binary_phase(T, 0)) for e in radical]
        result = solve(2*h, equations)
        self.empty = result is None
        if self.empty:
            return
        self.base, space = result
        self.c = 2*h-len(space)
        X = solve(h, ((e & self.mask, 0) for e, _ in equations))[1]
        Y = [v << h for v in solve(h, ((e >> h, 0) for e, _ in equations))[1]]
        self.common = complement(space, X+Y)
        self.X, self.Y = X, Y
        self.r = 0
        while True:
            k = self.r
            pair = next(((i, j) for i in range(k, len(X)) for j in range(k, len(Y))
                         if self.cross(X[i], Y[j])), None)
            if pair is None:
                break
            i, j = pair
            X[k], X[i] = X[i], X[k]
            Y[k], Y[j] = Y[j], Y[k]
            for i in range(k+1, len(X)):
                if self.cross(X[i], Y[k]):
                    X[i] ^= X[k]
            for j in range(k+1, len(Y)):
                if self.cross(X[k], Y[j]):
                    Y[j] ^= Y[k]
            self.r += 1
        self.gap = self.r+2*self.c-self.d
        assert self.gap >= 0

    def sign(self, w):
        q = gauss(self.terms, 2*self.h, linear(self.columns, w))
        assert abs(q) == 1 << (self.h+self.d//2)
        return int(q < 0) ^ dot(w & self.mask, w >> self.h)

    def cross(self, x, y):
        w = self.base
        return self.sign(w) ^ self.sign(w ^ x) ^ self.sign(w ^ y) ^ self.sign(w ^ x ^ y)

    def address(self, z, s, t):
        """Return x,y and two local sign corrections; neither uses the opposite private bits."""
        w = self.base ^ linear(self.common, z)
        a, b = w ^ linear(self.X, s), w ^ linear(self.Y, t)
        return a & self.mask, b >> self.h, self.sign(a), self.sign(b) ^ self.sign(w)

    def enumerate_support(self):
        seen = set()
        if not self.empty:
            for z, s, t in product(*(range(1 << len(v)) for v in (self.common, self.X, self.Y))):
                x, y, p, q = self.address(z, s, t)
                assert (x, y) not in seen
                seen.add((x, y))
                assert p ^ q ^ dot(s & ((1 << self.r)-1), t) == self.sign(x | (y << self.h))
                yield x, y, (-1)**(p+q+dot(s & ((1 << self.r)-1), t)) * (1 << (self.h+self.d//2))


def walsh(values):
    v = list(values)
    d = 1
    while d < len(v):
        for j in range(len(v)):
            if not (j & d):
                v[j], v[j+d] = v[j]+v[j+d], v[j]-v[j+d]
        d *= 2
    return v


def raw_circuit(model, f, g):
    h, q = model.h, 1 << model.h
    def phase(A, B, z):
        return [(-1)**(binary_phase(A, i) ^ dot(i, linear(B, j)) ^ (z >> j & 1))
                for j in range(q) for i in range(q)]
    u, v = phase(model.Q, model.M, f), phase(model.R, model.N, g)
    return F(sum(x*y for x, y in zip(u, walsh(v))), 2**(3*h))


def comparisons():
    def test(model, cases):
        m = model
        terms = list(m.enumerate_support())
        maximum = 0
        for f, g in cases:
            value = F(sum(w*(-1)**((f >> x & 1)+(g >> y & 1)) for x, y, w in terms),
                      2**(3*m.h))
            assert value == raw_circuit(m, f, g)
            if not m.empty:
                assert value*value*(1 << m.gap) <= 1
            maximum = max(maximum, abs(value))
        return maximum

    levels = Counter()
    for packed in range(256):
        a, b, c, d = ((packed >> j) & 3 for j in (0, 2, 4, 6))
        model = Reduction(2, [3], [3], [a, b], [c, d])
        maximum = test(model, product(range(16), repeat=2))
        levels[model.c, model.r, model.gap, maximum] += 1
    print("inner width two", sorted(levels.items()))
    rnd = Random(3901)
    counts = Counter()
    for _ in range(256):
        Q = [m for m in range(16) if m.bit_count() <= 2 and rnd.randrange(2)]
        R = [m for m in range(16) if m.bit_count() <= 2 and rnd.randrange(2)]
        model = Reduction(4, Q, R, *[[rnd.randrange(16) for _ in range(4)] for _ in range(2)])
        test(model, [(rnd.getrandbits(16), rnd.getrandbits(16)) for _ in range(4)])
        counts["empty" if model.empty else model.d] += 1
    print("inner width four", counts)
    # Full inner rank, with the outer cross term cancelled on every output.
    J, P = (2, 1, 8, 4), (6, 9, 1, 2)
    I = (1, 2, 4, 8)
    normal = Reduction(4, [3, 12], [3, 5, 10], I, tuple(i ^ linear(P, j) for i, j in zip(I, J)))
    assert (normal.d, normal.r, normal.gap) == (0, 0, 0)
    test(normal, [(0, 0), (172, 89)])
    empty = Reduction(2, [3, 1], [3], [0, 0], [0, 0])
    assert empty.empty and test(empty, [(0, 0), (15, 15)]) == 0

    for k in (1, 2, 4, 8, 16):
        Q = [3 << (2*j) for j in range(k)]
        M = [a for j in range(k) for a in (1 << (2*j), 0)]
        N = [a for j in range(k) for a in (0, 2 << (2*j))]
        z = [0]*(2*k)
        shared = Reduction(2*k, Q, Q, M, N)
        direct = Reduction(2*k, Q, Q, z, z)
        assert (shared.d, shared.c, shared.r, shared.gap) == (2*k, k, 0, 0)
        assert (direct.d, direct.c, direct.r, direct.gap) == (2*k, 0, 2*k, 0)
    print("coupled and free controls through 32-bit shores")

def decode(k, f, g):
    """Actual addresses are (a0,a1,x0,x1). f sees (x0,x1), g sees (y0,y1)."""
    N = 1 << k
    choices = range(N)
    amplitude0, amplitude1 = [], []
    for address in range(N**4):
        a, b, x, y = ((address >> (j*k)) % N for j in range(4))
        amplitude0.append((-1)**(dot(a, b) ^ dot(x, y) ^ dot(a, x) ^ f[x, y]))
        amplitude1.append((-1)**(dot(a, b) ^ dot(x, y) ^ dot(b, y) ^ g[x, y]))
    frequency = walsh(amplitude1)
    plus, minus = {}, {}
    for i, (p, q) in enumerate(zip(amplitude0, frequency)):
        a, b, z, u = ((i >> (j*k)) % N for j in range(4))
        correction = (-1)**(dot(a, b) ^ dot(z, u) ^ dot(a, z))
        plus[a ^ u, b, z, u] = correction*p*N*N
        minus[a ^ u, b, z, u] = correction*q
    # K = H on t, XOR t into z, H on t. These two H layers are unnormalized.
    def mix(v, b, u):
        intermediate = {}
        for z in choices:
            for s, w in enumerate(walsh(v[t, b, z, u] for t in choices)):
                intermediate[s, z ^ s] = w
        for z in choices:
            for t, w in enumerate(walsh(intermediate[s, z] for s in choices)):
                yield z, t, w
    scores = Counter()
    for b, u in product(choices, repeat=2):
        for (z, t, p), (w, r, q) in zip(mix(plus, b, u), mix(minus, b, u)):
            assert (z, t) == (w, r)
            assert p == N**3*(-1)**f[z, u] and q == N**3*(-1)**g[t, z]
            for out, a in enumerate((p+q, p-q)):
                scores[out, z, u, t] += a*a
    assert sum(scores.values()) == N**4*4*N**6
    assert all(w == 4*N**7*(out == f[z, u] ^ g[t, z]) for (out, z, u, t), w in scores.items())
    return scores


def signed(k, physical):
    n, N = 3*k, 1 << k
    values = range(N)
    def bits(x):
        return tuple(x >> i & 1 for i in range(k))
    for mode in CASES:
        rows = source(n//2, mode)
        first = [r for r in rows if all(v <= 2*k for v, bit in r)]
        second = [r for r in rows if all(v <= k or v > 2*k for v, bit in r)]
        f = {(z, u): int(bool(bad(first, bits(z)+bits(u)+(0,)*k)))
             for z, u in product(values, repeat=2)}
        g = {(t, z): int(not bad(second, bits(z)+(0,)*k+bits(t)))
             for t, z in product(values, repeat=2)}
        counts = decode(k, f, g) if k == 2 else None
        costs = original_scores(rows, mode, n) if k == 2 and physical else None
        hits = positives = 0
        for z, u, t in product(values, repeat=3):
            x = bits(z)+bits(u)+bits(t)
            tap = f[z, u] ^ g[t, z]
            if counts:
                assert counts[tap, z, u, t] == 4*N**7
            hits += tap
            passed = not costs[x] if costs else not bad(rows, x)
            assert not passed or tap
            positives += passed
        assert positives == dict(one=1, both=2, none=0)[mode]
        print("signed", n, mode, "tap", F(hits, N**3), "verified", F(positives, N**3),
              "dephased verified", F(positives, 2*N**3), flush=True)


def main(physical):
    comparisons()
    # All Boolean sign pairs on one shared and two private bits.
    for i, j in product(range(16), repeat=2):
        f = {(a, b): i >> (a+2*b) & 1 for a, b in words(2)}
        g = {(a, b): j >> (a+2*b) & 1 for a, b in words(2)}
        decode(1, f, g)
    signed(2, physical)
    signed(6, False)


if __name__ == "__main__":
    main("--physical" in sys.argv)
