"""One-sided search in a supplied ordered system with one guard per flag.

Each input (mask, b) is the affine truth bit parity(x & mask) xor b.
Rows are the guards, with earlier flags reading only later bits. Unconditional
bits use (0, 1). Every readout must equal one. None always means no hit
on this run, not an infeasibility certificate.
"""

from functools import lru_cache
from secrets import randbits


def bits(mask):
    while mask:
        t = mask & -mask
        yield t.bit_length()-1
        mask -= t


def truth(row, x):
    return ((row[0] & x).bit_count() & 1) ^ row[1]


def accepts(rows, tests, x):
    return (0 <= x < 1 << len(rows)
            and all(truth(rows[i], x) for i in bits(x))
            and all(truth(test, x) for test in tests))


def remainder(x, y):
    while x.bit_length() >= y.bit_length():
        x ^= y << (x.bit_length()-y.bit_length())
    return x


@lru_cache(maxsize=16)
def generator(d):
    if d <= 0:
        raise ValueError('positive degree required')
    for f in range((1 << d)+1, 2 << d, 2):
        if all(remainder(f, g) for g in range(3, 2 << (d//2), 2)):
            return f
    raise AssertionError('no irreducible')


class Algebra:
    def __init__(self, dimension, d):
        self.size = 1 << dimension
        self.q = 1 << d
        modulus = generator(d)

        @lru_cache(maxsize=65536)
        def multiply(a, b):
            value = 0
            while b:
                if b & 1:
                    value ^= a
                b >>= 1
                a <<= 1
                if a & self.q:
                    a ^= modulus
            return value
        self.mul = multiply

    def delta(self, i=0):
        w = [0]*self.size
        w[i] = 1
        return w

    def convolution(self, x, y):
        out = [0]*self.size
        support = [(i, v) for i, v in enumerate(y) if v]
        for a, p in enumerate(x):
            if p:
                for b, q in support:
                    out[a ^ b] ^= self.mul(p, q)
        return out

    def selector(self, value, activity):
        out = [self.mul(v, activity) for v in value]
        out[0] ^= 1 ^ activity
        return out


class Evaluation:
    def __init__(self, rows, tests, activity, d):
        n = len(rows)
        self.rows, self.tests = rows, tests
        if len(activity) != n or any(z < 0 or z >= 1 << d for z in activity):
            raise ValueError('bad activity')
        if any(not (0 <= m < 1 << n and b in (0, 1)) for m, b in [*rows, *tests]):
            raise ValueError('bad affine form')
        self.group = group = Algebra(len(tests), d)
        uses = [[] for _ in rows]
        for i, (mask, _) in enumerate(rows):
            for j in bits(mask):
                if j <= i:
                    raise ValueError('dependencies must be later')
                uses[j].append(i)
        self.unit = []
        self.on = []
        self.out = group.delta()
        for i, (_, b) in enumerate(rows):
            col = sum(((m >> i) & 1) << j for j, (m, _) in enumerate(tests))
            z = group.delta(col)
            for j in uses[i]:
                z = group.convolution(z, self.unit[j])
            self.on.append(z)
            self.unit.append(group.selector(z, activity[i]))
            if b:
                self.out = group.convolution(self.out, self.unit[i])
        self.target = sum((1-b) << j for j, (_, b) in enumerate(tests))

    def witness(self, target=None):
        """Descend without recomputing the response of any earlier unit."""
        t = self.target if target is None else target
        state = self.out
        if not state[t]:
            return None
        x = 0
        for i in reversed(range(len(self.rows))):
            if truth(self.rows[i], x):
                # Remove one enabled factor. Its square is the group identity.
                state = self.group.convolution(state, self.unit[i])
                if not state[t]:
                    # Use the fully enabled response, including direct output.
                    state = self.group.convolution(state, self.on[i])
                    x |= 1 << i
                assert state[t]
        assert state == self.group.delta(t)
        chosen = [(m, 1 ^ (t >> j & 1)) for j, (m, b) in enumerate(self.tests)]
        assert accepts(self.rows, chosen, x)
        return x


def find(rows, tests, draw=randbits):
    d = max(1, (4*len(rows)-1).bit_length())
    return Evaluation(rows, tests, [draw(d) for _ in rows], d).witness()
