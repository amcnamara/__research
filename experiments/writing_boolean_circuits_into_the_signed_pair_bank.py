"""Fixed addresses for SafeFind.Raw.transmit from the empty history.

Program.gates contains source-independent instructions only. The model
knows the packed width and the turn as well as the access convention.
Replay uses a compressed *caller* (not memory of the answering rule).
It interprets only the selected bits of the very large signed examples.
"""

from array import array
from collections import Counter
from itertools import product

from reading_one_bit_from_the_current_signed_pair_bank import (
    End,
    pack,
    satisfies,
)


class Program:
    """1 is true, minus is complementation, input wires are signed sites."""

    def __init__(self, t):
        assert t >= 3
        self.t = t
        self.H = 512 * t * t
        self.D = t * t + t
        self.first = 2 + 4 * t * self.D
        self.Q = 2 * self.D + 3
        self.B = self.Q + 1
        self.split = self.H // 2
        self.L = (self.split - self.B) // 2
        self.R = self.H - 1 - self.split
        assert self.B + 2 * self.L == self.split
        self.end = End(self.H)
        self.gates = array("q") if self.first + self.L * self.R < 2**63 else []

    def rail(self, r, lit):
        assert 0 <= r < 2 * self.t and 1 <= abs(lit) <= self.D
        return 2 + 2 * (self.D * r + abs(lit) - 1) + (lit > 0)

    def meet(self, x, y):
        if x == 1 or x == y:
            return y
        if y == 1:
            return x
        if x == -1 or y == -1 or x == -y:
            return -1
        key = self.first + len(self.gates) // 2
        self.gates.append(x)
        self.gates.append(y)
        return key

    def join(self, x, y):
        return -self.meet(-x, -y)

    def some(self, xs):
        out = -1
        for x in xs:
            out = -self.meet(-out, -x)
        return out

    def choose(self, c, x, y):
        return x if x == y else self.join(self.meet(c, x), self.meet(-c, y))

    def seal(self, out):
        self.out = tuple(out)
        assert len(self.out) == self.D
        self.count = len(self.gates) // 2
        self.turns = self.H + 2 * self.count
        assert self.count <= self.L * self.R and self.turns < self.H * (self.H - 1) // 2
        return self

    def trailing(self, w, r):
        # r higher row names. Sum lengths of all examples, including
        # their list markers, on every intervening full edge with H-1.
        ell = self.end.l
        return 4 * (
            r * (ell * (4 * self.H - 3 + 2 * w + 8) + ell * (ell - 1) // 2)
            - ell * r * (r - 1) // 2
        )

    def probe(self, tick, key):
        """Offset from the right. Return None for a fixed command."""
        if key == 1:
            return None
        n = key - 2
        if key < self.first:
            r, i = divmod(n // 2, self.D)
            return self.end.right(tick, ("source", r, i + 1 if n % 2 else -i - 1))
        index = key - self.first
        assert 0 <= index < tick // 2
        r, c = divmod(index, self.L)
        j = self.B + 2 * c
        w = self.end.W + 2 * tick
        pos = self.end.tap(2 * (self.H + j), 2 * (self.H + j + 1), 2)
        return self.trailing(w, r) + 2 * (w - pos)

    def command(self, tick):
        """Return sorted pair, probe, patterns if zero and if one."""
        assert 0 <= tick < self.turns
        if tick < 2 * self.count:
            r, j = divmod(tick, 2 * self.L)
            ref = self.gates[tick]
            return (
                self.B + j,
                self.H - 2 - r,
                self.probe(tick, abs(ref)),
                (int(ref > 0), 1),
                (int(ref < 0), 1),
            )
        t = tick - 2 * self.count
        if t < 2 * self.D:
            i = t // 2
            ref = self.out[i] if t % 2 == 0 else -self.out[i]
            other = 1 - t % 2
            return (
                i,
                self.D + i + t % 2,
                self.probe(tick, abs(ref)),
                (int(ref < 0), other),
                (int(ref > 0), other),
            )
        t -= 2 * self.D
        q = self.Q
        s, z = q - 2, q - 1
        if t < self.R:
            u, v, x, y = q, self.H - 2 - t, 0, 1
        else:
            t -= self.R
            if t < 4:
                u, v, x, y = [
                    (s, q, 0, 1),
                    (z, q, 1, 1),
                    (s, z, 1, 0),
                    (2 * self.D, s, 1, 0),
                ][t]
            else:
                t -= 4
                u = z if t == 0 else self.B + t - 1
                v = self.B + t if t < 2 * self.L else self.H - 1
                x, y = 1, 0
        return u, v, None, (x, y), (x, y)


class Packet:
    """Columns of simultaneous test sources packed as integers.
    The history is the actual pairs and first forbidden bits, with
    the common second bit 1 implicit in the rectangular prefix.
    """

    def __init__(self, P, cases):
        self.mask = (1 << len(cases)) - 1
        self.signs = {}
        self.h = []
        self.used = Counter()
        self.P = P
        for i, (n, rows) in enumerate(cases):
            H, body = pack(n, rows)
            assert H == P.H
            for r in range(2 * P.t):
                for x in set(body[r] if r < len(body) else (-1, 1)):
                    self.signs[r, x] = self.signs.get((r, x), 0) | (1 << i)

    def edge(self, tick, offset):
        P = self.P
        W = P.end.W + 2 * tick
        l = P.end.l
        # Walk backwards past whole shelves using two endpoint lengths.
        first = 4 * sum(8 + P.H - 2 + P.H - 1 + 2 * P.H + 2 * W + s for s in range(l))

        def total(k):
            return k * (2 * first - 4 * l * (k - 1)) // 2

        a, b = 0, P.R
        while b > a + 1:
            c = (a + b) // 2
            if total(c) <= offset:
                a = c
            else:
                b = c
        rem = offset - total(a)
        assert 2 <= rem <= 2 * W and rem % 2 == 0
        return P.H - 2 - a, W - rem // 2

    def query(self, tick, u):
        if u is None:
            self.used["one"] += 1
            return self.mask
        P = self.P
        i, pos = self.edge(tick, u)
        block, s = divmod(pos, 108)
        r, within = divmod(block, 3 * P.end.k)
        if r < P.H:
            self.used["input"] += 1
            assert i == P.H - 2
            mode, row, key = P.end.decode(tick, u)
            assert mode == "source"
            return self.signs.get((row, key), 0)
        # Stored constraints in the 11 trial fix these two columns in
        # *every* extension. Intersect their masks for the charge-2 tap.
        j, rem = divmod(within - P.end.k - 5, 18)
        first = r - P.end.rows
        assert rem == 8 and s == 12 and j == first + 2 and j < P.end.N and j % 2 == 0
        j = first // 2 - P.H
        self.used["row", P.H - 2 - i] += 1
        return (self.h[i, j] | self.h[i, j + 1]) ^ self.mask

    def replay(self, close=False, storage=None):
        P = self.P
        self.h = {} if storage is None else storage
        labels = [None] * P.D
        for k in range(2 * P.count + 2 * P.D):
            a, b, offset, z, o = P.command(k)
            assert 0 <= a < b < P.H and z[1] == o[1]
            value = self.query(k, offset)
            pattern = value ^ (z[0] * self.mask)
            assert z[0] != o[0]
            if k < 2 * P.count:
                assert P.split <= b < P.H - 1 and P.B <= a < P.split
                assert (b, a) not in self.h and z[1] == 1
                self.h[b, a] = pattern
            else:
                v = pattern if k % 2 == 0 else pattern ^ self.mask
                assert b == P.D + a + k % 2 and z[1] == 1 - k % 2
                if k % 2 == 0:
                    labels[a] = v
                else:
                    assert labels[a] == v
        if close:
            self.endgame()
        return labels

    def endgame(self):
        P = self.P

        def list_fixed():
            for i in reversed(range(P.split, P.H - 1)):
                yield P.Q, i, 0, 1
            s, z = P.Q - 2, P.Q - 1
            yield s, P.Q, 0, 1
            yield z, P.Q, 1, 1
            yield s, z, 1, 0
            yield 2 * P.D, s, 1, 0
            for k in range(P.B, P.split):
                yield (z if k == P.B else k - 1), k, 1, 0
            yield P.split - 1, P.H - 1, 1, 0

        for tick, (i, j, a, b) in zip(
            range(2 * P.count + 2 * P.D, P.turns), list_fixed(), strict=True
        ):
            assert P.command(tick) == (i, j, None, (a, b), (a, b))

    def compare(self, more=()):
        """Reference gates, without offsets. Also reads auxiliary diagnostics."""
        P = self.P
        vals = []

        def read(k):
            key = abs(k)
            if key >= P.first:
                v = vals[key - P.first]
            elif key == 1:
                v = self.mask
            else:
                r, b = divmod((key - 2) // 2, P.D)
                v = self.signs.get((r, b + 1 if key % 2 else -1 - b), 0)
            return v if k > 0 else self.mask ^ v

        items = iter(P.gates)
        for x, y in zip(items, items, strict=True):
            vals.append(read(x) & read(y))
        return list(map(read, P.out)), list(map(read, more))


def at(result, i):
    return [(word >> i) & 1 for word in result]


def exercise():
    # Force two reuses of the very first columns even at this small size.
    # All operands, all history signs, both neighbours of every label,
    # and every final pair are decoded on the 16 physical inputs together.
    n = 4
    t = 3 * n + 3
    P = Program(t)
    lit = [P.rail(3 * r + 2, r + 1) for r in range(n)]
    cases = [
        (n, [((2 * s - 1) * (i + 1),) for i, s in enumerate(bits)])
        for bits in product(range(2), repeat=n)
    ]
    v = P.meet(lit[0], lit[1])
    w = P.meet(lit[2], lit[3])
    while len(P.gates) < 2 * P.L:
        P.meet(v, w)
    alt = P.meet(v, -w)
    while len(P.gates) < 4 * P.L:
        P.meet(alt, w)
    both = P.meet(v, alt)
    out = [-1] * P.D
    for i in range(n):
        out[i] = lit[i]
        out[n + (n + 1) * i + 1] = 1
    out[-1] = both
    P.seal(out)
    machine = Packet(P, cases)
    result = machine.replay(True)
    assert result == machine.compare()[0]
    for i, (n, rows) in enumerate(cases):
        x = at(result, i)
        assert satisfies(pack(n, rows)[1], x)
        assert x[-1] == ((i & 12) == 12 and (i & 3) != 3)
    assert all(machine.used["row", r] > 0 for r in range(3))
    print("three rows", P.H, P.count, P.turns, machine.used)


if __name__ == "__main__":
    exercise()
