"""Use three changing reads per arbitrary gate. Check the sharp leading
coefficient against unary initial positions and arbitrary response groups.
The two input occurrences have their own ordinary named copies.
"""

from itertools import permutations, product
from random import Random

from reading_one_bit_from_the_current_signed_pair_bank import (
    ZERO,
    Plan,
    pack,
    run,
    satisfies,
    source,
    terminal,
)
from reading_unknown_connections_through_the_signed_history import (
    Tape,
    decode,
    invert,
    values,
)
from selecting_an_earlier_reply_by_its_printed_location import wire


def named(xs, gates, last):
    K = len(gates)
    assert len(xs) == 5 * K
    rows = [((2 * x - 1) * (i + 1),) for i, x in enumerate(xs)]
    for k, (i, j, t) in enumerate(gates):
        assert 0 <= i < 5 * K + k and 0 <= j < 5 * K + k
        a = 6 * K + 2 * k + 1
        b = a + 1
        for parent, child in ((i + 1, a), (j + 1, b)):
            rows.extend([(parent, -child), (-parent, child)])
        for q, y in enumerate(t):
            s, r = divmod(q, 2)
            rows.append(
                ((1 - 2 * s) * a, (2 * y - 1) * (5 * K + k + 1), (1 - 2 * r) * b)
            )
    rows.append((last,))
    return 8 * K, rows


class Named(Tape):
    def __init__(self, K):
        self.K = K
        n, m, span = 8 * K, 13 * K + 1, 25 * K + 2
        self.p = Plan(46 * K + 5, n + m * span)
        self.spans = []
        self.labels = {i: ZERO for i in range(n, self.p.used)}
        self.flags = [n + j * span for j in range(m)]
        self.looks = []

    def close_last(self, regs, z, r, f):
        return False

    def compile(self):
        K, p = self.K, self.p
        regs = self.table(6 * K)
        for i in range(5 * K):
            x = source(3 * i + 2, i + 1)
            self.labels[i] = x
            self.labels[self.flags[i] + 1] = ~ZERO
            self.put(regs, i, x)
        for k in range(K):
            z = 5 * K + k
            r = 15 * K + 36 * k
            f = 5 * K + 8 * k
            if k + 1 == K and self.close_last(regs, z, r, f):
                break
            a, b = [
                self.lookup(regs, [source(r + off, i + 1) for i in range(z)])
                for off in (2, 10)
            ]
            for j, x in enumerate([a, b]):
                self.labels[6 * K + 2 * k + j] = x
                for d in (0, 1):
                    flag = self.flags[f + 2 * j + d]
                    self.labels[flag + 1] = invert(x, d)
                    self.labels[flag + 2] = ~ZERO
            truth = self.table(4)
            for q in range(4):
                self.put(truth, q, source(r + 16 + 5 * q + 3, z + 1))
                flag = self.flags[f + 4 + q]
                self.labels[flag + 1] = invert(a, q // 2)
                self.labels[flag + 2] = invert(~b, q % 2)
                self.labels[flag + 3] = ~ZERO
            y = self.lookup(truth, [ZERO, b, a])
            self.put(regs, z, y)
            self.labels[z] = y
        self.labels[self.flags[-1] + 1] = ~ZERO
        p.assemble(self.labels, self.spans)
        assert p.turns == p.H - 1
        assert sorted(p.path) == list(range(p.used))
        return self


def check(tape, xs, gates):
    p, K = tape.p, tape.K
    w = values(xs, gates)
    w.extend(x for i, j, _ in gates for x in (w[i], w[j]))
    target = (2 * w[6 * K - 1] - 1) * 6 * K
    record = []
    for test in (target, -target, (2 * xs[0] - 1)):
        raw = named(xs, gates, test)
        H, C = pack(*raw)
        assert H == p.H
        h, cost = run(p, C, left=decode)
        assert cost["left"] == 3 * K
        word = terminal(p, h)
        assert word[: 8 * K] == w
        assert satisfies(C, word) == satisfies(raw[1], word) == (test != -target)
        assert all((word[i], word[j]) != (a, b) for i, j, a, b in h)
        record.append(h)
    assert record[0] == record[1] == record[2]
    trace = []
    for i, j, _ in gates:
        for slot in (i, j, 2 * w[i] + w[j]):
            turn, pos, first, last = tape.looks[len(trace)]
            q = wire(p.end, h[:turn]) - 1 - pos
            assert p.end.decode(turn, q) == ("trial", first + 2 * slot, last - 2 * slot)
            trace.append(slot)
    return tuple(trace), cost


def replay(k, count):
    tape = Named(k).compile()
    rng = Random(1713 + k)

    def inp():
        if k == 1:
            for x, t in product(product((0, 1), repeat=2), product((0, 1), repeat=4)):
                yield [*x, 0, 0, 0], [(0, 1, t)]
        else:
            for m in range(count):
                xs = [rng.randrange(2) for _ in range(5 * k)]
                gates = []
                for j in range(k):
                    i = 5 * k + j - 1 if m % 2 else rng.randrange(5 * k + j)
                    v = i if m == 0 else rng.randrange(5 * k + j)
                    gates.append((i, v, [rng.randrange(2) for _ in range(4)]))
                yield xs, gates

    v = set()
    n = 0
    for xs, gates in inp():
        a, cost = check(tape, xs, gates)
        v.add(a)
        n += 1
    print(
        k,
        "trials",
        3 * n,
        "different paths",
        len(v),
        "bans",
        tape.p.turns,
        "prefix",
        len(tape.p.calls),
        cost,
        flush=True,
    )


def eight(v):
    return {a * v[0] ^ b * v[1] ^ c * v[2] for a, b, c in product((0, 1), repeat=3)}


def lower():
    # All possible three-column bases over F_2. A marked output z may
    # need replacing by an unused input x or its sum with z.
    tested = 0
    for basis in permutations(range(1, 8), 3):
        if len(eight(basis)) != 8:
            continue
        for j in range(3):
            for v in range(8):

                def replace(w, j=j, basis=basis):
                    return basis[:j] + (w,) + basis[j + 1 :]

                assert (
                    len(eight(replace(v))) == 8
                    or len(eight(replace(v ^ basis[j]))) == 8
                )
                tested += 1
    assert tested == 4032
    # The only exceptional grouping keeps all three fixed positions of
    # one gate. No translate of its parity table can lie on a chain.
    target = {0, 3, 5, 6}
    for order in permutations(range(3)):
        for offset in range(8):
            points = {offset}
            for j in order:
                offset ^= 1 << j
                points.add(offset)
            assert not target <= points
    # All three independent projected rows touch at most six positions.
    # Test all possible nonempty columns, allowing more than two uses of a row.
    longest = 0
    for row in product(range(1, 8), repeat=6):
        value = 0
        seen = {value}
        for x in row:
            value ^= x
            seen.add(value)
        longest = max(longest, len(seen))
    assert longest == 7
    print("basis exchanges", tested, "threshold maximum", longest, flush=True)


if __name__ == "__main__":
    lower()
    for n, m in ((1, None), (2, 20), (5, 6), (11, 2)):
        replay(n, m)
