"""Read the address of a previous value from the actual signed history.

Promised input layout: 2K input units, K four-clause gates, one check unit.
All predecessors, truth tables and units are unknown to the schedule.
Every probe is fixed given K and the turn. Count every earlier position,
including paired assignments that the probe does not read.
"""

from itertools import product
from random import Random

from reading_one_bit_from_the_current_signed_pair_bank import (
    ZERO,
    Choice,
    Plan,
    pack,
    run,
    satisfies,
    source,
    terminal,
    trial,
)
from selecting_an_earlier_reply_by_its_printed_location import wire


def data(xs, gates, last):
    n = 2 * len(gates)
    assert len(xs) == n
    rows = [((2 * x - 1) * (i + 1),) for i, x in enumerate(xs)]
    for k, (i, j, t) in enumerate(gates):
        assert i != j and max(i, j) < n + k
        for q, y in enumerate(t):
            a, b = divmod(q, 2)
            rows.append(
                (
                    (1 - 2 * a) * (i + 1),
                    (2 * y - 1) * (n + k + 1),
                    (1 - 2 * b) * (j + 1),
                )
            )
    rows.append((last,))
    return n + len(gates), rows


def decode(end, history, pos):
    # Reparse a position counted from the left. At this point only a
    # matching has been written. Recompute the first extension independent
    # of the program that selected the address.
    q = wire(end, history) - 1 - pos
    tag, i, j = end.decode(len(history), q)
    assert tag == "trial" and 0 <= i < j < end.H - 2
    return trial(history, i, j)


def invert(x, b):
    return ~x if b else x


class Tape:
    def __init__(self, K):
        self.K = K
        n = 3 * K
        span = 14 * K + 2
        m = 6 * K + 1
        self.p = Plan(23 * K + 5, n + m * span)
        self.spans = []
        self.labels = {i: ZERO for i in range(n, self.p.used)}
        self.flags = [n + j * span for j in range(m)]
        self.looks = []

    def edge(self, i, j, x):
        # Forbid x,0 in the given order.
        block = [(i, ~x), (j, ZERO)]
        self.spans.append(block)
        self.p.edge(*block)

    def remember(self, x):
        for key in (~x, x):
            i = self.p.site()
            self.edge(i, self.p.site(), key)

    def table(self, N):
        sites = [self.p.site() for _ in range(4 * N)]
        # Put the reference zeros in private pairs too. Both taps now
        # satisfy the same Stored premise, including the unused columns.
        for i in range(2 * N, 4 * N, 2):
            self.edge(sites[i], sites[i + 1], ~ZERO)
        return sites

    def put(self, table, r, x):
        i = table[2 * r]
        self.edge(i, i + 1, ~x)
        self.edge(self.p.site(), self.p.site(), x)

    def move(self, bits, undo):
        # Use distinct endpoints in two intervals, one for variable
        # gaps D-4*i, the other for the fixed reference distance D.
        stride = 4 * len(bits)
        for mirror in (False, True):
            space = [self.p.site() for _ in range(stride + len(bits))]
            unused = set(space)
            for i, b in enumerate(bits):
                j = stride + i if mirror else stride - 3 * i
                self.edge(space[i], space[j], invert(b, undo ^ mirror))
                unused.remove(space[i])
                unused.remove(space[j])
            for v in unused:
                self.labels[v] = ZERO

    def lookup(self, table, bits):
        # j=sum(i*b_i). The caller of this function proves it is in range.
        self.move(bits, False)
        p = self.p
        prefix = [(o.left, o.right, *o.if_zero) for o in p.calls]
        pos = (
            wire(p.end, prefix)
            - 1
            - p.end.right(len(prefix), ("trial", table[1], table[-1]))
        )
        response = Choice(("left", len(prefix), pos))
        self.looks.append((len(prefix), pos, table[1], table[-1]))
        self.remember(response)
        self.move(bits, True)
        return response

    def compile(self):
        K, p = self.K, self.p
        regs = self.table(3 * K)
        for i in range(2 * K):
            x = source(3 * i + 2, i + 1)
            self.labels[i] = x
            self.labels[self.flags[i] + 1] = ~ZERO
            self.put(regs, i, x)
        for k in range(K):
            z = 2 * K + k
            r = 6 * K + 20 * k
            a, b = [
                self.lookup(regs, [source(r + off, i + 1) for i in range(z)])
                for off in (2, 4)
            ]
            truth = self.table(4)
            for q in range(4):
                self.put(truth, q, source(r + 5 * q + 3, z + 1))
                flag = self.flags[2 * K + 4 * k + q]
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


def values(xs, gates):
    w = list(xs)
    for i, j, t in gates:
        w.append(t[2 * w[i] + w[j]])
    return w


def check(tape, xs, gates):
    w = values(xs, gates)
    probes = tape.looks
    p = tape.p
    target = (2 * w[-1] - 1) * len(w)
    yes = data(xs, gates, target)
    no = data(xs, gates, -target)
    H, C = pack(*yes)
    H2, D = pack(*no)
    assert H == H2 == p.H
    h, cost = run(p, C, left=decode)
    assert cost["left"] == 3 * len(gates)
    assert run(p, D, left=decode) == (h, cost)
    y = terminal(p, h)
    assert y[: len(w)] == w and satisfies(yes[1], y) and satisfies(C, y)
    assert not satisfies(D, y) and not satisfies(no[1], y)
    assert all((y[i], y[j]) != (a, b) for i, j, a, b in h)
    # Confirm all the actual physical displacements, including every
    # returned signed truth-table selection.
    indices = []
    for t, (i, j, _) in enumerate(gates):
        for v in (i, j, 2 * w[i] + w[j]):
            turn, pos, first, last = probes[len(indices)]
            q = wire(p.end, h[:turn]) - 1 - pos
            assert p.end.decode(turn, q) == ("trial", first + 2 * v, last - 2 * v)
            indices.append(v)
    return tuple(indices), cost


def verify(K, count):
    tape = Tape(K).compile()
    rng = Random(3713 + K)

    def sample(k):
        i, j = rng.sample(range(2 * K + k), 2)
        return i, j, [rng.randrange(2) for _ in range(4)]

    if K == 1:
        stream = (
            (x, [(i, j, f)])
            for x in product((0, 1), repeat=2)
            for i, j in ((0, 1), (1, 0))
            for f in product((0, 1), repeat=4)
        )
    else:
        stream = (
            ([rng.randrange(2) for _ in range(2 * K)], [sample(k) for k in range(K)])
            for _ in range(count)
        )
    seen = set()
    total = 0
    for x, g in stream:
        trace, cost = check(tape, x, g)
        seen.add(trace)
        total += 1
    assert len(seen) == 8 if K == 1 else len(seen) > 1
    print(
        "gates",
        K,
        "true & dead",
        total,
        "address traces",
        len(seen),
        "total turns",
        tape.p.turns,
        "named",
        tape.p.used,
        "cost",
        cost,
        flush=True,
    )


if __name__ == "__main__":
    for k, m in ((1, None), (2, 32), (5, 16), (12, 3)):
        verify(k, m)
