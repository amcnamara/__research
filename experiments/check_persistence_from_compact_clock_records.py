"""Finite check of a rectangular proof from a short execution record.

The printer has time-major records. Only the reference engine retains a
tape. A local verifier derives each visited read using a block of T+1
slots, with an extra head-location assertion for each potential cell.
"""

from collections import Counter
from dataclasses import dataclass, replace
from itertools import product
from random import Random


@dataclass(frozen=True)
class Row:
    state: int
    head: int
    read: int
    prev: int


@dataclass(frozen=True)
class Machine:
    start: str
    rules: tuple
    stop: int

    def initial(self, cell):
        return int(self.start[cell]) if 0 <= cell < len(self.start) else 2

    def move(self, row):
        if row.state >= self.stop:
            return row.state, row.read, 0  # a stopped machine persists
        return self.rules[row.state][row.read]

    def execute(self, cap):
        state = head = 0
        tape = {}
        previous = {}
        run = []
        for t in range(cap):
            value = tape.get(head, self.initial(head))
            row = Row(state, head, value, previous.get(head, -1))
            run.append(row)
            previous[head] = t
            state, tape[head], direction = self.move(row)
            head += direction
        return run, state == self.stop + 1


def accept_line(machine, rows, t, cell):
    """Check the stated head mark at a named site by its local update."""
    now = rows[t].head == cell
    if not t:
        return now == (cell == 0)
    prev = rows[t-1]
    return now == (prev.head == cell - machine.move(prev)[2])


def read_line(machine, rows, t, u):
    """Slot u at time t, with t and u both direct parts of the address."""
    row = rows[t]
    if u < row.prev or u > t:
        return True
    if u == -1:
        return machine.initial(row.head) == row.read
    if u == t:
        return row.prev < t
    earlier = rows[u]
    if u == row.prev:
        return earlier.head == row.head and machine.move(earlier)[1] == row.read
    return earlier.head != row.head


def certify(machine, rows):
    for t, row in enumerate(rows):
        state = 0 if not t else machine.move(rows[t-1])[0]
        if not (-t <= row.head <= t and row.state == state and -1 <= row.prev < t):
            return None
        # Only these locations could disagree. Check the complete grid
        # separately on a small sample.
        sites = {row.head, 0 if not t else rows[t-1].head + machine.move(rows[t-1])[2]}
        if not all(accept_line(machine, rows, t, c) for c in sites):
            return None
        if not all(read_line(machine, rows, t, u) for u in range(row.prev, t+1)):
            return None
    return machine.move(rows[-1])[0] == machine.stop + 1


def test():
    rng = Random(121649)
    counts, rejected = Counter(), Counter()
    for n, cap, sample in product((0, 4, 9), (9, 17, 32), range(12)):
        table = tuple(tuple((rng.randrange(6), rng.randrange(3), rng.choice((-1, 0, 1)))
                            for _ in range(3)) for _ in range(4))
        machine = Machine("".join(rng.choice("01") for _ in range(n)), table, 4)
        rows, outcome = machine.execute(cap)
        assert certify(machine, rows) == outcome
        counts["positive" if outcome else "negative"] += 1
        for t in range(cap):
            for c in range(-cap, cap+1):
                assert accept_line(machine, rows, t, c)
                counts["head"] += 1
            for u in range(-1, cap):
                assert read_line(machine, rows, t, u)
                counts["read"] += 1
        for t, row in enumerate(rows):
            for name, values in (("read", range(3)), ("state", range(6)),
                                 ("head", range(-t, t+1)), ("prev", range(-1, t))):
                for v in values:
                    if getattr(row, name) == v:
                        continue
                    rows[t] = replace(row, **{name: v})
                    assert certify(machine, rows) is None
                    rejected[name] += 1
            rows[t] = row
    print("local slots", dict(counts), "tampered fields", dict(rejected))


def hostile():
    # A previous write of the correct symbol need not be the last one.
    # Omitting all intervening head assertions would accept this changed read.
    machine = Machine("0", (((1, 1, 0),) * 3, ((0, 0, 0),) * 3), 2)
    rows, _ = machine.execute(6)
    rows[4] = replace(rows[4], read=1, prev=2)
    assert read_line(machine, rows, 4, 2) and not read_line(machine, rows, 4, 3)
    assert certify(machine, rows) is None
    print("same-cell stale source rejected at intermediate slot 3")


def packing():
    # One sample record layout using fewer than 128*n bits per tick.
    checks = 0
    for exponent, k in ((8, 1), (8, 2), (11, 3), (16, 4), (8, 16)):
        C = exponent * k
        for n in range(4096, 65537, 4096):
            h = (n - 3 * n.bit_length()) // C
            m = 1 << h
            T = (m**exponent + 2)**k
            assert 128*n*(T+1) < 1 << n
            assert n - 3 * n.bit_length() - C < C*h <= n - 3 * n.bit_length()
            checks += 1
    print("record capacities", checks)


if __name__ == "__main__":
    test()
    hostile()
    packing()
