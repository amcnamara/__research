"""One rare row can carry all advantages from affine shift exclusions.

Print the three projections of a rank-two derivative separately, keeping
the layout, sign convention, late draw and public choice rule fixed.
"""

from collections import Counter
from fractions import Fraction as F
from functools import partial, reduce
from itertools import product
from operator import xor
from random import Random

from pairing_hidden_affine_factors_at_a_genuine_power_reading import (
    PAD,
    SIZE,
    bit,
    circuit,
    make_source,
    packed,
    parity,
    product_gate,
    quad,
    quotient,
    read,
    relabel,
    rename,
    satisfied,
    ternary,
)

X = 9
ROWS = ((1, 0), (0, 1), (1, 1))
TEST = (422125, -1085342)


def syndrome(w):
    s, d = w >> 4, (w & 15) ^ X
    return s | ((0 if s else d) << 1) | (quad(d) << 5)


def simple(u):
    return ((u & 5) << 1) | ((u & 10) >> 1)


def ask(u, alpha, beta):
    # Reject the corner s=1 and <Bu,x>=q(u)+<Bu,X>.
    # X is the public shift in the equations, not a supplied solution.
    vector = simple(u)
    return (
        (alpha << 4) ^ (beta * vector),
        1 ^ alpha ^ (beta & (quad(u) ^ parity(vector & X))),
    )


def profiles():
    kernel = range(32)
    assert [w for w in kernel if syndrome(w) == 0] == [X]
    allowed = [
        w for w in kernel if all(syndrome(w ^ u) != syndrome(w) for u in range(1, 32))
    ]
    assert allowed == list(range(16))
    # All affine shift exclusions together allow every four-bit vector.
    score = Counter()
    counts = Counter()
    for u in range(1, 16):
        corners = set()
        for w in kernel:
            diff = syndrome(w ^ u) ^ syndrome(w)
            corners.add(diff)
            assert diff == (
                (u << 1 if w < 16 else 0)
                | ((quad(u) ^ parity(simple(u) & (w ^ X))) << 5)
            )
            assert (not diff) == all(
                parity(mask & w) != value
                for mask, value in [ask(u, *r) for r in ROWS[:2]]
            )
        assert len(corners) == 4 and 0 in corners
        signs = []
        for row in ROWS:
            mask, sign = ask(u, *row)
            value = 1 - 2 * (parity(mask & X) ^ sign)
            possible = {parity(mask & w) for w in allowed}
            assert possible == ({0} if row == (1, 0) else {0, 1})
            score[row] += value
            counts[mask] += 1
            signs.append(value)
        assert signs[0] == 1 and signs[1] + signs[2] == 0
    assert tuple(score[r] for r in ROWS) == (15, -3, 3)
    assert counts[16] == 15 and all(counts[i] == 1 for i in range(1, 32) if i != 16)
    print(
        "three signed sums",
        score,
        "full nonzero mean",
        F(1 + score[0, 1] + score[1, 1], 31),
        flush=True,
    )


def source(u, alpha, beta, *, flip=0):
    mask, demand = ask(u, alpha, beta)
    rng = Random(504)
    first = rng.randrange(32)
    base = first ^ reduce(xor, (rng.randrange(32) for _ in range(4)))
    delta = base ^ ((mask & 15) << 1) ^ flip
    rows, truth, val, m = make_source(first_row_delta=delta)
    assert m == 259

    def remove(c):
        for clause in ternary(c, PAD):
            rows.remove(clause)

    def pin(t):
        rows.extend(ternary((t,), PAD))

    for i in range(260, 264):
        remove((-i,))
    # Guard the four original units and actually impose the extra
    # quadratic by two products and their equality.
    zeros = []
    for i in range(4):
        t = (36 + i) * (-1 if X >> i & 1 else 1)
        zeros.append(t)
        remove((-t,))
        rows.extend(ternary((-t, 260), PAD))
    pin(-260)
    for j in range(2):
        rows.extend(product_gate(261 + j, zeros[2 * j], zeros[2 * j + 1], PAD))
    for i, j in ((261, 262), (262, 261)):
        rows.extend(ternary((-i, j), PAD))
    # Insert the zero selector s in the first share by substituting a
    # signed copy for its start constant. All aggregate gates are retained.
    if alpha:
        start = -260 if (first ^ delta) & 1 else 260
        remove((45 if start < 0 else -45,))
        rows.extend(ternary((-45, start), PAD))
        rows.extend(ternary((45, -start), PAD))
    pin(263 if demand else -263)
    truth |= demand << 262
    assert all(len({abs(t) for t in clause}) == 3 for clause in rows)
    assert all(any(bit(truth, t) for t in clause) for clause in rows)
    assert (bit(truth, 74), bit(truth, 263)) == (parity(mask & X) ^ flip, demand)
    return rows, truth, val, 263


def physical(a, b, loops, images):
    vals = [packed(t, loops) for t in (a, b)]
    match = [1 ^ reduce(xor, (bit(t, i) for i in TEST)) for t in (a, b)]
    assert match[0] == match[1] and vals[0] ^ vals[1] in images
    win = 0
    for target, mask, i in product(images, range(256), range(8)):
        flag = parity(target & mask)
        outcomes = [
            parity(v & mask) ^ ((v >> i & 1) & (s ^ flag)) for v, s in zip(vals, match)
        ]
        win += outcomes[0] ^ outcomes[1]
    return F(win, len(images) * 256 * 8)


def signed(u, alpha, beta):
    case = partial(source, u, alpha, beta)
    printer, actual = circuit(400, source=case)
    n, rows = printer.full()
    cols, clauses = rename(n, rows, Random(847))
    del rows
    print("signed", u, alpha, beta, n, len(clauses), flush=True)
    model = read(n, clauses, power=4)
    cells, images = quotient(model, 256)
    assert not model.unsafe and n == SIZE
    assert tuple(g.bit_length() for g in cells) == model.loops
    assert all(g.bit_count() == 1 for g in cells)
    assert len(images) == 8 and all(g.bit_count() == 4 for g in images)
    assert tuple(cols[i] for i in (74, 263)) == TEST
    a, b = (relabel(w, cols) for w in printer.pair(actual))
    assert satisfied(clauses, a, b)
    value = physical(a, b, model.loops, images)
    mask, demand = ask(u, alpha, beta)
    assert value == F(1, 2) + F(1 - 2 * (parity(mask & X) ^ demand), 32)
    _, other, _, _ = case(flip=1)
    c, d = (relabel(w, cols) for w in printer.pair(other))
    assert packed(a ^ b, model.loops) != packed(c ^ d, model.loops)
    substitute = (value + physical(c, d, model.loops, images)) / 2
    assert substitute == F(1, 2)
    print("actual", value, "matched", substitute, flush=True)
    return value - substitute


if __name__ == "__main__":
    profiles()
    assert [signed(3, *r) for r in ROWS] == [F(1, 32), F(1, 32), -F(1, 32)]
