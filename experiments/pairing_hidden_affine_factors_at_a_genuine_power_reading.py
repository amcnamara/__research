"""Finite signed test of hidden factors on opposite sides of a product row.

Two hidden activations use all four old bits. One sees U and not V, the
other V and not U. The reader supplies a fixed literal correction; it
gets no solution, generator labels, or representative of the real root.
"""

from fractions import Fraction as F
from functools import partial, reduce
from itertools import product
from operator import xor
from random import Random

from checking_eight_equal_gains_on_the_signed_public_diagonal import (
    circuit,
    make_source,
    packed,
    parity,
    quotient,
    read,
    relabel,
    rename,
    satisfied,
)
from reading_a_free_suffix_after_the_hidden_odd_powers import (
    PAD,
    bit,
    product_gate,
    ternary,
)

K = range(16)
SIGNS = (-1085342, 980124, 422125)
SIZE = 1110940


def mul(a, b):
    out = 0
    for _ in range(4):
        if b & 1:
            out ^= a
        a = (a << 1) ^ (19 if a & 8 else 0)
        b >>= 1
    return out


def quad(a):
    return (a & (a >> 1) & 1) ^ ((a >> 2) & (a >> 3) & 1)


def chi(x, v):
    return 1 - 2 * parity(x & v)


def score(x, u, v, w, s):
    d = sum(parity(x & mul(1 << i, v)) << i for i in range(4))
    return (
        1 - 2 * (quad(u ^ x) ^ s),
        1 - 2 * (quad(d) ^ parity(d & x) ^ parity(w & x) ^ s),
        chi(x, mul(u, v) ^ w),
    )


def source(u, v, w, s, *, check=True, flip=0):
    # Replace just the first row of the first measurement so that its
    # aggregate is exactly X dot (UV+W). Keep the other four measurements.
    rng = Random(504)
    base = reduce(xor, (rng.randrange(32) for _ in range(5)))
    rows, truth, val, m = make_source(
        first_row_delta=base ^ ((mul(u, v) ^ w) << 1) ^ flip
    )
    assert m == 259
    pad = [c for i in range(m + 1, PAD + 1) for c in ternary((-i,), PAD)]
    assert rows[-len(pad) :] == pad
    del rows[-len(pad) :]

    def gate(kind, j, k=None):
        nonlocal m, truth
        m += 1
        if kind == "and":
            rows.extend(product_gate(m, j, k, PAD))
            z = bit(truth, j) & bit(truth, k)
        elif kind == "xor":
            rows.extend(
                (a * j, b * k, -a * b * m) for a, b in product((1, -1), repeat=2)
            )
            z = bit(truth, j) ^ bit(truth, k)
        elif kind == "copy":
            rows.extend(ternary((m, -j), PAD))
            rows.extend(ternary((-m, j), PAD))
            z = bit(truth, j)
        else:
            assert kind == "zero"
            rows.extend(ternary((-m,), PAD))
            z = 0
        truth |= z << (m - 1)
        return m

    old = list(range(36, 40))

    def form(a):
        z = gate("zero", 0)
        for i, b in enumerate(old):
            z = gate("xor", z, b) if a >> i & 1 else gate("copy", z)
        return z

    def bent(bits):
        a, b, c, d = bits
        return gate("xor", gate("and", a, b), gate("and", c, d))

    first = bent([j * (-1 if u >> i & 1 else 1) for i, j in enumerate(old)])
    lhs = gate("copy", -first if s else first)
    dual = [form(mul(1 << i, v)) for i in range(4)]
    last = bent(dual)
    products = [gate("and", a, b) for a, b in zip(dual, old)]
    for j in [*products, form(w)]:
        last = gate("xor", last, j)
    rhs = gate("copy", -last if s else last)
    assert (lhs, rhs) == (263, 301)
    for i in range(m + 1, PAD + 1):
        rows.extend(ternary((-i,), PAD))
    assert tuple(
        1 - 2 * bit(truth, j) for j in (lhs, rhs, -74 if flip else 74)
    ) == score(9, u, v, w, s)
    if check:
        assert all(any(bit(truth, j) for j in clause) for clause in rows)
    return rows, truth, val, m


def physical(a, b, loops, images):
    """Rate of the public correction on an actual pair, over all tapes."""
    vals = [packed(w, loops) for w in (a, b)]
    match = [1 ^ reduce(xor, (bit(t, j) for j in SIGNS)) for t in (a, b)]
    wins = 0
    for target, mask, i in product(images, range(256), range(8)):
        flag = parity(mask & target)
        x, y = (
            parity(v & mask) ^ ((v >> i & 1) & (w ^ flag)) for v, w in zip(vals, match)
        )
        wins += x ^ y
    return F(wins, len(images) * 256 * 8)


def signed(params):
    printer, actual = circuit(400, source=partial(source, *params))
    n, rows = printer.full()
    cols, clauses = rename(n, rows, Random(847))
    del rows
    print("signed", params, n, len(clauses), flush=True)
    model = read(n, clauses, power=4)
    cells, images = quotient(model, 256)
    assert tuple(g.bit_length() for g in cells) == model.loops
    assert all(g.bit_count() == 1 for g in cells)
    assert n == SIZE and len(images) == 8 and all(v.bit_count() == 4 for v in images)
    # The two physical names and the first aggregate were fixed in the
    # receiver. The following facts use the generator only in verification.
    assert tuple(cols[i] for i in (263, 301, 74)) == SIGNS
    a, b = (relabel(w, cols) for w in printer.pair(actual))
    assert satisfied(clauses, a, b)
    value = physical(a, b, model.loops, images)
    z = reduce(lambda x, y: x * y, score(9, *params))
    assert value == F(1, 2) + F(z, 32)
    assert packed(a ^ b, model.loops) in images
    # Invert one untapped constant share, then recompute *every* early
    # chain and the late gates. The public clauses and reader stay fixed.
    # This is a counterfactual. Only a,b have to satisfy these clauses.
    _, other, _, _ = source(*params, flip=1)
    c, d = (relabel(w, cols) for w in printer.pair(other))
    assert packed(c ^ d, model.loops) in images
    assert packed(c ^ d, model.loops) != packed(a ^ b, model.loops)
    substitute = (value + physical(c, d, model.loops, images)) / 2
    assert substitute == F(1, 2)
    print("actual", value, "substitute", substitute, flush=True)


def exact():
    assert all({mul(u, v) for u in K} == set(K) for v in range(1, 16))
    assert all(
        sum((1 - 2 * quad(u)) * chi(u, d) for u in K) == 4 * (1 - 2 * quad(d))
        for d in K
    )
    pairs = {}
    joint = [0] * 4
    total = 0
    for u, v, w, s in product(K, K, K, (0, 1)):
        a, b, t = score(9, u, v, w, s)
        for i, x in enumerate((t, a * t, b * t, a * b * t)):
            joint[i] += x
        pairs.setdefault(a * b * t, (u, v, w, s))
        total += 1
        # All 8192 settings of the generator, including the actual old
        # word on the two hidden factors. No use of a guessed input.
        source(u, v, w, s)
    assert total == 8192 and joint == [0, 0, 0, 2048]
    print(
        "scores", joint, total, "actual", F(1, 2) + F(joint[-1], 32 * total), flush=True
    )

    # Public profile A=1. All the squared correlation comes from U=U'.
    # Also test the full-rank public controls A_d=chi_d(UV). A supplied
    # matching d is a control, not an algorithm for finding the hidden d.
    for d in K:
        sums = [
            sum(chi(d ^ 9, mul(u ^ j, v)) for v in K)
            for u, j in product(K, K)
            if u != j
        ]
        assert set(sums) == ({16} if d == 9 else {0})
    print("off-diagonal zero for 15 controls, one for the matching label")
    return pairs


if __name__ == "__main__":
    for inputs in exact().values():
        signed(inputs)
