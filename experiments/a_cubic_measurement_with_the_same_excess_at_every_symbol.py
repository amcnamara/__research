"""An actual signed score above fair from distinct, high-rank pairs.

Averages over U,V are exact. Supplied field elements set the measurement
in the source. The signed reader has only the arity and list of clauses.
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
    quotient,
    read,
    relabel,
    rename,
    satisfied,
    ternary,
)

SIGNS = (422125, 615594, 37527, 663088)
POLARITIES = (
    -606672,
    -903798,
    267858,
    1061270,
    304569,
    -508367,
    373987,
    -726911,
    -817989,
    1097267,
    728441,
    -803367,
    653199,
    -769004,
    928857,
    -854881,
    -938248,
    1042689,
    916624,
    13296,
    148888,
    728826,
    -179118,
    -657681,
    589910,
    -543601,
    -1069723,
    -55663,
    -386373,
    -971565,
    375228,
    250977,
)
LABELS = [*range(16), *range(32, 48)]
Q = range(256)
L = range(4)


def mul(a, b, deg=2, mod=7):
    value = 0
    while b:
        if b & 1:
            value ^= a
        a = (a << 1) ^ (mod if a >> (deg - 1) else 0)
        b >>= 1
    return value


def field(a, b):
    return mul(a, b, 8, 283)


def symbol(x, z):
    val = 0
    for j in reversed(range(4)):
        val = field(val, z) ^ ((x >> j) & 1)
    return val


def tr(a):
    assert a ^ mul(a, a) in (0, 1)
    return a ^ mul(a, a)


def cube(a):
    return mul(a, mul(a, a))


def unpack(x):
    return tuple((x >> (2 * j)) & 3 for j in range(4))


def phi(x):
    a, b, p, r = unpack(x)
    return tr(mul(p ^ mul(a, r), b ^ cube(a)))


H = tuple(phi(x) for x in Q)
S = tuple(1 - 2 * z for z in H)


def third(u, v, x):
    return H[u ^ v ^ x] ^ H[u ^ v] ^ H[u ^ x] ^ H[v ^ x] ^ H[u] ^ H[v] ^ H[x]


def direction(u, v):
    return sum(third(u, v, 1 << i) << i for i in range(8))


def autocount(h):
    c, d, p, r = unpack(h)
    if c:
        return 16 * sum(cube(a) ^ cube(a ^ c) == d for a in L)
    return 0 if d else 64 * sum(mul(a, r) == p for a in L)


def check():
    assert all({field(a, b) for b in Q} == set(Q) for a in Q if a)
    # H is cubic so its third additive difference is trilinear.
    coeff = list(H)
    for j in range(8):
        for i in Q:
            if i >> j & 1:
                coeff[i] ^= coeff[i ^ (1 << j)]
    assert max(i.bit_count() for i, x in enumerate(coeff) if x) == 3
    # G maps a pair to an eight-bit linear functional.
    assert H[0] == 0 and sum(S) == 64
    cost = Counter()
    rows = Counter()
    for h in Q:
        count = sum(S[x] * S[x ^ h] for x in Q)
        assert autocount(h) == count >= 0
        rank = len({direction(h, x) for x in Q}).bit_length() - 1
        if h & 3:
            assert rank == 6
        cost[rank] += count
        rows[rank] += 1
    assert sum(cost.values()) == 4096 and cost[6] == 3072
    assert sum(autocount(h) for h in Q if h & 3) == 3072
    print(
        "order 256 rank histogram",
        dict(rows),
        "autocorrelation sums",
        dict(cost),
        flush=True,
    )

    # Where the frequency of p is nonzero, the transform of H's sign
    # has constant absolute value. This yields an exact signed inversion.
    transforms = [sum(S[x] * (1 - 2 * parity(j & x)) for x in Q) for j in Q]
    for y in Q:
        for beta in Q:
            assert autocount(y ^ beta) - autocount(y ^ beta ^ 32) == 256 * (
                (y == beta) - (y == beta ^ 32)
            )
    assert all(abs(t) == 16 for j, t in enumerate(transforms) if j & 48)
    # The same public table contains no latent x. Nonzero hidden signals
    # at ALL field labels continue after changing the field coordinate.
    assert all(sum(S[x ^ y] for x in Q) == 64 for y in Q)
    print("flat genuine", F(1, 2) + F(sum(S), 32 * 256), "matched", F(1, 2), flush=True)


def tags(x, z, u, v, w, coin):
    y = symbol(x, z)
    return (
        parity((direction(u, v) ^ w) & y),
        H[u ^ y] ^ H[y] ^ coin,
        H[v ^ y] ^ parity(w & y) ^ coin,
        H[u ^ v] ^ H[u] ^ H[v],
    )


def source(z, u, v, w, coin, *, flip=0):
    tables = list(zip(*(tags(x, z, u, v, w, coin) for x in range(16))))
    first, left, right, known = tables
    mask = sum(first[1 << j] << j for j in range(4))
    assert all(first[x] == parity(mask & x) for x in range(16)) and len(set(known)) == 1
    rng = Random(504)
    base = reduce(xor, (rng.randrange(32) for _ in range(5)))
    rows, truth, val, m = make_source(first_row_delta=base ^ (mask << 1) ^ flip)
    assert m == 259
    pad = [c for i in range(m + 1, PAD + 1) for c in ternary((-i,), PAD)]
    assert rows[-len(pad) :] == pad
    del rows[-len(pad) :]

    # Full Boolean monomial basis on the four old names. Both polarities
    # and all zero coefficients have the same fixed slots.
    old = {1 << j: 36 + j for j in range(4)}
    for j in range(1, 16):
        if j not in old:
            m += 1
            old[j] = m
            k = j & -j
            a, b = old[k], old[j ^ k]
            rows.extend(product_gate(m, a, b, PAD))
            truth |= (bit(truth, a) & bit(truth, b)) << (m - 1)
    assert m == 270
    for index, vals in enumerate([left, right, known]):
        co = list(vals)
        for i in range(4):
            for j in range(16):
                if j >> i & 1:
                    co[j] ^= co[j ^ (1 << i)]
        m += 1
        rows.extend(ternary((m if co[0] else -m,), PAD))
        truth |= co[0] << (m - 1)
        if index == 2:
            break
        for j in range(1, 16):
            a, b = m, old[j]
            m += 1
            if co[j]:
                rows.extend(
                    (f * a, g * b, -f * g * m) for f, g in product((1, -1), repeat=2)
                )
            else:
                rows.extend(ternary((m, -a), PAD))
                rows.extend(ternary((-m, a), PAD))
            truth |= (bit(truth, a) ^ (co[j] & bit(truth, b))) << (m - 1)
    assert m == 303
    for label in LABELS:
        m += 1
        sign = H[u ^ v ^ label]
        rows.extend(ternary((m if sign else -m,), PAD))
        truth |= sign << (m - 1)
    for i in range(m + 1, PAD + 1):
        rows.extend(ternary((-i,), PAD))
    bits = tuple(bit(truth, j) for j in (74, 286, 302, 303))
    assert bits == tuple(tab[9] ^ (i == 0 and flip) for i, tab in enumerate(tables))
    assert reduce(xor, bits) == H[u ^ v ^ symbol(9, z)] ^ flip
    assert all(any(bit(truth, j) for j in c) for c in rows)
    return rows, truth, val, m


def physical(a, b, loops, images, extra=(), complement=0):
    vals = [packed(w, loops) for w in (a, b)]
    match = [
        1 ^ complement ^ reduce(xor, (bit(t, j) for j in SIGNS + extra)) for t in (a, b)
    ]
    assert match[0] == match[1]
    assert vals[0] ^ vals[1] in images
    wins = 0
    for target, mask, i in product(images, Q, range(8)):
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
    assert not model.unsafe and n == SIZE
    assert tuple(g.bit_length() for g in cells) == model.loops
    assert all(g.bit_count() == 1 for g in cells)
    assert len(images) == 8 and all(g.bit_count() == 4 for g in images)
    assert tuple(cols[i] for i in (74, 286, 302, 303)) == SIGNS
    assert tuple(cols[i] for i in range(304, 336)) == POLARITIES
    a, b = (relabel(w, cols) for w in printer.pair(actual))
    assert satisfied(clauses, a, b)
    value = physical(a, b, model.loops, images)
    z, u, v, _w, _coin = params
    assert value == F(1, 2) + F(S[u ^ v ^ symbol(9, z)], 32)
    _, other, _, _ = source(*params, flip=1)
    c, d = (relabel(w, cols) for w in printer.pair(other))
    assert packed(a ^ b, model.loops) != packed(c ^ d, model.loops)
    substitute = (value + physical(c, d, model.loops, images)) / 2
    assert substitute == F(1, 2)

    # No indicated successful label. Test both public polarities on
    # each of the sixteen pairs by replaying every tape.
    def rates(e, f):
        return [
            physical(e, f, model.loops, images, (pos,), int(i >= 16))
            for i, pos in enumerate(POLARITIES)
        ]

    genuine, inverted = rates(a, b), rates(c, d)
    assert all(x + y == 1 for x, y in zip(genuine, inverted))
    polarized = [(x + y) / 2 for x, y in zip(genuine[:16], genuine[16:])]
    sym = symbol(9, z)
    for label, cost in enumerate(polarized):
        effect = S[u ^ v ^ sym] * (S[u ^ v ^ label] - S[u ^ v ^ label ^ 32])
        assert cost == F(1, 2) + F(effect, 64)
    print(
        "additional taps", Counter(polarized), "held label", polarized[sym], flush=True
    )
    print("real", value, "fair", substitute, flush=True)


def sample():
    # Keep the first argument, W, symbol position and fair sign fixed.
    # Demand different genuine scores, varying an ordinary second argument.
    z, u, w, coin = 2, 109, 133, 1
    pairs = [(z, u, v, w, coin) for v in (5, 18)]
    first, second = [tags(9, *args) for args in pairs]
    assert first == (0, 0, 0, 1) and second == (1, 0, 1, 0)
    assert (5 ^ 18) & 3 and autocount(5 ^ 18) == 32
    return pairs


if __name__ == "__main__":
    check()
    for args in sample():
        signed(args)
