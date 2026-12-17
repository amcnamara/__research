"""Pair scores on four signed physical reprints of the reduced odd-power test.

The calibrated law only sees the numbered clauses. The second score uses
public generator coins like a reduction, including the row and group order.
It ignores every old clause. A fixed four-bit dummy aligns on one old word
and fails on another. Neither the true bit nor a dummy label is an input
to the score at a proposed root.
"""
from fractions import Fraction as F
from functools import partial
from random import Random

from checking_eight_equal_gains_on_the_signed_public_diagonal import (
    H, X, calibrated, chord, circuit, high, make_source, packed, parity,
    quotient, read, relabel, rename, satisfied, sign,
)


def probabilities(law, raw):
    """Exact mask mean over live integer intervals and every fallback."""
    total = 1 << law.width
    weights = [v - u for u, v in zip([0] + law.cdf, law.cdf)]
    return tuple(F(sum(k * sign(a, x) for a, k in enumerate(weights)), total)
                 for x in raw)  # nonzero x cancels the fair fallback


def generator_score(raw, coeff, dummy):
    """Real mask distribution. First guess a root uniformly. Condition the
    mask on one parity by correcting a pivot. Include wrong guesses.
    """
    result = [0] * len(raw)
    for root, target in enumerate(raw):
        low = target & -target
        wanted = parity(coeff & dummy) ^ (root & 1)
        for uniform in range(256):
            mask = uniform ^ (low if parity(uniform & target) != wanted else 0)
            assert parity(mask & target) == wanted
            for i, x in enumerate(raw):
                result[i] += sign(mask, x)
    scores = tuple(F(v, 256 * len(raw)) for v in result)
    assert scores == tuple(F(sign(coeff, dummy) * (-1)**(i & 1), 8)
                           for i in range(len(raw)))
    return scores


def one(t, seed, old):
    delta = 2 << t
    source = partial(make_source, old, first_row_delta=delta)
    case = circuit(seed, source=source)
    if case is None:
        return None
    printer, actual = case
    val = source()[2]
    n, rows = printer.full()
    cols, clauses = rename(n, rows, Random(847 + t))
    a, b = (relabel(w, cols) for w in printer.pair(actual))
    assert satisfied(clauses, a, b)
    model = read(n, clauses, power=4)
    assert not model.unsafe and model.dimension == 2 and model.calls == 32
    cells, changes = quotient(model, 256)
    law = calibrated(cells, changes, 2)
    assert law and all(v.bit_count() == 1 for v in cells)
    # Align the reduction using only the print's generator data.
    order = [cells.index(1 << (abs(cols[printer.tags[i, i]]) - 1)) for i in range(8)]
    raw = [sum(1 << order[i] for i in range(8)
               if chord(high(H, x)) >> i & 1) for x in X]
    assert set(raw) == set(changes)
    named = sum(parity((a ^ b) & mask) << i for i, mask in enumerate(cells))
    assert named == raw[val & 7]
    mu = probabilities(law, raw)
    assert {(1 - m) / 2 for m in mu} == {F(10134233, 16777216)}
    coeff = (Random(504).randrange(32) ^ delta) >> 1
    tables = [mu, generator_score(raw, coeff, 0), generator_score(raw, coeff, 6)]
    print('signed', t, seed, n, len(rows), 'actual root', val & 7,
          'physical change', named, flush=True)
    return val, tables


def paired(values, word):
    # One fake translation for BOTH reprints, so the diagonal survives.
    return sum(x * y * sign((1 << i) ^ (1 << j), word)
               for i, x in enumerate(values) for j, y in enumerate(values)) / 16


def check():
    old = 9  # truth used by the printer and checker only
    base = make_source(old)[2]
    by_t = []
    for t in range(4):
        view = next(v for seed in range(400 + 10*t, 410 + 10*t)
                    if (v := one(t, seed, old)) is not None)
        val, scores = view
        assert val == base ^ ((old >> t) & 1)
        by_t.append([(r[base & 7] - r[(base & 7) ^ 1]) / 2 for r in scores])
    for values, expected in zip(zip(*by_t), (0, 0, F(1, 64))):
        actual = paired(values, old)
        fake = sum(paired(values, old ^ i) for i in range(16)) / 16
        assert actual == expected and fake == sum(v*v for v in values) / 16
        assert paired(values, 3) == 0
        print('derivatives', tuple(map(str, values)), 'real', actual,
              'matched', fake, 'excess', actual - fake)
    # Independent of the high labels and the base bit's affine constant.
    assert all(sum(sign(p, x ^ target) for p in range(16)) == 0
               for x in (3, 9) for target in (0, 6))
    assert all(paired([F(sign(p ^ (1 << t), 6), 8) for t in range(4)], x)
               == (F(1, 64) if x == 9 else 0)
               for p in range(16) for x in (3, 9))


if __name__ == "__main__":
    check()
