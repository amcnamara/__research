"""Anonymous quadratic questions at all 32 genuine readings of the signed print.

The original group chart is used only to score the resulting table afterwards.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from random import Random
from unittest.mock import patch

from one_answer_after_the_public_power_coordinates_are_chosen import (
    flip,
    groups,
    incidence,
    key,
    late,
    old,
    old_bit,
    parity,
    read,
)


def questions(n, rows):
    values, clauses, B, reps = read(n, rows)
    tests, index, cols = groups(values, B)
    # A line of two points in the binary 3-space is the intersection
    # of two independent affine planes, for EVERY hidden labeling.
    out = []
    for i, j in combinations(range(8), 2):
        u = (1 << i) | (1 << j)
        answers = [parity(u & v) for v in cols]
        # Quadratics on powers need not be affine on powers. Send all eight
        # evaluations at this reduced size, including the odd residual.
        packet = sum(a << t for t, a in enumerate(answers))
        out.append((u, packet))
    print("odd responses", sum(parity(packet) for _, packet in out), flush=True)
    tables = []
    original = old.restore(clauses)
    for t, v in enumerate(reps):
        moved = flip(clauses, original ^ v)
        assert old.restore(moved) == v
        assert all(any(old.early.bit(v, x) for x in c) for c in moved)
        assert key.key(v, B) == t
        responses = [one_answer(msg, moved, B, tests) for _, msg in out]
        # Keep the mask when the return says yes. Otherwise use a fair cut.
        table = [
            sum(
                2 * parity(u & point) if choose else 1
                for (u, _), choose in zip(out, responses)
            )
            for point in cols
        ]
        assert table[index[t]] == 44
        tables.append(table)
    return cols, index, tables


def one_answer(msg, moved, B, tests):
    # Reuse the old-side odd literal equations. They are known to hold
    # only for this special old source. The receiver sees only this bit.
    idx = sum(old_bit(moved, B, q) << j for j, q in enumerate(tests))
    return (msg >> idx) & 1


def test():
    C, x = old.plant(0)
    data = old.source(C, x, 713)
    with patch.object(late, "PAD", old.PAD):
        f, _ = late.circuit(400, source=lambda: data)
    loops = [f.tags[i, i] for i in range(8)]
    n, rows = f.full()
    del f
    perm, rows = late.rename(n, rows, Random(847))
    print("print", n, len(rows), flush=True)
    cols, index, tables = questions(n, rows)
    # Only the scoring harness sees the original labels.
    order = incidence(n, rows)
    chart = [order.index(abs(perm[t])) for t in loops]
    raw = [sum(((c >> j) & 1) << i for i, j in enumerate(chart)) for c in cols]
    assert sorted(raw) == sorted(late.chord(late.high(late.H, u)) for u in late.X)
    linear = [sum(parity(a & i) << i for i in range(8)) for a in range(1, 8)]
    failed = [i for i, v in enumerate(raw) if not any(parity(a & v) for a in linear)]
    assert {raw[i] for i in failed} == {102, 60}
    cases = Counter()
    for i, table in zip(index, tables):
        if i not in failed:
            continue
        real = F(table[i], 56)
        fake = F(sum(table), 56 * 8)
        restricted = F(sum(table[j] for j in failed), 56 * len(failed))
        cases[real, fake, restricted] += 1
    print("failed", failed, "rates", cases)
    assert cases == Counter(
        {(F(11, 14), F(31, 56), F(9, 14)): 4, (F(11, 14), F(4, 7), F(9, 14)): 4}
    )
    # A five-bit draw with fair fallback at 28..31.
    paid = Counter()
    for (a, b, c), count in cases.items():
        paid[tuple((7 * x + F(1, 2)) / 8 for x in (a, b, c))] += count
    print("paid", paid)
    assert all(a == F(3, 4) and c == F(5, 8) for a, b, c in paid)


if __name__ == "__main__":
    test()
