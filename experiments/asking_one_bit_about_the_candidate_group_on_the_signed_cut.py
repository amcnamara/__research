"""A fixed two-bit power source, one old answer and two feedback bits.

The small physical layout is the 400/847 control. A separate four-point
calculation varies a whole first affine row and sees the cost of choosing
a partition after that row. It does not claim large-parameter tails.
"""

from collections import Counter
from fractions import Fraction
from random import Random

from checking_eight_equal_gains_on_the_signed_public_diagonal import (
    circuit, make_source, rename, relabel, satisfied,
)
from measuring_a_majority_twice_on_the_signed_address import (
    change_bits, bit,
)


def parity(x):
    return x.bit_count() % 2


def code(y):
    # In F4, y^3 is the nonzero flag. Store y and y^3.
    return y | (int(bool(y)) << 2)


def feedback(signs, blocks):
    """Use diagonal 3 on a negative block, a fair mask otherwise."""
    return tuple(sum(signs[y] for y in part) < 0 for part in blocks)


def main():
    f, _ = circuit(400, source=lambda: make_source(0))
    n, raw = f.full()
    perm, clauses = rename(n, raw, Random(847))
    del raw
    print("layout", n, len(clauses), flush=True)
    inputs = range(4)
    cases = [make_source(code(y)) for y in inputs]
    base = cases[0][0]
    edited = {j for rows, *_ in cases for j, row in enumerate(rows)
              if row != base[j]}
    assert len(edited) == 12

    def signed(row):
        return tuple(perm[t] if t > 0 else -perm[-t] for t in row)

    index = {frozenset(signed(base[j])): j for j in edited}
    positions = {abs(t) for row in index for t in row}
    slots = {}
    for i, row in enumerate(clauses):
        if abs(row[0]) in positions:
            j = index.get(frozenset(row))
            if j is not None:
                assert j not in slots
                seq = signed(base[j])
                slots[j] = i, tuple(seq.index(t) for t in row)
    assert set(slots) == edited
    # Evaluate on public proposals. These operations use only fixed
    # exterior data. No true y is given to the receiver.
    masks = [change_bits(f, z) for z in range(32)]
    assert masks[8:] == masks[:8] * 3
    assert all(j.bit_count() == 4 for j in masks)
    table = [1 - 2 * ((j >> 3) & 1) for j in masks]
    assert sum(table) == 0
    roots = [z for _, _, z, _ in cases]
    signs = [table[z] for z in roots]
    coarse = (tuple(inputs),)
    split = ((0, 1), (2, 3))
    assert feedback(signs, coarse) == (False,)
    message = feedback(signs, split)
    assert message == (False, True)
    tag = [abs(perm[f.tags[j, j]]) for j in range(8)]
    real = synthetic = 0
    for y, (rows, word, z, _) in enumerate(cases):
        for j, (i, order) in slots.items():
            c = signed(rows[j])
            clauses[i] = tuple(c[t] for t in order)
        x0, x1 = (relabel(v, perm) for v in f.pair(word))
        assert satisfied(clauses, x0, x1)
        observed = sum(bit(x0 ^ x1, t) << j for j, t in enumerate(tag))
        assert observed == masks[z]
        reply = message[y >> 1]
        for coin in range(256):
            action = 8 if reply else coin
            real += parity(action & observed)
            synthetic += sum(parity(action & v) for v in masks)
    print("physical", roots, signs, message,
          Fraction(real, 1024), Fraction(synthetic, 32768))
    assert (real, synthetic) == (768, 16384)
    # Now vary the constant and coefficients of the first additive row.
    # Every four-sign string is hit equally on this tiny code.
    census = Counter()
    gain = [0, 0, 0, 0]
    for r in range(32):
        terms = tuple(table[z ^ parity(r & (1 | code(y) << 1))]
                      for y, z in enumerate(roots))
        census[terms] += 1
        for j, blocks in enumerate((coarse, split, tuple((i,) for i in inputs))):
            decisions = feedback(terms, blocks)
            gain[j] -= sum(terms[y] * decisions[b]
                           for b, part in enumerate(blocks) for y in part)
        # Free choice of a two-cell partition by the sign itself.
        gain[3] -= sum(t for t in terms if t < 0)
    assert len(census) == 16 and set(census.values()) == {2}
    assert gain == [24, 32, 64, 64]
    print("first row", len(census), [Fraction(x, 128) for x in gain])


if __name__ == "__main__":
    main()
