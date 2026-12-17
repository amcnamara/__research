"""A single measured reply against the actual signed diagonal.

Only the three pin choices and the first affine summand vary. On each
of the eight receiver inputs the two allowed actions are the same.
"""

from fractions import Fraction as F
from itertools import product
from random import Random

from asking_one_bit_about_the_candidate_group_on_the_signed_cut import (
    bit,
    change_bits,
    circuit,
    code,
    make_source,
    relabel,
    rename,
    satisfied,
)

Y = range(3)
ROWS = range(8)


def instances():
    """Keep the same numbered gate slots and check both words in each."""
    f, _ = circuit(400, source=lambda: make_source(0))
    n, raw = f.full()
    perm, clauses = rename(n, raw, Random(847))
    del raw
    cases = {(r, y): make_source(code(y), first_row_delta=r)
             for r, y in product(ROWS, Y)}
    base = cases[0, 0][0]
    edit = {i for old, *_ in cases.values()
            for i, v in enumerate(old) if v != base[i]}
    assert len(edit) == 24

    def signed(row):
        return tuple(perm[v] if v > 0 else -perm[-v] for v in row)

    lookup = {frozenset(signed(base[i])): i for i in edit}
    locations = {abs(j) for row in lookup for j in row}
    slots = {}
    for j, row in enumerate(clauses):
        if abs(row[0]) in locations:
            i = lookup.get(frozenset(row))
            if i is not None:
                assert i not in slots
                order = signed(base[i])
                slots[i] = j, tuple(order.index(v) for v in row)
    assert set(slots) == edit
    print("layout", n, len(clauses), len(edit), flush=True)

    changes = [change_bits(f, z) for z in range(32)]
    assert all(m.bit_count() == 4 for m in changes)
    assert sum(m >> 3 & 1 for m in changes) == 16
    tags = [abs(perm[f.tags[i, i]]) for i in range(8)]
    for r in ROWS:
        observations = []
        for y in Y:
            old, word, z, _ = cases[r, y]
            for i, (j, order) in slots.items():
                v = signed(old[i])
                clauses[j] = tuple(v[q] for q in order)
            a, b = (relabel(x, perm) for x in f.pair(word))
            assert satisfied(clauses, a, b)
            actual = sum(bit(a ^ b, t) << i for i, t in enumerate(tags))
            assert changes[z] == actual
            # Only a receiver-side function of r and the three possible
            # alternatives. No access to which alternative was sent.
            observations.append(2 * (actual >> 3 & 1) - 1)
        yield tuple(observations)


# Store the symmetric matrix [[a, sqrt(3)b], [sqrt(3)b, c]].
I = (F(1), F(0), F(1))
STATES = (tuple(map(F, (1, 0, 0))),
          (F(1, 4), F(1, 4), F(3, 4)),
          (F(1, 4), -F(1, 4), F(3, 4)))


def inner(x, y):
    return x[0] * y[0] + 6 * x[1] * y[1] + x[2] * y[2]


def complement(x):
    return tuple(a - b for a, b in zip(I, x, strict=True))


def positive(x):
    return min(x[0], x[2], x[0] * x[2] - 3 * x[1]**2) >= 0


def effect(signs):
    if len(set(signs)) == 1:
        return I if signs[0] == 1 else complement(I)
    i = next(i for i, v in enumerate(signs) if signs.count(v) == 1)
    return STATES[i] if signs[i] == 1 else complement(STATES[i])


def main():
    all_signs = tuple(instances())
    assert sorted(all_signs) == list(product((-1, 1), repeat=3))
    assert all(positive(r) and inner(r, I) == inner(r, r) == 1 for r in STATES)
    gaps = [F(0)] * 3
    for signs in all_signs:
        e = effect(signs)
        assert positive(e) and positive(complement(e))
        for j, r in enumerate(STATES):
            # Otherwise return the uniform mask on the eight loops.
            gaps[j] += signs[j] * inner(e, r) / 16

    # The receiver may choose the action separately for either label
    # of any fixed two-cell encoding, for each of the eight rows.
    classical = []
    for labels in product(range(2), repeat=3):
        value = sum(max(0, sum(s[y] for y in Y if labels[y] == label))
                    for s, label in product(all_signs, range(2)))
        classical.append(F(value, 48))
    assert max(classical) == F(1, 6)
    assert gaps == [F(3, 16)] * 3
    print("fixed one-bit mean", max(classical), "single reply", *gaps)
    print("actual", F(1, 2) + min(gaps), "matched", F(1, 2))


if __name__ == "__main__":
    main()
