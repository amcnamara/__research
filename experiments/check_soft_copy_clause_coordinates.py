"""Exact edit costs for one clause of the finite-penalty copy construction.

The hard local tables have 18 independent equations on 42 edge parities.
Use the second check copy of each singleton as its external terminal. Once
these three bits are fixed, the 21 adjacent-pair disagreements freely and
uniquely specify the remaining word. A change to one terminal preserves every
disagreement and flips 24 parities. Changing one disagreement flips at most 23.

For a microscopic single-parity toggle of weight ratio at most R, these give
local comparison factors R**24 and R**23, including on already broken pairs.
The calculation concerns the clause before its terminals are wired together.
"""

from collections import Counter
from itertools import product

from check_affine_xor_path_evidence import encode, evidence_rows
from check_two_layers_of_path_observations import layers_for_rows, lift
from flat_identification import gf2_solve


def clause_rows():
    # Occurrence consistency is imposed outside this cell, including when
    # two of its literal positions ultimately read the same old variable.
    local = evidence_rows([(1, 2, 3)])
    triples, checks, matching = layers_for_rows(7, local)
    equalities = []
    for triple in triples:
        first, second, third = [1 << j for j in range(42) if triple >> j & 1]
        equalities.extend((first | second, first | third))
    terminals = [1 << (6 * (mask - 1) + 3) for mask in (1, 2, 4)]
    assert not any(terminal & row for terminal in terminals for row, _ in checks)
    hard = equalities + [row for row, _ in checks]
    return hard, [0] * len(equalities) + [rhs for _, rhs in checks], terminals, matching


def check():
    hard, hard_values, terminals, matching = clause_rows()
    rows = hard + terminals + matching
    assert len(rows) == 42 and max(rows).bit_length() == 42
    responses = []
    for index in range(len(rows)):
        flags = [int(j == index) for j in range(len(rows))]
        toggle = gf2_solve(rows, flags)
        assert toggle is not None
        assert [(mask & toggle).bit_count() % 2 for mask in rows] == flags
        responses.append(toggle.bit_count())
    assert responses[len(hard):len(hard)+3] == [24] * 3
    mismatch_weights = Counter(responses[-len(matching):])
    assert mismatch_weights == {1: 6, 17: 3, 19: 6, 23: 6}

    coherent = 0
    for shape in ((1, 2, 3), (1, 1, 2), (1, 1, 1)):
        for signs in product((1, -1), repeat=3):
            clause = tuple(site * sign for site, sign in zip(shape, signs))
            for bits in product((0, 1), repeat=max(shape)):
                old = dict(enumerate(bits, start=1))
                pins = [old[abs(lit)] ^ int(lit > 0) for lit in clause]
                rhs = hard_values + pins + [0] * len(matching)
                assert gf2_solve(rows, rhs) == lift(encode([clause], old))
                coherent += 1
    print(f"42 inverse columns verified; terminal edits 24 each; "
          f"mismatch edit histogram {dict(sorted(mismatch_weights.items()))}; "
          f"{coherent} coherent signed words.")


if __name__ == "__main__":
    check()
