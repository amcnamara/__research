"""Eliminate the printed equations and price both ends with just two free rows."""

from itertools import product

import numpy as np

from check_a_majority_of_misleading_prism_syndrome_layers import rows_of, syndrome
from regular_three_check_amplification_of_binary_tensor_triples import ExactRegular, TernaryLift


def fixture(yes, beta):
    """Two dense degrees of freedom. Coordinate 2 is the total."""
    odd = sum(3 << (3*i) for i in range(5))
    active = sum(6 << (3*i) for i in range(1 if yes else 5))
    equations = [(1 << i) ^ ((odd >> i) & 1) ^ (((active >> i) & 1) << 2)
                 for i in range(16) if i not in (0, 2)]
    core = TernaryLift(16, equations + [4], 1 << beta, 1 << 14)
    layout = ExactRegular(core, [tuple(range(3*i, 3*i+3)) for i in range(5)])
    # Finite control with the smallest k giving 10k > 2t at t=2k+fixed.
    layout.k = layout.fixed//3 + 1
    layout.size = layout.k*16 + 8*layout.fixed
    layout.t = layout.size//8
    layout.finish = layout.fixed + 15*layout.k
    return layout, odd, active


def obligations(rows, rhs):
    """GF(2) elimination on actual rows. Each RHS mask denotes a linear functional."""
    pivots = {}
    tests = set()
    for row, response in zip(rows, rhs, strict=True):
        equation = sum(1 << int(j) for j in row)
        while equation:
            pivot = equation.bit_length()
            if pivot not in pivots:
                pivots[pivot] = equation, response
                break
            old, tag = pivots[pivot]
            equation ^= old
            response ^= tag
        else:
            if response:
                tests.add(response)
    return len(pivots), tests


def certify_free_pairs(layout, rows, rank, odd):
    """Together with odd these independent differences span the printed kernel."""
    first = 2 * layout.c.unpadded
    assert first + 5 * layout.groups == layout.fixed
    uses = [[] for _ in range(layout.size)]
    for i, row in enumerate(rows):
        for j in row:
            uses[j].append(i)
    sites = []
    for a in range(first, layout.fixed, 5):
        assert len(uses[a+3]) == 3 and uses[a+3] == uses[a+4]
        sites.extend((a+3, a+4))
    assert not odd[sites].any() and odd[layout.marker]
    assert not any(syndrome(rows, odd))
    assert rank + 1 + layout.groups == layout.size
    return sites


def check(yes, beta):
    m, odd, active = fixture(yes, beta)
    rows = rows_of(m)
    left, right = m.ones
    assert (left, right) == (14, 398)
    # No normalization shift is supplied to the sampler. It sees a pad column.
    pad = m.finish
    single = np.zeros(m.size, dtype=np.uint8)
    single[pad] = 1
    shift = syndrome(rows, single)
    assert sum(shift) == 3 and not (shift[left] or shift[right])
    rhs = [(i == left) | (2 * (i == right)) | (4 * bit) for i, bit in enumerate(shift)]
    rank, tests = obligations(rows, rhs)
    assert tests == {3}  # exactly the equality of the two advertised coordinates
    possible = {code for code in range(8)
                if all((code & test).bit_count() % 2 == 0 for test in tests)}
    assert possible == {0, 3, 4, 7}

    kernel = np.frombuffer(m.lift(odd), dtype=np.uint8)
    sites = certify_free_pairs(m, rows, rank, kernel)
    assert int(kernel.sum()) > 2 * m.t
    normalized = np.frombuffer(m.lift(active), dtype=np.uint8)
    assert normalized[m.marker] == beta
    assert np.flatnonzero(syndrome(rows, normalized)).tolist() == [left, right]
    minimum = {}
    for code in sorted(possible):
        target = bytearray((r & code).bit_count() % 2 for r in rhs)
        base = (normalized * (code & 1)) ^ (single * (code >> 2))
        options = (base, base ^ kernel)
        assert all(syndrome(rows, x) == target for x in options)
        # Any other choice flips two zero positions per chosen free pair.
        assert all(not x[sites].any() for x in options)
        minimum[code] = min(int(x.sum()) for x in options)
        if code & 1:
            assert all(int(x.sum()) > m.t or x[m.marker] == beta for x in options)

    assert minimum[0] == 0 and minimum[4] == 1
    assert minimum[3] == (1928 + 2*beta if yes else 9500)
    assert minimum[7] == minimum[3] + 1
    assert (minimum[3] > 2*m.t) == (not yes)
    addresses = [code for code in range(4) if code in possible
                 and max(minimum[code], minimum[code | 4]) <= m.t]
    assert addresses == ([0, 3] if yes else [0])
    print("YES, mark, size, rank, marked distance, t, minima, pinned support",
          yes, beta, m.size, rank, int(kernel.sum()), m.t, minimum, addresses)


if __name__ == "__main__":
    for present, sign in product((False, True), (0, 1)):
        check(present, sign)
