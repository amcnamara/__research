"""Parameter k+r from the ordered shared-direction search, with one-sided error.

Use the double-row syntax and profile checks of the earlier deterministic
algorithm. No return is certified negative by this routine.
"""

from secrets import randbits

from conditioning_ordered_guards_on_shared_directions import cover
from one_guard_readouts_by_binary_group_products import find, truth
from two_affine_guards_and_a_single_readout import legal


def branches(rows, budget):
    space = cover(rows, budget)
    if space is None:
        raise ValueError("rank exceeds budget")
    for assignment in range(1 << len(space)):
        pivot_word = sum(p for j, p in enumerate(space) if assignment >> j & 1)
        extra = [(space[p], 1 ^ ((assignment >> j) & 1)) for j, p in enumerate(space)]

        def fixed(f):
            mask = f[0]
            for pivot, row in space.items():
                if pivot & mask:
                    mask ^= row
            return None if mask else truth(f, pivot_word)

        single = []
        for constraints in rows:
            if len(constraints) <= 1:
                single.append(constraints[0] if constraints else (0, 1))
                continue
            a, b = constraints
            if fixed(a) is not None:
                single.append(b if fixed(a) else (0, 0))
            elif fixed(b) is not None:
                single.append(a if fixed(b) else (0, 0))
            else:
                delta = fixed((a[0] ^ b[0], a[1] ^ b[1]))
                assert delta is not None
                single.append((0, 0) if delta else a)
        yield single, extra


def solve(rows, readouts, budget, draw=randbits):
    for single, extra in branches(rows, budget):
        x = find(single, readouts + extra, draw)
        if x is not None:
            assert legal(x, rows) and all(truth(f, x) for f in readouts)
            return x
    return None
