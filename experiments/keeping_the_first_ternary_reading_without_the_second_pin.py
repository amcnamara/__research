"""Derive an exclusion or refute the two pinned readings on twelve cells.

Compare in the same formal jump variables before and after supplying Y.
The field equations are derived lines, never automatic power reductions.
"""

import numpy as np
from ternary_cubic_closure_after_the_signed_choice_totals import Closure, reduce_affine


def masks(P):
    return tuple(
        int.from_bytes(np.packbits(P == d, bitorder="little"), "little") for d in (1, 2)
    )


def quadratic(x, y):
    z = np.outer(x, y)
    i, j = np.triu_indices(len(x) - 1)
    return masks(
        np.concatenate(
            ([z[-1, -1]], z[:-1, -1] + z[-1, :-1], z[i, j] + z[j, i] * (i != j))
        )
        % 3
    )


def jumps(pinned, degree):
    n = 12
    I = np.eye(n + 2, dtype=int)
    U, t, c = I[:n], I[n], I[n + 1]
    A = U[-1] + t  # negative of the second reading
    rows = [sum(U), sum(U[:6]) + U[5] + t]
    if pinned:
        rows.append(A + c)
    P = reduce_affine(np.array(rows))
    F = [
        ((U[i] + t - int(i >= 6) * c) @ P % 3, U[(i + 1) % n] @ P % 3, 0)
        for i in range(n)
    ]
    B = Closure(P.shape[1] - 1, degree, F, field=True)
    result = B.reduced(quadratic(A @ P % 3, (A - c) @ P % 3))
    assert (result == (0, 0)) == pinned
    print("jumps", pinned, B.summary(), result)
    if not pinned:
        assert B.summary() == (1365, [23, 276, 978], False)
        # An independently evaluated dual. Solve low pivot columns first.
        mask = 1 << (max(v.bit_length() for v in result) - 1)
        assert mask.bit_length() not in B.tab
        lam = [mask, 0]

        def val(row):
            x, y = row
            return (
                (x & lam[0]).bit_count()
                + (y & lam[1]).bit_count()
                - (x & lam[1]).bit_count()
                - (y & lam[0]).bit_count()
            ) % 3

        for k in sorted(B.tab):
            s = (-val(B.tab[k])) % 3
            if s:
                lam[s - 1] |= 1 << (k - 1)
        assert all(val(r) == 0 for r in B.tab.values())
        x = val(quadratic(A @ P % 3, (A - c) @ P % 3))
        assert x != 0
        print("dual", mask.bit_length(), x, [v.bit_count() for v in lam])


if __name__ == "__main__":
    assert __debug__
    jumps(False, 4)
    jumps(True, 3)
