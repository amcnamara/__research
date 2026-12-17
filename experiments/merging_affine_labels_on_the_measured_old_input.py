"""The union of labels in one polar group after incompatible tests.

The 64 signs use all the filler characters of the switched old input
from f8301d115. All measured rays, squared masses and idempotence tests
use integers. Normalization uses the sum of absolute coefficients.
"""
from fractions import Fraction

import numpy as np

from filtering_a_quadratic_list_on_the_other_genuine_branch import (
    C, CHAR, QFULL, old, signs)


def eigen(v, flip, mask, outcome):
    return v+signs(outcome)*v[..., C ^ flip]*CHAR[mask]


def test(weights):
    levels = 1 << 5
    heavy = {0, 1, 4, 5, 8, 9, 12, 13, 16, 17, 32, 33}
    a = np.array([257 if j in heavy else 1 for j in range(64)])
    mass = int(a.sum())
    big = np.flatnonzero(a*levels >= mass)
    assert set(big) == heavy and len(big) <= levels
    small = np.where(a*levels < mass, a, 0)
    assert int(small @ small)*levels <= mass**2
    label_change, killed, checks, sum_before, sum_after = 0, 0, 0, 0, 0
    for e in range(4):
        # Under the signed six-edge law these are honest marginal weights.
        assert sum(weights[e::4]) == 16
        # All 64 phases have identical polar after multiplying by the
        # same latent-dependent quadratic, even for the tiny coefficients.
        labels = C ^ (2*e)
        raw = CHAR[labels]*QFULL
        z = small @ raw
        assert int(z @ z) == 64*int(small @ small)
        sum_before += int((a @ raw) @ (a @ raw))
        for j in (0, 1):
            first = eigen(raw, 0, 1, j)
            for k in (0, 1):
                # The second observable anticommutes with the first.
                second = eigen(first, 1, 4, k)
                assert np.all(second)
                current = (labels & ~1) | k
                assert np.array_equal(second, 2*CHAR[current]*QFULL*
                                      CHAR[j, labels ^ current, None])
                # The third observable commutes, keeping different
                # subsets depending on e. Zero columns keep their labels.
                for h in (0, 1):
                    out = eigen(second, 2, 8, h)
                    kept = np.any(out, axis=1)
                    assert np.array_equal(kept, (current & 2) == 2*h)
                    killed += int((~kept[big]).sum())
                    score = a @ out
                    sum_after += int(score @ score)
                    # Restrict the common group by ignoring eigenbit 2.
                    # Deduplicate on the offsets from a common affine
                    # label, without inspecting the lower assignment.
                    fixed = ((big & ~1) | k) & ~4
                    assert np.array_equal(fixed ^ (2*e & ~4), current[big] & ~4)
                    def project(ids):
                        basis = CHAR[np.concatenate([ids, ids ^ 4])]*QFULL
                        return basis.T @ basis
                    offsets = np.unique(fixed)
                    assert len(offsets) == 4
                    union = project(offsets ^ (2*e & ~4))
                    assert np.array_equal(union @ union, 64*union)
                    assert np.array_equal(out[big] @ union, 64*out[big])
                    duplicated = project(current[big] & ~4)
                    assert not np.array_equal(duplicated @ duplicated, 64*duplicated)
                    label_change += int(not np.array_equal(
                        out[big] @ project(offsets), 64*out[big]))
                    checks += 1
    # Each of the three measurement routines returned twice the projector.
    assert sum_after == 64*sum_before and label_change > 0 and killed > 0
    print("characters, heavy, common offsets, tail squared, bound",
          len(a), len(big), len(offsets), Fraction(int(small @ small), mass**2),
          Fraction(1, levels))
    print("outcomes, zero heavy rays, missed with frozen shift, input energy",
          checks, killed, label_change, sum_before)


if __name__ == "__main__":
    test(old()[-1])
