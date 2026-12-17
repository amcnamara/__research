"""Exact terminal subtraction in the signed six-edge address control.

Check all intervening outcomes in the same order on all signs.
The little test is not the large-rank example in the proof.
"""
from fractions import Fraction as Q
from math import lcm

import numpy as np

from filtering_a_quadratic_list_on_the_other_genuine_branch import (
    C, CHAR, LAST, PAIR, QFULL, cutoff, old)
from merging_affine_labels_on_the_measured_old_input import eigen


def test():
    _, _, _, weights = old()
    h = cutoff(5, 7)
    unit = lcm(*(x.denominator for x in h))
    H = [int(unit*x) for x in h]
    eye = np.eye(64, dtype=object)
    scale = 64*unit

    def kill(f, groups):
        # Group members are distinct affine offsets from a common label.
        # Include collisions between different groups.
        assert all(len(set(a)) == len(a) for a in groups)
        labels = sum(groups, [])
        rays = CHAR[labels]*f
        M = (rays.T @ rays).astype(object)
        D = 0*eye
        for label, x in zip(labels, rays, strict=True):
            mult = labels.count(label)
            assert np.array_equal(x @ M, 64*mult*x)
            assert mult in {1, 2}
            # Work in an extra factor two, as multiplicities are 1 and 2.
            D += ((unit-H[mult])*2//mult)*np.outer(x, x).astype(object)
        for label, x in zip(labels, rays, strict=True):
            assert np.array_equal(x @ D, 2*64*(unit-H[labels.count(label)])*x.astype(object))
        assert all(x % 2 == 0 for x in D.flat)
        return rays, D//2, len(set(labels))

    base = PAIR * np.array([(-1)**((int(c) >> 1 & 1)*(int(c) >> 3 & 1)) for c in C])
    # The signed flips X0 Z2 and X2 Z0 commute. All surviving rays
    # after the second carry the two outcomes as eigenbits.
    residual = np.zeros((4, 4), dtype=object)
    neg, many, count, bad, running, projected = 0, 0, 0, 0, 0, 0
    most_negative = 0
    for e in range(4):
        assert sum(weights[e::4]) == 16  # true marginal of the signed law
        src = np.stack([CHAR[2*e]*QFULL*base, CHAR[2*e ^ 8],
                        CHAR[4*e]*PAIR*base, CHAR[8*e]*LAST])
        for b in range(2):
            before = eigen(src, 1, 4, b)
            for c in range(2):
                count += 1
                after = eigen(before, 4, 1, c)
                assert np.all(abs(after) == 2)
                running += 4*int(src.sum(axis=0) @ src.sum(axis=0))
                projected += int(after.sum(axis=0) @ after.sum(axis=0))
                # The first two centres were tested before this stage.
                d1 = base*CHAR[e & 1]
                d2 = base*CHAR[(e >> 1)*4]
                assert np.array_equal(eigen(d1, 1, 4, e & 1), 2*d1)
                assert np.array_equal(eigen(d2, 4, 1, e >> 1), 2*d2)
                hits = (b == e % 2) + (c == e // 2)
                fixed = b | (4*c)
                first = [fixed, fixed ^ 2]
                second = [fixed ^ (2*(e & 1)) ^ (8*(e >> 1))]
                third = [fixed ^ (16*e)]
                bad += int(second[0] != fixed)
                left, D, size = kill(QFULL, [first, second])
                many += 3-size
                right, E, _ = kill(base, [third])
                for rays in (left, right, after):
                    assert np.array_equal(eigen(rays, 1, 4, b), 2*rays)
                    assert np.array_equal(eigen(rays, 4, 1, c), 2*rays)
                assert np.all((left @ right.T)**2 == 256)  # trace 1/16
                B = scale*eye-D-E
                same = D @ D + E @ E
                cross = D @ E + E @ D
                assert np.array_equal(B @ B + scale*(D+E)-same-cross, scale*B)
                # At least one negative energy despite the individual
                # contractions. The ordered products are needed.
                x, y = left[0], right[0]
                row = (x+(1 if x @ y > 0 else -1)*y).astype(object)
                score = int(row @ B @ row)
                most_negative = min(most_negative, score)
                neg += score < 0
                actual = after.astype(object)
                residual += H[hits]**2 * (actual @ B @ actual.T)
    assert running == projected and count == 16 and neg and many and bad
    cost = 4*64*16*unit**2*scale
    low = np.linalg.eigvalsh(np.array(residual/cost, dtype=float))[0]
    print("histories, duplicates across centres, frozen offsets wrong, negative",
          count, many, bad, neg)
    print("negative probe (unnormalized by ray), weighted least eigenvalue",
          float(Q(most_negative, scale*64)), float(low))


def obstruction():
    # Translation-invariant two-dimensional kernel. All arithmetic is
    # integral before taking the final ratios. On the constant mode the
    # localized matrix is positive although the original is negative.
    for r in (4, 16, 64, 256):
        m = 4*r+4
        dist = np.minimum(np.arange(m), m-np.arange(m))
        radius = dist[:, None]+dist[None, :]
        assert int(np.count_nonzero(radius <= r)) < m*m//2
        w = np.maximum(r-radius, 0)
        ww = int((w*w).sum())
        s = int((w*np.roll(w, 1, axis=0)).sum())
        assert (m*m+1)*s < m*m*ww
        assert r*r*(ww-s) <= 6*ww
        assert Q(m*m*ww-(m*m+1)*s, m**4*ww) > 0
    print("torus period, uniform loss, edge defect times r squared",
          m, Q(1, m**4), float(Q(r*r*(ww-s), ww)))


if __name__ == "__main__":
    test()
    obstruction()
