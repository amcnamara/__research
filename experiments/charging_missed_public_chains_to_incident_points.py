"""Test the one-sided hash mask charge, a hidden star, and order-20 bounds."""

from fractions import Fraction as F
from math import isqrt

from near_uniform_protected_syndromes_by_affine_sampling import Field

CHAIN_LIMIT = F(1, 4)
MISS = F(1, 250000)
POINT_CUT = F(2, 5)
CORRELATION = F(63, 500)
B = F(63, 128)
M = 649


def admitted_span(q, cover):
    outside = set(range(q)) - cover
    allowed = [y for y in range(q)
               if 64*sum((h & y).bit_count() % 2 for h in outside) <= q]
    span = {0}
    for y in allowed:
        span |= {v ^ y for v in span}
    return allowed, span


def mask_bounds():
    for r in range(1, 6):
        union = 1-F(1, 2**r)
        assert union-F(r,64) >= F(57,64)*(union if r < 5 else 1)
    for q in (64, 256, 1024):
        cover = {h for h in range(q) if h & 31}
        for j in range(5):
            cover -= {h for h in range(q) if h % 64 == 1 << j}
        assert F(len(cover), q) == F(57, 64)
        allowed, span = admitted_span(q, cover)
        assert set(allowed) == {0, 1, 2, 4, 8, 16, 32}
        assert span == set(range(64))
        print("mask order, admitted, span", q, len(allowed), len(span))
    assert CHAIN_LIMIT*F(64,57) == F(16,57)


def point_scores(lines, paid, size, m):
    """lines are the m-tuples of point indices, paid are their densities."""
    sums, count = [0]*size, [0]*size
    for line, a in zip(lines, paid, strict=True):
        for x in line:
            sums[x] += a
            count[x] += 1
    assert count == [size*m]*size
    return [F(t, size*m) for t in sums]


def hidden_points():
    # This is an incidence test in one field dimension, with all ordered lines.
    q, m = 64, 8
    field = Field(q)
    lines = [tuple(x for x, in field.sample((a,), (b,), m))
             for a in range(q) for b in range(q)]
    hidden = {5, 41}
    paid = [int(bool(hidden.intersection(row))) for row in lines]
    density = F(sum(paid), len(lines))
    assert density <= CHAIN_LIMIT
    assert all(any(paid[i] for i, line in enumerate(lines) if x in line) for x in hidden)
    assert not any(not p and hidden.intersection(line) for p, line in zip(paid, lines))
    scores = point_scores(lines, paid, q, m)
    assert {i for i, f in enumerate(scores) if f > POINT_CUT} == hidden
    assert m*sum((f-density)**2 for f in scores)/q <= density*(1-density)
    # All nonzero masks on touched lines are covered. Each possible hidden
    # assignment has an indistinguishable zero observation outside the cover.
    allowed, span = admitted_span(q, set(range(1, q)))
    assert len(allowed) == len(span) == q
    print("hidden, touched lines, density upper bound", len(hidden), sum(paid), density)


def inequalities():
    var = F(3, 16)
    density = var/M/(POINT_CUT-CHAIN_LIMIT)**2
    assert density < F(13,1000)
    line_floor = F(65536-M+1,2*65536)
    assert line_floor > F(99,200)
    assert MISS == F(2,1000)**2
    leak = MISS/M/(F(99,200)-POINT_CUT-F(2,1000))
    conditioned = F(63,64) - leak/B**19
    assert conditioned > F(15,16)
    assert CORRELATION > F(1,8)
    step = CORRELATION/(2*B)
    assert step == F(16,125)
    units = 10**6
    upper = [13000]
    for _ in range(19):
        a = upper[-1]
        # Round the exact upper recurrence toward larger densities.
        t = step*step*a*(units-a)
        u = a + isqrt(t.numerator//t.denominator) + 1
        assert (u-a)**2 >= t
        upper.append(u)
    assert upper[-1] == 929933 and F(upper[-1], units) < F(15,16)
    print("density, missed points, conditioned lower bound", *map(float, (density, leak, conditioned)))
    print("upper per million", upper)
    return upper


if __name__ == "__main__":
    mask_bounds()
    hidden_points()
    inequalities()
