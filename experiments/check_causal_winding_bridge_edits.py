"""Periodic bridge probabilities for a co-adapted four-row winding coupling."""

from fractions import Fraction as F
from itertools import product

from near_double_width_winding_transport import COLD
from straight_walls_on_the_cold_torus import column_defects

HEIGHTS = (0, 1, 3, 7, 15, 14, 12, 8)


def perron_bounds(t):
    """Rational inequalities for the printed transfer and the warmed finite controls."""
    row = (1+t)**4
    trivial = t**2*(t+t**3)/(1-t**2*row)
    twisted = t**2*row/(1-t**2*row)
    assert trivial < F(101, 100)*t**3 and twisted < 2*t**2
    assert t**4+trivial*(row-1) < 7*t**4
    assert (F(9, 7)*(14*trivial**2/t**4/2 + 8*twisted**2/t**2/8)) < F(1, 2)
    for b in (1, 2, 3):
        assert 7*t**3/(9*row**b) > 9*b*t**4
    for x, y in product(range(16), repeat=2):
        for s in (0, 1):
            u = column_defects(x, s).bit_count()-s
            assert t**8 <= t**(u+(x^y).bit_count()) <= 1
    return 512


def suffixes(sector, root, wanted, denominator):
    """Store exact return-column powers only at the requested lengths."""
    matrix = [[denominator**(8-column_defects(x, sector).bit_count()-(x^y).bit_count())
               for y in range(16)] for x in range(16)]
    v = [int(x == root) for x in range(16)]
    data = {}
    for n in range(1, max(wanted)+1):
        v = [sum(a*b for a, b in zip(row, v)) for row in matrix]
        if n in wanted:
            data[n] = v
    return data


def exact_bridges(denominator):
    remaining = (2*denominator, 3*denominator+1, 4*denominator)
    wanted = {r+b for r in remaining for b in range(4)}
    wanted.update((128, 131))
    unit = denominator**8
    source = suffixes(0, 0, wanted, denominator)
    count = 0
    for root in HEIGHTS:
        target = suffixes(1, root, wanted, denominator)
        if root == 0 and denominator == 128:
            # With a short return to the seam the limiting comparison can reverse.
            leave = 1-F(unit**3*source[128][0], source[131][0])
            path = F(denominator**18*target[128][HEIGHTS[4]], target[131][HEIGHTS[1]])
            assert F(68, 100)*leave < path < F(69, 100)*leave
        for r, b, i in product(remaining, (1, 2, 3), range(8)):
            start, end = HEIGHTS[i], HEIGHTS[(i+3) % 8]
            assert (start ^ end).bit_count() == 3
            assert column_defects(start, 1).bit_count() == column_defects(end, 1).bit_count() == 1
            leave = 1-F(unit**b*source[r][0], source[r+b][0])
            path = F(denominator**(7*b-3)*target[r][end], target[r+b][start])
            assert 0 < leave < path < 1
            count += 1
    return count


if __name__ == "__main__":
    print("Perron inequality entries", sum(perron_bounds(t) for t in (COLD, F(1, 64), F(1, 128))))
    print("exact finite bridge comparisons", sum(exact_bridges(q) for q in (64, 128)))
