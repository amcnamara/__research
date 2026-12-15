"""Exact unrestricted-discard comparison when the incoming work is product.

Each source Schmidt coordinate chooses one of at most five final work indices
and one of the two target sectors. Equal target sockets are interchangeable.
Record the squared norm of the five affine coefficients of the final work.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement, product


def collect():
    # Place the singleton in work coordinate zero by symmetry. Repeated
    # source sockets have identical amplitudes, so take destinations in order.
    for red, rest in product((True, False), combinations_with_replacement(range(10), 4)):
        dest = [int(not red), *rest]
        if any(n > (1 if k % 2 else 4) for k, n in Counter(dest).items()):
            continue
        # Slots 2i and 2i+1 are respectively ranks four and one.
        # Scale every overlap coefficient by eight.
        co = [[0, 0] for _ in range(5)]
        for pos, key in enumerate(dest):
            target = key % 2
            same = target == int(pos != 0)
            co[key//2][int(not same)] += 2 if same else 4 if pos == 0 else 1
        poly = tuple(sum(z) for z in zip(*[(x*x, 2*x*y, y*y) for x, y in co]))
        yield poly, co


def signed_root_nonpositive(a, b):
    """Decide a + b sqrt(7) <= 0 using integer comparisons."""
    if b > 0:
        return a < 0 and a*a >= 7*b*b
    if b < 0:
        return a <= 0 or a*a <= 7*b*b
    return a <= 0


def check():
    rows = list(collect())
    scores = dict(rows)
    assert len(scores) == 84
    for a, b, d in scores:
        # The norm is convex in c = cos(angle). Check the four breakpoints.
        assert a <= 28
        # c = (2 sqrt(7) - 4)/3. Multiply the difference to 28 by 9.
        assert signed_root_nonpositive(9*(a-28)-12*b+44*d, 6*b-16*d)
        c = Fraction(4, 5)
        assert a+b*c+d*c*c <= 64*c*c
        assert a+b+d <= 64
    for attaining in ((28, 0, 0), (16, 24, 9), (0, 0, 64)):
        assert attaining in scores
    # With a single final work coordinate the best orthogonal-label overlap is 4/8.
    clean = {poly for poly, co in rows if not any(a or b for a, b in co[1:])}
    assert max(poly[0] for poly in clean) == 16
    print("allocation types", len(rows), "squared polynomials", len(scores))
    print("orthogonal rays at prior rank one, win", Fraction(28, 64),
          "product discard", Fraction(16, 64))


if __name__ == "__main__":
    check()
