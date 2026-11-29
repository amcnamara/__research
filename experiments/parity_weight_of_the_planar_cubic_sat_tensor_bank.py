"""Exact bounds for the largest product of local parity-sector probabilities."""

from collections import Counter
from fractions import Fraction
from functools import cache
from math import prod


def disk_axes(t):
    """Rational positive axial and transverse Bloch components."""
    return 2*t/(1+t*t), (1-t*t)/(1+t*t)


def equal_axis_value(t):
    z, s = disk_axes(t)
    return (1+s**3)*(1+2*z-3*z**3)/4


def optimum_interval(bits=50):
    def slope(t):
        z, s = disk_axes(t)
        return (1+s**3)*(2-9*z*z)-3*z*s*(1+2*z-3*z**3)

    lo, hi = Fraction(0), Fraction(1, 4)
    assert slope(lo) > 0 > slope(hi)
    for _ in range(bits):
        mid = (lo+hi)/2
        if slope(mid) > 0:
            lo = mid
        else:
            hi = mid
    zl, sl = disk_axes(lo)
    zh, _ = disk_axes(hi)
    return (zl, zh), (equal_axis_value(lo), (1+sl**3)*(1+2*zh-3*zl**3)/4)


def certify_exterior(scale=1 << 20):
    """Exclude the negative branch globally and the positive branch above z=1/2.

    A box uses t in [0,1] with z=2t/(1+t^2). All products below are integer
    bounds rounded outwards. Only the symmetric ordered chamber is necessary.
    """
    if scale < 2 or scale & (scale-1):
        raise ValueError("the grid scale must be a power of two")
    cube = scale**3
    denominator = 3*cube
    target = 20**3*denominator**3*cube**3
    stats = Counter()

    @cache
    def endpoint(n):
        den = scale*scale+n*n
        z = 2*n*scale*scale
        s = (scale*scale-n*n)*scale
        return z//den, (z+den-1)//den, s//den, (s+den-1)//den

    def inspect(box):
        low = [endpoint(a) for a, _ in box]
        high = [endpoint(b) for _, b in box]
        zl, zh = [v[0] for v in low], [v[1] for v in high]
        sl, sh = [v[2] for v in high], [v[3] for v in low]
        upper = [zh[i]*sh[i-1]*sh[i-2] for i in range(3)]
        lower = [zl[i]*sl[i-1]*sl[i-2] for i in range(3)]
        negative = 3*prod(zh)+2*sum(upper)-3*min(lower)
        positive = 2*sum(upper)-3*prod(zl)
        weights = prod(cube+c**3 for c in sh)*7**3
        neg_ok = (denominator+negative)**3*weights < target
        pos_ok = max(zh)*2 <= scale or (denominator+positive)**3*weights < target
        return neg_ok and pos_ok

    pending = [(((0, scale),)*3, 0)]
    while pending:
        box, depth = pending.pop()
        stats["visited"] += 1
        if any(box[i][0] > box[j][1] for i, j in ((0,1),(1,2),(0,2))):
            stats["outside ordered chamber"] += 1
        elif inspect(box):
            stats["certified leaves"] += 1
        else:
            widths = [b-a for a, b in box]
            i = widths.index(max(widths))
            a, b = box[i]
            if b-a < 2:
                raise ArithmeticError(f"unresolved box at grid scale {scale}: {box}")
            mid = (a+b)//2
            for interval in ((a,mid), (mid,b)):
                child = box[:i]+(interval,)+box[i+1:]
                pending.append((child, depth+1))
        stats["maximum depth"] = max(stats["maximum depth"], depth)
    return stats
