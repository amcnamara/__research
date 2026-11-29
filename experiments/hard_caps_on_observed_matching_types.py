"""Exact call-cap optimization for calibrated guide types and a free default."""

from fractions import Fraction


def capacity(mass, cap):
    return 1 - (1 - mass) ** cap


def optimal_report(guide, target, cap):
    """Minimize sum u_i^2 / q_i. The last, free, type may have zero guide mass."""
    guide, target = tuple(map(Fraction, guide)), tuple(map(Fraction, target))
    if len(guide) != len(target) or not target or min(target) <= 0:
        raise ValueError("expected a positive target on each specified type")
    if min(guide) < 0 or sum(guide) != 1 or sum(target) != 1 or cap < 1 or not isinstance(cap, int):
        raise ValueError("expected probability laws and a positive integer cap")
    if any(p == 0 for p in guide[:-1]):
        raise ValueError("a nonfree target type is inaccessible")
    order = sorted(range(len(guide) - 1), key=lambda i: target[i] / guide[i], reverse=True)
    # Pool adjacent segments until the slopes of the lower convex envelope increase.
    hull = [(0, Fraction(0), Fraction(0))]
    guide_prefix = target_prefix = Fraction(0)
    for end, i in enumerate([*order, len(guide) - 1], 1):
        guide_prefix += guide[i]
        target_prefix += target[i]
        height = Fraction(1) if end == len(guide) else capacity(guide_prefix, cap)
        point = (end, target_prefix, height)
        while len(hull) > 1:
            _, x, y = hull[-2]
            _, x1, y1 = hull[-1]
            if (y1 - y) * (target_prefix - x1) < (height - y1) * (x1 - x):
                break
            hull.pop()
        hull.append(point)
    order.append(len(guide) - 1)
    report = list(target)
    for (start, x, y), (end, x1, y1) in zip(hull, hull[1:]):
        slope = (y1 - y) / (x1 - x)
        for i in order[start:end]:
            report[i] *= slope
    return tuple(report)
