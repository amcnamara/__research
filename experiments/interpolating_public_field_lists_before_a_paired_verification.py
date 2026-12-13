"""List recovery from allowed evaluation sets for one binary selector polynomial.

A list of None entries represents erasures. Each other entry is a finite
set and an empty set precludes a common selector. The output still needs
the original selector or SAT test before using the known-support split.
"""

from fractions import Fraction as F
from itertools import product
from math import ceil

from weak_literal_advice import Field, interpolate, polynomial_roots


def recover(field, length, choices, guess=1):
    """Guess 'guess' high binary coefficients and require a full unit of slack."""
    q = field.q
    if len(choices) != q or not 0 <= guess < length-1 or 1 << guess > q:
        raise ValueError("one set per field point, with at most q prefix guesses")
    sets = [None if a is None else set(a) for a in choices]
    if any(a is not None and any(y < 0 or y >= q for y in a) for a in sets):
        raise ValueError("symbol outside the field")
    if any(a == set() for a in sets):
        return ()
    k = length - guess
    strength = sum(F(1, len(a)) for a in sets if a)
    gap = strength - (k-1)
    if gap < 1:
        return None
    cap = ceil(8*q/gap)
    scale = 1
    while True:
        mult = [max(0, scale//len(a)-1) if a else 0 for a in sets]
        cost = sum(len(a)*r*(r+1)//2 for a, r in zip(sets, mult) if a)
        d = sum(mult)-1
        h = d//(k-1)
        if d >= 0 and (h+1)*(d+1)-(k-1)*h*(h+1)//2 > cost:
            break
        if scale == cap:
            raise AssertionError("missing Hasse interpolation budget")
        scale = min(cap, 2*scale)
    out = []
    for tail in product(range(2), repeat=guess):
        shift = [field.evaluate((0,)*k+tail, a) for a in range(q)]
        rows = [{y ^ v: r for y in b} if b and r else {}
                for b, v, r in zip(sets, shift, mult)]
        bound, poly = interpolate(rows, k, field)
        assert bound <= d
        for prefix in sorted(polynomial_roots(poly, k, field)):
            label = prefix + tail
            if max(prefix) <= 1 and all(b is None or field.evaluate(label, a) in b
                                         for a, b in enumerate(sets)):
                out.append(label)
    return tuple(sorted(out))


def check():
    field = Field(19)
    length = 5
    labels = list(product(range(2), repeat=length))
    powers = [[field.evaluate(v, x) for x in range(field.q)] for v in labels]
    for v in ((1, 0, 0, 1, 0), (0, 1, 0, 1, 1)):
        sets = [{field.evaluate(v, x) ^ d for d in (0, 1, 2, 4)}
                for x in range(field.q)]
        assert sum(F(1, len(s)) for s in sets) == length-1
        assert recover(field, length, sets, guess=0) is None
        got = recover(field, length, sets)
        expected = tuple(l for l, row in zip(labels, powers) if all(
            y in s for y, s in zip(row, sets)))
        assert v in got and got == expected
        assert recover(field, length, [None] + sets[1:]) is None
        assert recover(field, length, [set()] + sets[1:]) == ()
        print("binary label", v, "all candidates at equality", len(got))


if __name__ == "__main__":
    check()
