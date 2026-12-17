"""Compare dependence of the hidden row and old bits after one parity report.

There is no input conditioning on good reports. The correction is empty.
The output alphabet consists of all 256 masks on the eight physical loops.
The tilted sampler finds the true change. One control
uses a fixed permutation of the first sampler's mask labels. A second
reads only six signs and six row coefficients with fixed layout and base.
"""

from collections import Counter
from fractions import Fraction
from math import fsum, log2

from asking_for_a_product_row_before_and_after_the_first_reply import (
    ROWTYPES,
    Y,
    early,
    late_part,
    old,
    parity,
)


def divergence(b):
    """Bits in the biased sign relative to a fair sign."""
    return fsum(t * log2(t) / 2 for t in (1-b, 1+b) if t)


def tilt_cost(hist, strength):
    """D(T||uniform) when the tilt character has the given counts."""
    mass = sum(hist.values())
    assert mass and not hist[0]
    transform = [hist[i] for i in range(256)]
    for j in range(8):
        bit = 1 << j
        for i in range(256):
            if not i & bit:
                a, b = transform[i], transform[i + bit]
                transform[i], transform[i + bit] = a+b, a-b
    assert sum(transform) == 0
    weights = [1 - strength*t/mass for t in transform]
    assert min(weights) >= 0
    return fsum(w*log2(w) for w in weights if w)/256


def information(rows, strength):
    """I(X;Q|T) by entropy subtraction, X and Q originally independent."""
    all_changes = Counter(d for row in rows for d in row)
    given_q = fsum(tilt_cost(Counter(row), strength) for row in rows)/len(rows)
    given_x = fsum(tilt_cost(Counter(col), strength)
                   for col in zip(*rows, strict=True))/len(rows[0])
    unconditional = tilt_cost(all_changes, strength)
    # I(X;T|Q) minus I(X;T), with no sampler coins conditioned on.
    return divergence(strength) - given_q, given_x - unconditional


def null_cost(b):
    return (1-2/64)*divergence(b) + divergence(b/64)


def match(goal):
    lo, hi = 0.0, 1.0
    assert null_cost(lo) < goal < null_cost(hi)
    for _ in range(48):
        mid = (lo+hi)/2
        if null_cost(mid) < goal:
            lo = mid
        else:
            hi = mid
    return hi


def relabel(delta):
    # Rotate the last three physical positions in the character label.
    # Return the transpose permutation on the mask, testing all pairs.
    images = [1, 2, 4, 8, 16, 64, 128, 32]
    table = [0]
    for u in images:
        table.extend([v ^ u for v in table])
    assert len(set(table)) == 256 and not {table[d] for d in delta}.intersection(delta)
    transpose = [sum(parity(t & u) << j for j, u in enumerate(images))
                 for t in range(256)]
    assert len(set(transpose)) == 256
    for t in range(256):
        for d in set(delta):
            assert parity(d & transpose[t]) == parity(table[d] & t)
    for d in set(delta):
        for e in set(delta):
            assert sum((-1)**(parity(d & t) ^ parity(e & transpose[t]))
                       for t in range(256)) == 0
    print("invertible columns", images)


def main():
    base, x = old.plant(0)
    assert old.search(base) == [x]
    fixed, addresses = early(base, x, lambda y: y)
    delta = late_part(fixed)
    assert len(addresses) == 65536 and len(delta) == 32
    assert all(d.bit_count() == 4 for d in delta)
    relabel(delta)
    rows = [[delta[addresses[64*q+y]] for y in Y] for q in ROWTYPES]
    null = [[2 if parity(y & (q >> 1)) else 1 for y in Y] for q in ROWTYPES]
    # For this separate one-loop sampler only the sign of character 1 changes.
    # Recompute information directly from the signed mean per fiber.
    def f(row):
        return sum(3-2*t for t in row)/len(row)

    assert set(map(f, null)) == {0, 1}
    assert set(map(f, zip(*null, strict=True))) == {0, 1}
    assert fsum(map(f, null))/len(null) == 1/64
    assert fsum(map(f, zip(*null, strict=True)))/64 == 1/64
    for d in set(delta):
        assert sum((-1)**parity(d & t) for t in range(256)) == 0
        assert sum((-1)**parity((d ^ 1) & t) for t in range(256)) == 0
    report, old_part = information(rows, 0.5)
    cm = report - old_part
    b = match(cm)
    confirmed = (divergence(b) + divergence(b/64)
                 - fsum(divergence(b*f(row)) for row in null)/len(null)
                 - fsum(divergence(b*f(col)) for col in zip(*null, strict=True))/64)
    assert abs(confirmed - cm) < 2e-14
    freq = Counter(delta)
    same = Fraction(sum(freq[d] for row in rows for d in row), len(addresses)*32)
    assert same == Fraction(1, 8)
    assert 0 < old_part < report
    print("changes", len(freq), "contrast", (1-same)/2, "null 0")
    print("report", report, "old", old_part, "conditional", cm)
    print("null tilt", b, "conditional", confirmed)


if __name__ == "__main__":
    main()
