"""Exact local weights and global conditional word laws of biased affine sections."""

from collections import defaultdict
from fractions import Fraction
from itertools import product


SYMBOLS = (1,1,2,2,4,4,3,5,6,7)


def local_chart(t):
    s = 2*t/(1+t*t)
    rows = [defaultdict(Fraction) for _ in range(8)]
    for bits in range(1 << 10):
        if bits.bit_count() % 2 == 0:
            continue
        x = 0
        for j, value in enumerate(SYMBOLS):
            if bits >> j & 1:
                x ^= value
        weight = t**((bits & 63).bit_count()) * s**((bits >> 6).bit_count())
        rows[x][bits] = weight
    w0, w1 = 7*s**3 + s**7, s + 4*s**3 + 3*s**5
    assert w1-w0 == s*(1-s*s)**3
    normal = (1+t*t)**3*w1
    a = w0/w1
    for x in range(8):
        scale = sum(rows[x].values())
        assert scale == normal*(a if x==0 else 1)
        assert len(rows[x]) == 64
        rows[x] = {bits:w/scale for bits,w in rows[x].items()}
    return rows, a, normal


def projection(bits):
    result = 0
    for j, symbol in enumerate(SYMBOLS):
        if bits >> j & 1:
            result ^= symbol
    return result


def global_check(t):
    rows, a, normal = local_chart(t)
    # Two clauses share two bits in different slots and with opposite polarity.
    # Compare direct unnormalized product weights against the regenerated joint law.
    s = 2*t/(1+t*t)
    odds = {b:t**((b & 63).bit_count()) * s**((b >> 6).bit_count())
            for group in rows for b in group}
    px = {b:projection(b) for b in odds}
    native = defaultdict(Fraction)
    for x,y in product(range(8),repeat=2):
        if (x & 1) == (y >> 1 & 1) or (x >> 2 & 1) != (y & 1):
            continue
        target = normal**2 * a**(int(x==0)+int(y==0))
        for i,j in product(rows[x],rows[y]):
            joint = odds[i]*odds[j]
            assert joint == target*rows[x][i]*rows[y][j]
            native[px[i],px[j]] += joint
        assert native[x,y] == target
    assert len(native) == 16
    for offsets in range(4):
        weights = []
        direct = 0
        for x,y in product(range(8),repeat=2):
            syndrome = ((x ^ (y >> 1)) & 1) | ((((x >> 2) ^ y) & 1) << 1)
            if syndrome == offsets:
                weights.append(a**(int(x==0)+int(y==0)))
                direct += sum(odds[i] for i in rows[x])*sum(odds[j] for j in rows[y])
        assert len(weights) == 16 and direct == normal**2*sum(weights)
    return 16*64**2


if __name__ == '__main__':
    for odds in (Fraction(1,97),Fraction(1,4),Fraction(2,3)):
        local_chart(odds)
    print(f"Three exact 512-section clause charts and {global_check(Fraction(1,3))} "
          "joint fibre weights passed.")
