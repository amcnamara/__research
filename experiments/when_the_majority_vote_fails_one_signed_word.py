"""Four timings. Ordinary majority has a wrong orientation at one seed.

Score a bounded rational function of the same block sum. The bits of the
question are generated from those scores before the old block is named.
Use exact expectations over the independent coins and the fair fallback.
"""

from collections import Counter
from fractions import Fraction
from functools import cache
from math import isqrt
from random import Random

from asking_for_a_product_row_before_and_after_the_first_reply import (
    ROWTYPES,
    Y,
    early,
    late_part,
    old,
    parity,
)


@cache
def turn(n, r):
    """Imaginary part of ((l+i)/(l-i))^r for l=ceil(4 sqrt n)."""
    ell = isqrt(16*n-1)+1
    x, y, d = ell**2-1, 2*ell, ell**2+1
    a, b = 1, 0
    for _ in range(abs(r)):
        a, b = a*x-b*y, b*x+a*y
    assert a*a+b*b == d**(2*abs(r))
    return Fraction(b if r >= 0 else -b, d**abs(r))


def main():
    rng = Random(32451)
    seeds = [i if i < 8 or i % 8 == 0 else
             i | (1 if i == 9 else rng.getrandbits(3)) << 6 for i in Y]
    order = sorted(Y, key=lambda i: not (i < 8 or i % 8 == 0 or i == 9))
    assert order[:16] == [*range(9), 9, 16, 24, 32, 40, 48, 56]
    base, answer = old.plant(0)
    assert old.search(base) == [answer]
    fixed, addr = early(base, answer, seeds.__getitem__)
    delta = late_part(fixed)
    assert sum(parity(22 & d) for d in delta) == 16
    values = [[1-2*parity(22 & delta[addr[t*64+i]]) for i in order]
              for t in ROWTYPES]
    for j in range(64):
        assert sum(v[j] for v in values) == 0
        assert all(sum(v[j]*v[i] for v in values) == 0 for i in range(j))

    for a in range(4):
        n = 16 >> a
        frequencies = [Counter() for _ in Y]
        for v in values:
            # Early a-bit prefix. Give one answer probability to each
            # of its four possible groups, followed by one return bit.
            for prefix in range(1 << a):
                start = prefix*4*n
                sums = [sum(v[start+j*n:start+(j+1)*n]) for j in range(4)]
                for i in range(start, start+4*n):
                    frequencies[i][v[i]*sums[(i-start)//n]] += 1
        hard = []
        smooth = []
        for tally in frequencies:
            assert sum(tally.values()) == 1024
            # Fair ties in the first rule. In each rule fallback uses an
            # independent uniform diagonal. Both masks are fair when fresh.
            hard.append(Fraction(sum(((r > 0)-(r < 0))*k
                                     for r, k in tally.items()), 1024))
            smooth.append(sum(turn(n, r)*k for r, k in tally.items())/1024)
        if a == 0:
            assert hard[0] == Fraction(-19, 128)
            assert sum(hard)/64 == Fraction(375, 2048)
            assert frequencies[0] == Counter({-2: 392, 0: 392, 6: 112, 8: 112,
                                               14: 8, 16: 8})
            assert Fraction(1, 2)+hard[0]/4 == Fraction(237, 512)
        assert min(smooth) > Fraction(1, 12)
        print("early", a, "worst votes", min(hard),
              "smooth separation lower millionths",
              500000+int(min(smooth)*250000), "substitute 1/2")
    print("physical comparisons", len(addr))


if __name__ == "__main__":
    main()
