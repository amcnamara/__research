"""Two ways to obtain a physical parity at a fixed message budget.

Use all choices of the first nine coefficients and constant from the
signed product-row test, with an independent systematic encoding.
"""

from fractions import Fraction
from itertools import combinations
from random import Random

from asking_for_a_product_row_before_and_after_the_first_reply import (
    ROWTYPES,
    N,
    Y,
    early,
    late_part,
    old,
    parity,
)


def bent(x):
    return parity(x & (x >> 1) & 21)


def signed(x):
    return 1-2*x


def main():
    base, x = old.plant(0)
    assert old.search(base) == [x]
    coins = Random(32451)
    seeds = [i | (coins.getrandbits(3) << 6) for i in Y]
    fixed, addr = early(base, x, seeds.__getitem__)
    delta = late_part(fixed)
    receiver = Random(713)
    initial = 0
    for _ in range(5):
        initial ^= receiver.getrandbits(N+1)
    assert sum(parity(22 & d) for d in delta) == 16
    # Scores are excess over fair in units of 1/2. A fair fallback
    # and mask 22 both give exactly 1/2 on the substituted experiment.
    short = (0, 3, 4, 6)
    totals = {s: [0]*64 for s in short}
    groups = [0]*64
    for q in ROWTYPES:
        row = initial ^ q
        w = row >> 1 & 511
        bits = [parity(row & (1 | (x ^ u) << 1)) for u in seeds]
        signs = [signed(z) for z in bits]
        # Each of four groups has an independent uniform translation
        # of its four message bits. Given the actual seed and its message,
        # the three other words are independent, each in its own group.
        sums = [sum(signs[16*j:16*j+16]) for j in range(4)]
        common = parity(row & (1 | (x << 1)))
        for y in Y:
            z = addr[64*q+y]
            assert bits[y] == z & 1 and 2*parity(22 & delta[z])-1 == signs[y]
            u = seeds[y]
            a = sums.copy()
            a[y//16] = 16*signs[y]
            # Expected majority sign, with a fair tie, multiplied by 8*16^3.
            vote = 3*sum(a)*256 - sum(i*j*k for i, j, k in combinations(a, 3))
            groups[y] += signs[y]*(8*4096+vote)
            for s in short:
                req = (w >> 3) & ((1 << s)-1)
                mask = (1 << (6-s))-1
                left = u >> (3+s)
                right = w >> (3+s)
                known = common ^ parity((u & 7) & w)
                total = 0
                for shift in range(mask+1):
                    reply = parity(req & (u >> 3)) ^ bent(left ^ shift)
                    guess = known ^ reply ^ parity(right & shift) ^ bent(right)
                    total += (1-guess)*signs[y]
                totals[s][y] += total
    for s in short:
        scores = {Fraction(1, 2)+Fraction(t, 2048 << (6-s)) for t in totals[s]}
        assert scores == {Fraction(1, 2)+Fraction(1, 4 << ((7-s)//2))}
        print("question", s, "separation", scores.pop())
    rates = [Fraction(1, 2)+Fraction(t, 4096*2*1024*16) for t in groups]
    # On the four signs majority has linear coefficient 3/8 and
    # each triple coefficient -1/8. Orthogonality leaves 3/8 less
    # the conditional probability of another triple summing to y over 8.
    for y in Y:
        buckets = [seeds[j:j+16] for j in range(0, 64, 16) if j//16 != y//16]
        hits = sum(i ^ j ^ k == seeds[y]
                   for i in buckets[0] for j in buckets[1] for k in buckets[2])
        assert rates[y] == Fraction(1, 2) + (3 - Fraction(hits, 4096))/32
    print("groups", min(rates), max(rates), "matched 1/2", len(addr))


if __name__ == "__main__":
    main()
