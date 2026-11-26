"""Exact small Walsh-shift moments, rank disturbance, and trace designs."""

from fractions import Fraction
from itertools import combinations
from random import Random

from cubic_fourier_accuracy import phase_fourth, parity


def matrix_rank(rows):
    pivots = {}
    for word in rows:
        while word and word.bit_length() in pivots:
            word ^= pivots[word.bit_length()]
        if word:
            pivots[word.bit_length()] = word
    return len(pivots)


def quadratic_masks(n):
    return [(1 << a) | (1 << b) for a,b in combinations(range(n),2)]


def alternating_rank(n, coeff):
    rows = [0] * n
    for j,(a,b) in enumerate(combinations(range(n),2)):
        if coeff >> j & 1:
            rows[a] |= 1 << b
            rows[b] |= 1 << a
    return matrix_rank(rows)


def twist_checks(rng):
    total = 0
    for n, iterations in ((3,12),(4,10),(5,3)):
        size = 1 << n
        pairs = quadratic_masks(n)
        qvalues = [sum(int(x & pair == pair) << j for j,pair in enumerate(pairs))
                   for x in range(size)]
        for _ in range(iterations):
            f = [rng.randrange(2) for _ in range(size)]
            orig = phase_fourth(f)
            mu = Fraction(3*size-2,size**2)
            cubes = sum(sum(1-2*(f[x]^f[x^a]^f[x^b]^f[x^a^b]) for x in range(size))**2
                        for a in range(size) for b in range(size))
            u3 = Fraction(cubes,size**4)
            fourths = []
            for coeff in range(1 << len(pairs)):
                z = phase_fourth([v ^ parity(coeff & q) for v,q in zip(f,qvalues)])
                k = alternating_rank(n,coeff)
                assert orig/(1 << k) <= z <= orig*(1 << k)
                fourths.append(z)
            assert sum(fourths)/len(fourths) == mu
            assert sum((z-mu)**2 for z in fourths)/len(fourths) == 6*(u3-mu)/(size**2)
            total += len(fourths)
    return total


def field_mul(a,b,modulus):
    result = 0
    high = 1 << (modulus.bit_length()-1)
    while b:
        if b & 1:
            result ^= a
        a <<= 1
        if a & high:
            a ^= modulus
        b >>= 1
    return result


def trace_designs():
    total = 0
    for n,modulus in ((4,0b10011),(5,0b100101),(6,0b1000011)):
        pairs = list(combinations(range(n),2))
        responses = []
        for a,b in pairs:
            u,v = 1 << a,1 << b
            x,y = u,v
            word = 0
            for j in range(n//2):
                x = field_mul(x,x,modulus)
                y = field_mul(y,y,modulus)
                local = field_mul(u,y,modulus) ^ field_mul(v,x,modulus)
                word |= local << (n*j)
            responses.append(word)
        sums = [0] * (1 << len(pairs))
        for mask in range(1,len(sums)):
            low = mask & -mask
            sums[mask] = sums[mask ^ low] ^ responses[low.bit_length()-1]
            r = alternating_rank(n,mask)//2
            assert sums[mask] & ((1 << (n*r))-1)
            total += 1
    return total


def public_pin_check():
    # One public word x and one private y. The shared verifier accepts if x*y=1.
    # Coordinates for v are x',y,t,z0,z1,z2. u carries tags, gate and pin.
    f = [[],[]]
    for u in range(1 << 7):
        for v in range(1 << 6):
            w = v & 3
            t = (v >> 2) & 1
            z = v >> 3
            tag = w | ((z ^ (((w << 1)|1) if t else 0)) << 2)
            gate = (z & 1) ^ ((w & 1) & (z >> 2))
            for pin in range(2):
                pin_value = ((w & 1) ^ pin) & z & 1
                labelled = tag | ((gate & 1) << 5) | (pin_value << 6)
                f[pin].append(parity(u & labelled))
            assert f[0][-1]^f[1][-1] == (z & 1) & (u >> 6)
    z0,z1 = map(phase_fourth,f)
    assert z0 == Fraction(1,2**12)
    assert z1/z0 == Fraction(7,4)
    return z1/z0


if __name__ == "__main__":
    print("quadratic twist moments and rank comparisons",twist_checks(Random(1489)))
    print("nonzero alternating tensors distinguished at their half rank",trace_designs())
    print("fixed cubic part, one rank-two public shift; measured moment ratio",public_pin_check())
