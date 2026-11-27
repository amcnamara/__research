"""Exact noisy-character and affine game decoding controls."""

from fractions import Fraction
from itertools import product
from math import prod

from prescribed_clause_exceptions import distribution


def character(mask, x):
    return (-1)**((mask & x).bit_count())


def push(mask, mapping):
    result = 0
    for j, i in enumerate(mapping):
        if mask >> j & 1:
            result ^= 1 << i
    return result


def check_moments():
    law = distribution()
    scale = sum(law.values())
    mapping = [0,0,1,1]
    checked = 0
    for A, B in product([1,2], [s for s in range(16) if s.bit_count() % 2]):
        r = [sum((B >> j) & 1 for j in range(4) if mapping[j] == i) for i in range(2)]
        P = push(B, mapping)
        def probability(hit):
            return prod(Fraction(count if hit >> i & 1 else 8-count, 8)
                        for i, count in enumerate(r))
        a = Fraction(1,8)**B.bit_count() if max(r) == 1 and A == P else 0
        b, c = probability(P ^ A), probability(P)
        total_e = total_v = 0
        for (x,y,z), w in law.items():
            spins = character(A,x), character(B,y), character(B,z)
            total_e += w * (prod(spins) == 1)
            total_v += w * (spins.count(-1) == 2)
        assert Fraction(total_e, scale) == (1-b)/2
        assert Fraction(total_v, 3*scale) == (3-3*b-c-2*a)/24
        checked += 1
    return checked


def check_dummy():
    # Old one-question game chooses an identity or a swap, each with probability 1/2.
    K = 3
    maps = [tuple([0,0,1,1] if swap == 0 else [1,1,0,0]) +
            tuple(2 + (i+s) % K for i in range(K) for _ in range(2))
            for swap in range(2) for s in range(K)]
    left_size, right_size = 5, 10
    dummy = sum(1 << (4+2*i) for i in range(K))
    assert set(push(dummy, m) for m in maps) == {28}
    value = max(Fraction(sum(m[b] == a for m in maps), len(maps))
                for a,b in product(range(left_size), range(right_size)))
    assert value == Fraction(1,2)
    solutions = []
    for B in range(1 << right_size):
        if B.bit_count() % 2 == 0:
            continue
        projections = {push(B, m) for m in maps}
        if len(projections) != 1:
            continue
        A, = projections
        edges = sum(sum((B >> j & 1) * (A >> m[j] & 1) for j in range(right_size))
                    for m in maps)
        attained = Fraction(edges, len(maps) * A.bit_count() * B.bit_count())
        assert Fraction(1, B.bit_count()) <= attained <= value
        solutions.append(B)
    assert dummy in solutions and min(s.bit_count() for s in solutions) == K
    return len(solutions)


def check_affine_readout():
    mapping = (0,0,1,1)
    solutions = [(push(B,mapping),B) for B in range(16) if B.bit_count()%2]
    law = distribution()
    proper = [(x,y,z,w) for (x,y,z),w in law.items() if (y ^ z) not in (0,15)]
    def raw_loss(item):
        A,B = item
        return sum(w for x,y,z,w in proper if
                   (character(A,x), character(B,y), character(B,z)).count(-1)==2)
    best = min(raw_loss(s) for s in solutions)
    def mean(group):
        return Fraction(sum(map(raw_loss,group)), len(group))
    all_mean = mean(solutions)
    for j in range(4):
        groups = [[s for s in solutions if s[1] >> j & 1 == bit] for bit in (0,1)]
        solutions = min((g for g in groups if g), key=mean)
    assert len(solutions)==1 and best == 0 and raw_loss(solutions[0]) <= all_mean
    return len(proper)


if __name__ == '__main__':
    print(f"{check_moments()} exact odd-character score pairs, {check_dummy()} affine "
          f"dummy-extension solutions, and derandomization on {check_affine_readout()} "
          "proper outcomes passed.")
