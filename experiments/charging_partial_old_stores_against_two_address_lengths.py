"""Size-biased old cells and two different lengths on the same hash.

All rows are linear apart from optional shifts. No late data is supplied
to the old processor.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import product


def store(x):
    if x < 8:
        return 0
    if x < 16:
        return 1 + (x & 1)
    return 3 + ((x >> 1) ^ 3) % 5


def check():
    n = 5
    words = range(1 << n)
    groups = Counter(store(x) for x in words)
    masses = Counter()
    real = Counter()
    empty = Counter()
    spent = 0
    full = 0
    full_rank = 0
    for rows in product(words, repeat=3):
        grid = [
            sum(((x & r).bit_count() % 2) << i for i, r in enumerate(rows))
            for x in words
        ]
        full_rank += int(len(set(grid)) == 8)
        for l in [1, 3]:
            P = 1 << l
            h = Counter((store(x), grid[x] & (P - 1)) for x in words)
            for y, size in groups.items():
                ns = [h[y, w] for w in range(P)]
                sq = sum(t * t for t in ns)
                masses[l, y] += sq
                real[l] += size * F(sq, size**2)
                empty[l] += int(0 in ns)
        spent += sum(F(1, groups[store(x)]) for x in words)
        full += 1
    assert spent == full * len(groups)
    for l in [1, 3]:
        P = 1 << l
        for y, size in groups.items():
            assert masses[l, y] == full * size * (1 + F(size - 1, P))
        invmean = F(len(groups), len(words))
        expected = F(1, P) + (1 - F(1, P)) * invmean
        assert real[l] == full * len(words) * expected
        wrong = sum(F(1, t) for t in groups.values()) / len(groups)
        assert wrong > invmean
        print(
            "address bits",
            l,
            "cells",
            sorted(groups.values()),
            "collision",
            expected,
            "charged inverse",
            invmean,
            "uniform cell inverse",
            wrong,
            "empty",
            empty[l],
        )
    print("frames", full, "onto", full_rank)
    assert full_rank == 31 * 30 * 28


if __name__ == "__main__":
    check()
