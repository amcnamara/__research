"""Literal receipt for one allowed reserved signing of the original shuffled stub columns."""

from collections import Counter
from fractions import Fraction as F
from math import isqrt
from random import Random

import numpy as np

from signed_literal_votes_on_matching_error_sources import balanced_layer_corner, typed_configuration


def positive_definite(matrix):
    """Fraction-free symmetric elimination checks all leading principal minors exactly."""
    entries = [list(map(int, row)) for row in matrix]
    previous = 1
    for k in range(len(entries)):
        pivot = entries[k][k]
        if pivot <= 0:
            return False
        for i in range(k+1, len(entries)):
            for j in range(k+1, len(entries)):
                value = pivot*entries[i][j] - entries[i][k]*entries[k][j]
                assert value % previous == 0
                entries[i][j] = value//previous
        previous = pivot
    return True


def fixture(side, packets, seed):
    rng = Random(seed)
    names = list(range(3*side))
    rng.shuffle(names)
    switch = rng.getrandbits(3*side)
    translated = sum((switch >> i & 1) << j for i, j in enumerate(names))
    received = Counter()
    ideal = np.zeros((3*side, 3*side), dtype=np.int64)
    occupied = set()
    masks = [balanced_layer_corner(int(i >= 33), i-33 if i >= 33 else i) for i in range(64)]
    for i, (row, typ, reserved) in enumerate(typed_configuration(side, packets, rng)):
        raw = 7 if reserved else typ ^ masks[(i//(24*side)) % 64]
        indices = [v-1 for v in row]
        sites = tuple(names[j] for j in indices)
        if typ ^ raw == 0:
            for j, k in ((0, 1), (0, 2), (1, 2)):
                ideal[sites[j], sites[k]] += 1
                ideal[sites[k], sites[j]] += 1
        if occupied.isdisjoint(sites):
            occupied.update(sites)
            raw = (3, 5, 6)[(i+seed)%3]
        corner = raw ^ sum((switch >> v & 1) << j for j, v in enumerate(indices))
        received[tuple((v+1)*(-1 if corner >> j & 1 else 1) for j, v in enumerate(sites))] += 1
    return names, translated, received, ideal, len(occupied)//3


def check_fixture(side, packets, seed):
    names, planted, rows, ideal, matching = fixture(side, packets, seed)
    size = len(names)
    votes = [0]*size
    for row, count in rows.items():
        for lit in row:
            votes[abs(lit)-1] += count if lit > 0 else -count
    assert all(votes)
    vote = sum(int(v > 0) << i for i, v in enumerate(votes))
    assert vote ^ planted == sum(int(i % side >= side//2) << v for i, v in enumerate(names))
    actual = np.zeros_like(ideal)
    for row, count in rows.items():
        sites = [abs(lit)-1 for lit in row]
        if all(int(lit < 0) == (vote >> v & 1) for lit, v in zip(row, sites)):
            for j, k in ((0, 1), (0, 2), (1, 2)):
                actual[sites[j], sites[k]] += count
                actual[sites[k], sites[j]] += count
    assert int(abs(ideal-actual).sum(axis=1).max()) <= 2
    half = side//2
    within = half*np.eye(size, dtype=np.int64)
    center = side*np.eye(size, dtype=np.int64)
    for i in range(3):
        group = names[i*side:(i+1)*side]
        center[np.ix_(group, group)] -= 1
        for sub in (group[:half], group[half:]):
            within[np.ix_(sub, sub)] -= 1
    signal = 12*31*(packets//128)
    typ = np.array([1 if vote >> j & 1 == planted >> j & 1 else -1 for j in range(size)])
    assert np.array_equal(center @ ideal @ center @ typ, side**2*signal*typ)
    compressed = within @ ideal @ within
    # Find a certified upper endpoint for the complement. The floating value only proposes an integer.
    bound = int(np.ceil(np.linalg.eigvalsh(compressed.astype(float))[-1]/half**2))+1
    assert positive_definite(half**2*bound*np.eye(size, dtype=np.int64)-compressed)
    gap = signal-max(0, bound)
    assert gap > 2 and F(8*size, (gap-2)**2) < 1
    _, directions = np.linalg.eigh((center @ actual @ center).astype(float))
    mask = sum(int(x < 0) << i for i, x in enumerate(directions[:, -1]))
    word = vote ^ mask
    flips = [sum(1 << v for v in names[i*side:(i+1)*side]) for i in range(3)]
    candidates = [word ^ (flips[0] if h & 1 else 0) ^ (flips[1] if h & 2 else 0)
                  ^ (flips[2] if h & 4 else 0) for h in range(8)]
    scores = [sum(c for row, c in rows.items()
                  if all((y >> (abs(lit)-1) & 1) == int(lit < 0) for lit in row)) for y in candidates]
    assert planted in candidates and min(scores) == 0
    return sum(rows.values()), matching, signal, bound, min(scores), min(abs(v) for v in votes)


def asymptotic_bounds():
    d, r = 14*(128**2-128), 31*128
    assert F(283, 200)**2 > 2
    bound = 12*F(483, 100)*(isqrt(d-1)+1 + isqrt(r-1)+1 + 2)
    assert bound < 32000 and r*12-32000 == 15616
    assert F(24, (15616-2)**2) < F(7, 8*65536)
    return d, r, bound


if __name__ == "__main__":
    print("unreserved/reserved clone degrees and certified contrast upper", asymptotic_bounds(), flush=True)
    for side in (2, 4):
        print("side, literal rows, matching, signal, complement upper, native source loss, vote margin",
              side, check_fixture(side, 128, 37), flush=True)
