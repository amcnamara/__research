"""Check the two uncentered eigenspaces, chronological dependencies and clock margins."""

from collections import Counter
from fractions import Fraction as F
from random import Random

import numpy as np

from spectral_repair_on_unsubdivided_vote_layers import balanced_rows
from spectral_starts_on_switched_matching_sources import SignedPairStart


def rank_mod(matrix, prime):
    rows = [[int(x) % prime for x in row] for row in matrix]
    rank = 0
    for j in range(len(rows[0])):
        pos = next((i for i in range(rank, len(rows)) if rows[i][j]), None)
        if pos is None:
            continue
        rows[rank], rows[pos] = rows[pos], rows[rank]
        scale = pow(rows[rank][j], -1, prime)
        for i in range(rank+1, len(rows)):
            factor = rows[i][j]*scale % prime
            rows[i] = [(a-factor*b) % prime for a, b in zip(rows[i], rows[rank])]
        rank += 1
    return rank


def extreme_checks():
    ranks = starts = 0
    for n in (4, 8, 16, 32):
        rows, _ = balanced_rows(n, 1, 319)
        model = SignedPairStart(rows, Random(17))
        for h, signed in enumerate(model.blocks):
            matrix = abs(signed)
            degree = int(sum(matrix[0]))//2
            assert all(row.sum() == 2*degree for row in matrix)
            assert rank_mod(matrix+degree*np.eye(3*n, dtype=np.int64), 1009) == 3*n-2
            ranks += 1
            for _, direction in model.directions(h, False):
                for word in model.starts(direction):
                    mismatch = word ^ model.vote
                    assert all(len({mismatch >> i & 1 for i in shore}) == 1 for shore in model.shores)
                    starts += 1
    return ranks, starts


def chronological_checks():
    rng = Random(918)
    rows = [(0, 1, 2), (2, 3, 4), (4, 5, 6), (6, 7, 8)]
    neighbors = [{u for row in rows if v in row for u in row} for v in range(9)]
    distance = {0: 0}
    for d in range(1, 5):
        for v in range(9):
            if v not in distance and any(distance.get(u) == d-1 for u in neighbors[v]):
                distance[v] = d
    masks = [sum(1 << v for v in row) for row in rows]
    def update(word, site, right):
        incident = [j for j, row in enumerate(rows) if site in row]
        wrong = sum(((word & masks[j]).bit_count() ^ (right >> j)) & 1 for j in incident)
        return word ^ (1 << site) if 2*wrong > len(incident) else word
    steps = differences = transitions = 0
    for radius in (1, 2, 3):
        inside = sum(1 << v for v in range(9) if distance[v] < radius)
        for _ in range(4096):
            right = rng.getrandbits(4)
            full = rng.getrandbits(9)
            frozen = (full & inside) | (rng.getrandbits(9) & ~inside)
            chain = [0]*9
            for _ in range(18):
                site = rng.randrange(9)
                full = update(full, site, right)
                if distance[site] < radius:
                    frozen = update(frozen, site, right)
                chain[site] = 1+max(chain[u] for u in neighbors[site])
                if (full ^ frozen) & 1:
                    assert chain[0] >= radius
                    differences += 1
                steps += 1
    for right in range(16):
        for word in range(512):
            nexts = Counter(update(word, s, right) for s in range(9))
            nexts.pop(word, None)
            assert all(count == 1 for count in nexts.values())
            transitions += len(nexts)
    return steps, differences, transitions


if __name__ == "__main__":
    print("exact minimum-space ranks and oriented single-mask extremes", extreme_checks(), flush=True)
    print("clock histories by prefix, observed discrepancies, legal transitions", chronological_checks(), flush=True)
    assert F(2,200) + F(1,40) + F(2,200) + F(1,32) + F(1,50) < F(1,8)
    assert F(1,8)**3 < F(1,9)
