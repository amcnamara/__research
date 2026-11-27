"""Check sketched coset affinities, hidden tags, and cross-setting collisions."""

from collections import Counter
from fractions import Fraction as F
from itertools import product


def push(point, rows):
    return sum(((point & row).bit_count() % 2) << j for j, row in enumerate(rows))


def hit_probability(rank, length):
    law = {0: F(1)}
    for _ in range(rank):
        new = Counter()
        for j, mass in law.items():
            keep = F(2**j, 2**length)
            new[j] += mass*keep
            if j < length:
                new[j+1] += mass*(1-keep)
        law = new
    return sum(mass * F(2**j, 2**length) for j, mass in law.items())


def main():
    spaces = ((0,), (0, 3), (0, 5), (0, 3, 5, 6))
    tagged = hidden = mixed = 0
    for length in (1, 2):
        maps = list(product(range(16), repeat=length))
        for space in spaces:
            rank = len(space).bit_length() - 1
            for target in range(8):
                hits = sentinel = 0
                samples = Counter()
                for rows in maps:
                    image = {push(x, rows) for x in space}
                    hits += push(target, rows) in image
                    sentinel += push(8, rows) in image
                    samples.update(push(target^x, rows) for x in space)
                h = hit_probability(rank, length)
                assert F(sentinel, len(maps)) == h
                assert F(hits-sentinel, len(maps)) == (1-h)*(target in space)
                tagged += 1
                spike = F(int(target in space), len(space))
                for z in range(2**length):
                    observed = F(samples[z], len(space)*len(maps))
                    assert observed == (1-spike)/2**length + spike*(z == 0)
                    hidden += 1
        for v, w in product(spaces, repeat=2):
            expanded = {a^b for a in v for b in w}
            for t in range(8):
                probability = F(int(t in expanded), len(expanded))
                observed = F(sum(a == b^t for a, b in product(v, w)), len(v)*len(w))
                assert observed == probability
                projected = 0
                for rows in maps:
                    av = Counter(push(a, rows) for a in v)
                    bw = Counter(push(b^t, rows) for b in w)
                    projected += sum(count*bw[z] for z, count in av.items())
                assert F(projected, len(maps)*len(v)*len(w)) == probability + (1-probability)/2**length
                mixed += 1
    print("Tagged contrasts, hidden output masses, cross-setting collision tests:", tagged, hidden, mixed)


if __name__ == "__main__":
    main()
