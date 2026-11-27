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


def cross_setting_witnesses():
    # Each color is a matching, with one edge at each pole.
    blocks = [(0, 0, 0, 1), (0, 1, 2, 3), (1, 0, 0, 2),
              (1, 1, 1, 3), (2, 0, 0, 3), (2, 1, 1, 2)]
    by_color = [sum(1 << e for e, row in enumerate(blocks) if row[0] == i) for i in range(3)]
    active = [sum(1 << e for e, (i, b, _, _) in enumerate(blocks) if (a >> i) & 1 == b)
              for a in range(8)]
    parities = [sum(((((y >> j) ^ (y >> k)) & 1) << e)
                    for e, (_, _, j, k) in enumerate(blocks)) for y in range(16)]
    collisions = silent_means = 0
    for target in range(64):
        sources = {}
        for a, y in product(range(8), range(16)):
            shifted = active[a] & (parities[y] ^ target)
            sources.setdefault(shifted, []).append((a, y))
        for a in range(8):
            silence = Counter()
            for y in range(16):
                z = active[a] & parities[y]
                silent = [i for i, rows in enumerate(by_color) if rows & z == 0]
                silence.update(silent)
                for other, yprime in sources.get(z, []):
                    errors = active[a] & (parities[y ^ yprime] ^ target)
                    for i, rows in enumerate(by_color):
                        if i not in silent:
                            assert (a ^ other) & (1 << i) == 0 and rows & errors == 0
                    assert errors.bit_count() <= sum(by_color[i].bit_count() for i in silent)
                    collisions += 1
            for i, rows in enumerate(by_color):
                assert F(silence[i], 16) == F(1, 2**(active[a] & rows).bit_count())
                silent_means += 1
    return collisions, silent_means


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
    second_moments = 0
    for length in (1, 2, 3):
        for space in spaces:
            for target in (0, 1, 4):
                total = 0
                count = 0
                for rows in product(range(8), repeat=length):
                    image = {push(x^target, rows) for x in space}
                    scale = (1 << length) // len(image)
                    total += sum((scale if z in image else 0)**2 for z in range(1 << length))
                    count += 1 << length
                assert F(total, count) == 1 + F((1 << length)-1, len(space))
                second_moments += 1
    print("Tagged contrasts, hidden output masses, cross-setting collision tests:", tagged, hidden, mixed)
    print("Native cross-setting witnesses and exact silence probabilities:", *cross_setting_witnesses())
    print("Exact likelihood second moments:", second_moments)


if __name__ == "__main__":
    main()
