"""Enumerate adaptive stopping traces and a packed-label physical-output control."""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import comb, prod

from complementary_minors_after_summing_private_sites import BINARY
from product_weights_on_repeated_terminal_witnesses import nonsingular_minor


def prefix_kernels(n, masses):
    totals = defaultdict(int)
    for word, mass in enumerate(masses):
        for length in range(n + 1):
            totals[length, word % (1 << length)] += mass
    return {(i, z, b): Fraction(totals[i + 1, z | (b << i)], totals[i, z])
            for i in range(n) for z in range(1 << i) for b in (0, 1)}


def menu(n):
    # One full-support product and one positive marginal of [0 I; I B].
    product_mass = [3 ** w.bit_count() for w in range(1 << n)]
    minors = [nonsingular_minor(BINARY[:n], s) for s in range(1 << n)]
    mirror_mass = [sum(v for s, v in enumerate(minors) if not s & w)
                   for w in range(1 << n)]
    return [prefix_kernels(n, m) for m in (product_mass, mirror_mass)]


def switch_probability(pos, prefix, label):
    return Fraction(1 + (pos + prefix.bit_count() + label) % 3, 5)


def label_probability(pos, prefix, label):
    first = Fraction(1 + (prefix.bit_count() + pos) % 3, 4)
    return (first, 1 - first)[label]


def forward(n, budget, kernels):
    layer = {(0, label, 0): label_probability(0, 0, label) for label in range(2)}
    for pos in range(n):
        following = defaultdict(Fraction)
        for (prefix, label, used), mass in layer.items():
            switch = switch_probability(pos, prefix, label) if pos and used < budget else 0
            choices = [(label, used, 1 - switch)]
            if switch:
                choices.extend((other, used + 1, switch * label_probability(pos, prefix, other))
                               for other in range(2))
            for active, count, weight in choices:
                for bit in (0, 1):
                    word = prefix | (bit << pos)
                    following[word, active, count] += mass * weight * kernels[active][pos, prefix, bit]
        layer = following
    return [sum(mass for (prefix, _, _), mass in layer.items() if prefix == word)
            for word in range(1 << n)]


def trace_check(n=6, budget=2):
    kernels = menu(n)
    expected = forward(n, budget, kernels)
    mixture = [Fraction(0) for _ in expected]
    checks = schedules = 0
    for count in range(budget + 1):
        for times in combinations(range(1, n), count):
            forced_total = 0
            for word in range(1 << n):
                for labels in product(range(2), repeat=count + 1):
                    segment = 0
                    forced = label_probability(0, 0, labels[0])
                    timing = Fraction(1)
                    for pos in range(n):
                        prefix = word % (1 << pos)
                        if pos and segment < budget:
                            hazard = switch_probability(pos, prefix, labels[segment])
                            if pos in times:
                                segment += 1
                                timing *= hazard
                                forced *= label_probability(pos, prefix, labels[segment])
                            else:
                                timing *= 1 - hazard
                        bit = (word >> pos) & 1
                        forced *= kernels[labels[segment]][pos, prefix, bit]
                    actual = timing * forced
                    assert 0 <= actual <= forced
                    mixture[word] += actual
                    forced_total += forced
                    checks += 1
            assert forced_total == 1
            schedules += 1
    assert mixture == expected and sum(mixture) == 1
    assert schedules == sum(comb(n - 1, j) for j in range(budget + 1))
    return schedules, checks


def packed_control():
    # Correlated full-support target on six raw sites. Every label stays in a
    # fixed global product menu. Actual observed prefixes choose its next weights.
    n, width = 6, 2
    values = [1 + (13 * w + w.bit_count() ** 3) % 47 for w in range(1 << n)]
    target = [Fraction(v, sum(values)) for v in values]
    noise = Fraction(1, 2 * n)
    proposal = []
    for word in range(1 << n):
        mass = Fraction(1)
        for start in range(0, n, width):
            prefix = word % (1 << start)
            observed = (word >> start) % (1 << width)
            chunk = [sum(t for w, t in enumerate(target)
                         if w % (1 << (start + width)) == prefix | (z << start))
                     for z in range(1 << width)]
            mass *= sum(p * noise ** (z ^ observed).bit_count()
                        * (1 - noise) ** (width - (z ^ observed).bit_count())
                        for z, p in enumerate(chunk)) / sum(chunk)
        proposal.append(mass)
    assert sum(proposal) == 1
    assert all(q >= p * (1 - noise) ** n for q, p in zip(proposal, target))
    moment = sum(p ** 2 / q for q, p in zip(proposal, target))
    assert 1 <= moment <= 2
    return float(moment)


def clean_pack(k=5, width=2):
    noise = Fraction(1, 48 * k)
    word_mass = ((1 - noise) ** 24 + noise ** 24) / 2
    for x in range(1 << k):
        mass = Fraction(1)
        for start in range(0, k, width):
            size = min(width, k - start)
            observed = (x >> start) % (1 << size)
            mass *= sum(prod(noise ** 24 if (z ^ observed) >> j & 1 else (1 - noise) ** 24
                             for j in range(size)) for z in range(1 << size)) / 2 ** size
        assert mass == word_mass ** k
    return float((2 * word_mass) ** (-k))


if __name__ == "__main__":
    print("Adaptive schedules and labelled word masses checked:", *trace_check())
    print("Packed six-site target C:", packed_control())
    print("Five clean 24-copy blocks with a four-label menu, C:", clean_pack())
