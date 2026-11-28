"""Exact controls for the near-full-rank theorem on clean XOR words."""

from functools import cache
from fractions import Fraction
from itertools import combinations_with_replacement
from math import isqrt, prod
from random import Random

from cut_rank_of_projected_terminal_laws import cut_rank, symmetric_rows
from product_weights_on_repeated_terminal_witnesses import nonsingular_minor


def greedy_columns(initial, ordered):
    pivots = {}

    def insert(v):
        while v:
            i = v.bit_length() - 1
            if i not in pivots:
                pivots[i] = v
                return True
            v ^= pivots[i]
        return False

    for v in initial:
        insert(v)
    return [label for label, v in ordered if insert(v)]


SCALE = 1 << 32


@cache
def upper_power(probability):
    """Return ceil(2^32 p^(255/256)) by eight exact square roots."""
    top = SCALE ** 256 * probability.numerator ** 255
    bottom = probability.denominator ** 255
    root = top // bottom
    for _ in range(8):
        root = isqrt(root)
    return root + int(root ** 256 * bottom < top)


def compare_fibers(rows, visible, twist, activities):
    n = len(rows)
    pairs = [(1 << i, row) for i, row in enumerate(rows)]
    pairs = [pair[::-1] if twist >> i & 1 else pair for i, pair in enumerate(pairs)]
    labels = [(i, b) for i in range(visible) for b in (0, 1)]

    def priority(label):
        i, b = label
        return Fraction(activities[i][b], activities[i][1 - b]), (2 * b - 1) * (i + 1)

    ordered = [(label, pairs[label[0]][label[1]]) for label in sorted(labels, key=priority,
                                                                      reverse=True)]
    hidden = pairs[visible:]
    forced = greedy_columns((v for pair in hidden for v in pair), ordered)
    assert len(forced) == visible - cut_rank(rows, visible)
    assert len({i for i, _ in forced}) == len(forced)
    words = range(1 << visible)
    weights = [prod(activities[i][w >> i & 1] for i in range(visible)) for w in words]
    support = [nonsingular_minor(rows, s ^ twist) for s in range(1 << n)]
    fibers = power_checks = 0
    for h in range(1 << len(hidden)):
        mass = [weight * support[(h << visible) | w] for w, weight in enumerate(weights)]
        total = sum(mass)
        if not total:
            continue
        basis = greedy_columns((pair[h >> i & 1] for i, pair in enumerate(hidden)), ordered)
        assert len(basis) == len({i for i, _ in basis}) == visible
        assert set(forced).issubset(basis)
        mode = sum(b << i for i, b in basis)
        assert mass[mode] == max(mass)
        for w in words:
            distance = (w ^ mode).bit_count()
            assert (1 << distance) * mass[w] ** 2 <= total ** 2
        fibers += 1
        if visible >= 3:
            a = sum(weight for w, weight in enumerate(mass) if w & 7 == 0)
            b = sum(weight for w, weight in enumerate(mass) if w & 7 == 7)
            major, minor = max(a, b), min(a, b)
            if 4 * major >= total:
                assert (64 * (total - a - b)) ** 3 >= minor ** 2 * total
            assert upper_power(Fraction(a, total)) + upper_power(Fraction(b, total)) <= SCALE
            power_checks += 1
        if visible >= 6:
            # Two complete three-copy blocks after summing all other visibles.
            masses = [sum(weight for w, weight in enumerate(mass) if w & 63 == z)
                      for z in (0, 7, 56, 63)]
            assert sum(upper_power(Fraction(x, total)) for x in masses) <= SCALE
            power_checks += 1
    return fibers, power_checks


def matrix_controls():
    fibers = powers = matrices = 0
    for n in range(1, 5):
        entries = list(combinations_with_replacement(range(n), 2))
        for s in range(1 << len(entries)):
            rows = symmetric_rows(n, (e for j, e in enumerate(entries) if s >> j & 1))
            for v in range(1, n + 1):
                # Include ties, twists, unequal odds and complementary preferences.
                activities = [(1, 1) if (i + s) % 3 == 0 else
                              ((i + 2, 1) if i % 2 else (1, i + 2)) for i in range(v)]
                f, p = compare_fibers(rows, v, s % (1 << n), activities)
                fibers += f
                powers += p
            matrices += 1
    rng = Random(241128)
    for _ in range(24):
        entries = (e for e in combinations_with_replacement(range(9), 2) if rng.getrandbits(1))
        rows = symmetric_rows(9, entries)
        activities = [(rng.randint(1, 6), rng.randint(1, 6)) for _ in range(6)]
        f, p = compare_fibers(rows, 6, rng.randrange(1 << 9), activities)
        fibers += f
        powers += p
        matrices += 1
    return matrices, fibers, powers


def exact_covers(k=8):
    for mirrored in range(k + 1):
        components = 1 << (k - mirrored)
        masses = [Fraction(0) for _ in range(1 << k)]
        for fixed in range(components):
            for free in range(1 << mirrored):
                word = (fixed << mirrored) | free
                masses[word] += Fraction(1, components << mirrored)
        assert all(p == Fraction(1, 1 << k) for p in masses)
        assert components == 2 ** (k - (24 * mirrored) // 24)
    return k + 1


if __name__ == "__main__":
    print("Matrices, positive hidden fibers and rational power checks:", *matrix_controls())
    print("Exact mixtures at all block ranks on eight 24-copy differences:", exact_covers())
