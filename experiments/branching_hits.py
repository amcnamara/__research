"""Check shifted evaluations on message trees and the ten-tag obstruction."""
from itertools import permutations, product
from random import Random


def mul(a, b, modulus):
    order = 1 << (modulus.bit_length() - 1)
    value = 0
    while b:
        if b & 1:
            value ^= a
        b >>= 1
        a <<= 1
        if a & order:
            a ^= modulus
    return value


def power(a, exponent, modulus):
    result = 1
    while exponent:
        if exponent & 1:
            result = mul(result, a, modulus)
        a = mul(a, a, modulus)
        exponent >>= 1
    return result


def inverse(a, modulus):
    assert a
    order = 1 << (modulus.bit_length() - 1)
    result = power(a, order - 2, modulus)
    assert mul(result, a, modulus) == 1
    return result


def fuse(gate, left, right, modulus):
    a, b = left
    c, d = right
    if gate == 'series':
        return mul(a, c, modulus), mul(b, d, modulus)
    return mul(a, c, modulus) ^ mul(b, d, modulus), mul(a, d, modulus) ^ mul(b, c, modulus)


def regular_checks():
    modulus = 0b10011
    field = range(16)
    charts = list(permutations(range(3), 2))
    tags = (0, 1, 2)
    omega = 6

    def masks(x, chart):
        entries = (1, x, 1 ^ x)
        return tuple(entries[i] for i in chart)

    samples = [(y, z) for y in range(3, 7) for z in range(4)]
    rows = [
        [[masks(omega ^ mul(z, inverse(y ^ tag, modulus), modulus), chart)
          for y, z in samples] for chart in charts]
        for tag in tags
    ]
    regular = 0
    baseline_misses = 0
    for indices in product(range(6), repeat=3):
        base = [masks(omega, charts[i]) for i in indices]
        for lower, upper in product(('series', 'parallel'), repeat=2):
            child = fuse(lower, base[0], base[1], modulus)
            if child == (0, 0):
                continue
            initial = fuse(upper, child, base[2], modulus)
            regular += 1
            baseline_misses += initial[1] == 0
            image = set()
            for a, b, c in zip(*(rows[i][indices[i]] for i in range(3))):
                p, q = fuse(upper, fuse(lower, a, b, modulus), c, modulus)
                if p:
                    image.add(mul(q, inverse(p, modulus), modulus))
                elif q:
                    image.add(16)
            assert len(image) >= 2
    return regular, baseline_misses


def independent_checks():
    modulus = 0x1053
    # Verifying every nonzero element has an inverse also checks the modulus.
    for elem in range(1, 4096):
        inverse(elem, modulus)
    t = 2
    sums = [1 ^ t, t ^ (1 << 2), (1 << 4) ^ (1 << 5),
            (1 << 5) ^ (1 << 6), t ^ (1 << 5)]
    tags = []
    for i, s in enumerate(sums):
        u = 1 << (7 + i)
        tags.extend((u, u ^ s))
    span = {0}
    for tag in tags:
        span.update([tag ^ x for x in span])
    assert len(span) == 1024

    def root(xs):
        pairs = [
            fuse('parallel', (1 ^ xs[2 * i], 1), (1 ^ xs[2 * i + 1], 1), modulus)
            for i in range(5)
        ]
        left = fuse('series', pairs[0], pairs[1][::-1], modulus)
        right = fuse('series', pairs[2], pairs[3][::-1], modulus)
        return fuse('parallel', fuse('parallel', left, right, modulus), pairs[4], modulus)

    rng = Random(611)
    for _ in range(128):
        y = rng.choice([x for x in range(4096) if x not in tags])
        z = rng.randrange(1, 4096)
        xs = [mul(z, inverse(y ^ tag, modulus), modulus) for tag in tags]
        assert root(xs)[1] == 0
    assert any(root([rng.randrange(4096) for _ in tags])[1] for _ in range(16))
    return len(span), len(tags)


if __name__ == '__main__':
    regular, misses = regular_checks()
    print(f'{regular} regular three-leaf trees hit; {misses} missed the unperturbed odd row')
    span, tags = independent_checks()
    print(f'{tags} tags span {span} elements; all 128 unshifted samples missed the nonzero odd root')
