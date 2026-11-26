"""Check positive reweighting and the Walsh-to-code objective over exact integers."""

from itertools import product
from random import Random


def transform(values):
    out = list(values)
    width = 1
    while width < len(out):
        for start in range(0, len(out), 2 * width):
            for j in range(start, start + width):
                a, b = out[j], out[j + width]
                out[j], out[j + width] = a + b, a - b
        width *= 2
    return out


def eval_local(x, normals):
    return sum(((x & v).bit_count() % 2) << i for i, v in enumerate(normals))


def expand(n, local_terms):
    spectrum = [0] * (1 << n)
    for normals, costs in local_terms:
        for subset, coefficient in enumerate(transform(costs)):
            v = 0
            for i, normal in enumerate(normals):
                if subset >> i & 1:
                    v ^= normal
            spectrum[v] += coefficient * ((1 << n) // len(costs))
    return spectrum


def checks():
    h, a, b = 1, 2, 4
    terms = [([h, a], [0, 0, 0, 1]), ([h, b], [0, 0, 0, 1]),
             ([h, a, b], [0, 1, 0, 0, 0, 0, 0, 0]), ([h, a ^ b], [0, 0, 0, 1])]
    assert all(expand(3, terms))
    scaled = [(ns, [c * (2 if i == 2 else 1) for c in costs]) for i, (ns, costs) in enumerate(terms)]
    assert expand(3, scaled) == [8, -8, 0, 0, 0, 0, 0, 0]
    for a, b, c, f in product((0, 1), repeat=4):
        assert (len({a, b, c, f}) > 1) == any(
            len({a, b, y}) > 1 and len({1 - y, c, f}) > 1 for y in (0, 1))
    rng = Random(6751)
    count = 0
    for _ in range(260):
        n = rng.randrange(3, 8)
        local = []
        for _ in range(rng.randrange(1, 11)):
            width = rng.randint(1, min(4, n))
            normals = [rng.randrange(1 << n) for _ in range(width)]
            costs = [rng.randint(-5, 7) for _ in range(1 << width)]
            local.append((normals, costs))
        spectrum = expand(n, local)
        direct = [sum(c[eval_local(x, ns)] for ns, c in local) for x in range(1 << n)]
        assert transform(spectrum) == [value << n for value in direct]
        count += len(direct)
    print("positive reweighting, all 16 signed-triple gadget inputs,", count, "exact objective comparisons")


if __name__ == '__main__':
    checks()
