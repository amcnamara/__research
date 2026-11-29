"""Exact controls for pinching, global phase choices and the two printed closing rows."""

from fractions import Fraction as F
from itertools import product
from math import comb
from random import Random

from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score


def closing_controls():
    cases = 0
    for decorated in (False, True):
        anchor, _, blocks = print_native([(1, -2, 3), (-3, 1, 2)], decorated)
        for block in blocks:
            selected = (block[-3], block[-1])
            end = abs(selected[0][1])
            pad = abs(selected[0][2])
            for a, x, z in product(range(2), repeat=3):
                bits = {anchor: a, end: x, pad: z}
                assert literal_score(selected, bits) == a * x
                cases += 1
    return cases


def parity_pipeline():
    checked = histories = 0
    for k in range(1, 5):
        count = 1 << (2 * k)
        masks = [3 << (2 * i) for i in range(k)]
        amplitudes = [[1] * count for _ in range(2)]
        for j in range(k + 1):
            previous = (1 << (2 * (j - 1))) if j else 0
            following = masks[j] if j < k else 0
            branch = amplitudes[1]
            amplitudes[1] = [(-1) ** ((x & following).bit_count())
                             * branch[x ^ previous] for x in range(count)]
            if j < k:
                lo, hi = amplitudes
                amplitudes = [[a + b for a, b in zip(lo, hi)], [a - b for a, b in zip(lo, hi)]]
        accepted = [x for x in range(count) if all((x & m).bit_count() % 2 == 0 for m in masks)]
        wish = set(accepted)
        for branch in amplitudes:
            for x, amplitude in enumerate(branch):
                assert amplitude == (2 ** k if x in wish else 0)
                checked += 1
        for h in product(range(2), repeat=k + 1):
            branch = [1] * count
            for j, bit in enumerate(h):
                if bit:
                    previous = (1 << (2 * (j - 1))) if j else 0
                    following = masks[j] if j < k else 0
                    branch = [(-1) ** ((x & following).bit_count()) * branch[x ^ previous]
                              for x in range(count)]
            assert sum(branch[x] ** 2 for x in accepted) * 2 ** k == sum(v * v for v in branch)
            histories += 1
    return checked, histories


def rational_histories():
    rng = Random(14929)
    tests = 0
    for p in range(1, 6):
        for trial in range(5):
            size = 8
            initial = [F(rng.randrange(-3, 4)) for _ in range(size)]
            if not any(initial):
                initial[0] = 1
            hub = [F(3, 5), F(4, 5)]
            rotations = [(F(5, 13), F(12, 13)), (F(7, 25), F(24, 25))]
            mixed = [[w * x for x in initial] for w in hub]
            pinned = [(a, hub[a] ** 2, initial) for a in range(2)]
            for j in range(p):
                signs = [[rng.choice((-1, 1)) for _ in range(size)] for _ in range(2)]
                perms = [rng.sample(range(size), size) for _ in range(2)]

                def private(vec, a):
                    return [s * vec[y] for s, y in zip(signs[a], perms[a])]

                mixed = [private(vec, a) for a, vec in enumerate(mixed)]
                pinned = [(a, weight, private(vec, a)) for a, weight, vec in pinned]
                if j + 1 < p:
                    c, s = rotations[(j + trial) % 2]
                    lo, hi = mixed
                    mixed = [[c * x - s * y for x, y in zip(lo, hi)],
                             [s * x + c * y for x, y in zip(lo, hi)]]
                    pinned = [(b, w * (c * c if a == b else s * s), vec)
                              for a, w, vec in pinned for b in range(2)]
            for probe in [[int(i == j) for i in range(size)] for j in range(size)] + [
                    [rng.randrange(-2, 3) for _ in range(size)] for _ in range(4)]:
                def square(vec):
                    return sum(a * b for a, b in zip(probe, vec)) ** 2
                coherent = sum(map(square, mixed))
                broken = sum(w * square(vec) for _, w, vec in pinned)
                assert coherent <= 2 ** (p - 1) * broken
                if p == 1:
                    assert coherent == broken
                tests += 1
            assert sum(w for _, w, _ in pinned) == 1
    return tests


def times(x, y):
    a, b = x
    c, d = y
    return a * c - b * d, a * d + b * c


def powers(z):
    out = [(1, 0)]
    for _ in range(3):
        out.append(times(out[-1], z))
    return out


def fourier_controls():
    rng = Random(168223)
    roots = [(1, 0), (0, 1), (-1, 0), (0, -1)]
    unit = roots + [(F(3, 5), F(4, 5)), (F(5, 13), -F(12, 13))]
    entries = list(product(range(4), repeat=2))
    tests = 0
    for trial in range(16):
        support = rng.sample(entries, trial + 1)
        coefficients = {v: (rng.randrange(-4, 5), rng.randrange(-4, 5)) for v in support}
        energy = sum(a*a + b*b for a, b in coefficients.values())
        grid = 0
        for x, y in product(unit, repeat=2):
            powers_x, powers_y = powers(x), powers(y)
            terms = [times(c, times(powers_x[i], powers_y[j]))
                     for (i, j), c in coefficients.items()]
            value = sum(a for a, _ in terms) ** 2 + sum(b for _, b in terms) ** 2
            if x in roots and y in roots:
                grid += value
            assert value <= len(support) * energy
            tests += 1
        assert grid == 16 * energy
        sharp_grid = 0
        for x, y in product(roots, repeat=2):
            xs, ys = powers(x), powers(y)
            terms = [times(xs[i], ys[j]) for i, j in support]
            sharp_grid += sum(a for a, _ in terms) ** 2 + sum(b for _, b in terms) ** 2
        assert 16 * len(support) ** 2 == len(support) * sharp_grid
    return tests


def chebyshev_controls():
    polys = [[1], [0, 1]]
    for _ in range(6):
        nxt = [0] + [2 * x for x in polys[-1]]
        for i, c in enumerate(polys[-2]):
            nxt[i] -= c
        polys.append(nxt)

    def moment(k):
        return F(0) if k % 2 else F(comb(k, k // 2), 2 ** k)

    for i, a in enumerate(polys):
        for j, b in enumerate(polys):
            value = sum(x * y * moment(u + v)
                        for u, x in enumerate(a) for v, y in enumerate(b))
            assert value == (F(1, 1 + (i > 0)) if i == j else 0)
    tests = 0
    rng = Random(1469)
    for m, degree in product((1, 2, 3), range(1, 6)):
        indices = [v for v in product(range(degree + 1), repeat=m) if sum(v) <= degree]
        assert len(indices) == comb(degree + m, m)
        coefficients = [rng.randrange(-6, 7) for _ in indices]
        mean = sum(F(c * c, 2 ** sum(i > 0 for i in v)) for c, v in zip(coefficients, indices))
        for x in product((F(-1), F(1, 3), F(1)), repeat=m):
            result = 0
            for c, v in zip(coefficients, indices):
                term = c
                for t, k in zip(x, v):
                    term *= sum(b * t ** j for j, b in enumerate(polys[k]))
                result += term
            assert result ** 2 <= 2 ** m * len(indices) * mean
            tests += 1
    return len(polys) ** 2, tests


if __name__ == "__main__":
    print("Actual native closing truth values", closing_controls())
    print("Coherent parity amplitudes and dephased histories", parity_pipeline())
    print("Positive-operator probes through rational controlled circuits", rational_histories())
    print("Fourier probabilities and continuous controls", fourier_controls())
    print("Chebyshev inner products and finite-action polynomial values", chebyshev_controls())
