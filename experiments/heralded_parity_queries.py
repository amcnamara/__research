"""Exact Fourier and physical private-site controls for a read-only quantum filter."""

from itertools import product
from math import comb
from random import Random

from dense_affine_conditioning import parity


def walsh(values):
    a = list(values)
    width = 1
    while width < len(a):
        for j in range(0, len(a), 2 * width):
            for i in range(j, j + width):
                x, y = a[i], a[i + width]
                a[i], a[i + width] = x + y, x - y
        width *= 2
    return a


def volume(length, radius):
    return sum(comb(length, j) for j in range(min(radius, length) + 1))


def normsq(z):
    # All complex components in these controls are integer and exactly representable.
    return int(z.real)**2 + int(z.imag)**2


def actual_swap_boundaries():
    controls = 0
    for a, b in product(range(2), repeat=2):
        c = 1 ^ a ^ b
        boundaries = ((a,b,c), (b,c,a), (a,c,b))
        seed = []
        for x, y, z in boundaries:
            seed.append(((1-x)*(1-z), (1-x)*(1-y), (1-y)*(1-z)))
        for switches in range(8):
            proper = []
            minimum = 0
            for j, (bs, boundary) in enumerate(zip(seed, boundaries)):
                v = tuple(bit ^ (switches >> j & 1) for bit in bs)
                p, q, r = v
                x, y, z = boundary
                raw = (x+p+q, y+q+r, z+r+p)
                assert all(i % 2 for i in raw)
                proper.append(all(i == 1 for i in raw))
                # Relax the exterior completely, and optimize even the three
                # boundary bits independently when deciding the private repair.
                feasible = [(p0, q0, r0) for p0, q0, r0 in product(range(2), repeat=3)
                            if p0+q0 <= 1 and q0+r0 <= 1 and r0+p0 <= 1]
                minimum += min(sum(l != h for l,h in zip(v, target)) for target in feasible)
            assert all(proper) == (switches == 0)
            assert minimum >= switches.bit_count()
            controls += 1
    return controls


def filtered_queries():
    rng = Random(812923)
    length = 5
    width = 8
    circuits = events = 0
    for depth in range(length + 1):
        vol = volume(length, depth)
        for _ in range(7):
            # Each queried site is a known phase, or a private switch with an offset.
            steps = []
            for _ in range(depth):
                sources = [rng.randrange(length + 1) for _ in range(width)]
                offsets = [rng.randrange(2) for _ in sources]
                phases = [rng.choice((1, -1, 1j, -1j)) for _ in sources]
                perm = rng.sample(range(width), width)
                steps.append((sources, offsets, phases, perm))
            columns = [[] for _ in range(width)]
            for word in range(1 << length):
                vector = [1] * width
                for sources, offsets, phases, perm in steps:
                    after = [v * phase * (-1)**((word >> src & 1) ^ bit)
                             for v, src, bit, phase in zip(vector, sources, offsets, phases)]
                    mixed = walsh(after)
                    vector = [mixed[j] for j in perm]
                for track, value in zip(columns, vector):
                    track.append(value)
            for col in columns:
                coefficients = walsh(col)
                assert all(c == 0 or m.bit_count() <= depth for m, c in enumerate(coefficients))
            for selected in ((0,), (2, 4), (1, 3, 5, 6)):
                weights = [sum(normsq(columns[j][w]) for j in selected) for w in range(1 << length)]
                total = sum(weights)
                assert sum(q*q for q in weights) * len(weights) <= 9**depth * total**2
                for radius in range(length + 1):
                    good = sum(v for w, v in enumerate(weights) if w.bit_count() <= radius)
                    assert good * (1 << length) <= vol * volume(length, radius) * total
                    events += 1
            circuits += 1
    return circuits, events


def sharp_controls():
    checks = 0
    for length in range(1, 9):
        for t in range(length + 1):
            spectrum = [int(s.bit_count() <= t) for s in range(1 << length)]
            amplitude = walsh(spectrum)
            mass = sum(a*a for a in amplitude)
            assert (1 << length) * amplitude[0]**2 == volume(length,t) * mass
            checks += 1
    return checks


if __name__ == '__main__':
    print('Physical crossover words:', actual_swap_boundaries())
    print('Quantum circuits and repaired posterior inequalities:', filtered_queries())
    print('Sharp fixed-exterior Hamming-ball masses:', sharp_controls())
