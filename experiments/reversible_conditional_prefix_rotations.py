"""Whole-register tests of logical gates synthesized from raw prefix loaders."""

import cmath
import math
from fractions import Fraction
from itertools import permutations

from two_block_raw_spin_search import physical_pair


def rotation_pairs(weights, site, controls):
    """Partition raw basis words into rotations controlled by their given bits."""
    mask = sum(1 << bit for bit in controls)
    mass = {}
    for word, weight in enumerate(weights):
        key = word & mask
        sums = mass.setdefault(key, [0, 0])
        sums[(word >> site) & 1] += weight
    pairs = []
    for zero in range(len(weights)):
        if zero & (1 << site):
            continue
        low, high = mass[zero & mask]
        probability = float(Fraction(high, low + high))
        pairs.append((zero, zero | (1 << site), probability))
    return pairs


def apply_rotation(vector, pairs, inverse=False):
    for i, j, p in pairs:
        cosine = math.sqrt(1 - p)
        sine = (-1 if inverse else 1) * math.sqrt(p)
        x, y = vector[i], vector[j]
        vector[i], vector[j] = cosine * x - sine * y, sine * x + cosine * y


def apply_phase(vector, pairs, angles):
    for (i, j, _), angle in zip(pairs, angles):
        phase = cmath.exp(1j * angle)
        vector[i] *= phase
        vector[j] *= phase.conjugate()


def test_loader(weights, order):
    n = (len(weights) - 1).bit_length()
    exterior = [bit for bit in range(n) if bit not in order]
    controls = exterior[:]
    rotations = []
    for site in order:
        rotations.append(rotation_pairs(weights, site, controls))
        controls.append(site)

    first = rotations[0]
    epsilon = min(min(p, 1 - p) for _, _, p in first)
    h = math.ceil(1 / math.sqrt(epsilon * (1 - epsilon)))
    beta = math.pi / (4 * h)
    after, middle, before = [], [], []
    for _, _, p in first:
        sine = math.sin(beta) / (2 * math.sqrt(p * (1 - p)))
        assert 0 < sine <= 0.5
        phi = math.asin(sine)
        alpha = cmath.phase(math.cos(phi) + 1j * (1 - 2 * p) * sine)
        after.append((-alpha - math.pi / 2) / 2)
        middle.append(phi)
        before.append((-alpha + math.pi / 2) / 2)

    bit = 1 << order[0]
    for word in range(len(weights)):
        vector = [0j] * len(weights)
        vector[word] = -1 if word & bit else 1
        for _ in range(h):
            apply_phase(vector, first, before)
            for pairs in rotations:
                apply_rotation(vector, pairs)
            apply_phase(vector, first, middle)
            for pairs in reversed(rotations):
                apply_rotation(vector, pairs, inverse=True)
            apply_phase(vector, first, after)
        wanted = [0j] * len(weights)
        wanted[word & ~bit] = 1 / math.sqrt(2)
        wanted[word | bit] = (-1 if word & bit else 1) / math.sqrt(2)
        assert math.sqrt(sum(abs(x - y) ** 2 for x, y in zip(vector, wanted))) < 3e-12
    return len(weights)


def main():
    single = sum(test_loader([256 - j, j], [0]) for j in range(1, 256))
    # Correlated positive tables make subsequent rotations depend on the
    # earlier target bit and on the frozen exterior. All columns are checked.
    weights = [1 + (17 * w + 11 * w.bit_count() + w * w) % 29 for w in range(32)]
    full = sum(test_loader(weights, order)
               for half in [(0, 3), (1, 2, 4)] for order in permutations(half))
    pi = physical_pair()
    physical = [pi[(w & 1, w >> 1)] for w in range(4)]
    ring = sum(test_loader(physical, [i]) for i in range(2))
    print(f"{single} one-bit columns at 255 mixing probabilities.")
    print(f"{full} five-bit columns across all eight orders and both frozen halves.")
    print(f"{ring} full columns from the integrated 341/342 physical pair.")
    print("Every synthesized Hadamard matched its signed amplitudes on the whole register.")


if __name__ == "__main__":
    main()
