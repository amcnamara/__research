"""Direct shell enumeration and integer binomial checks for a thermal bath."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb


def shell_index(bonds, denominator):
    low, high = 0, bonds
    while low < high:
        mid = (low + high + 1) // 2
        if 2 * mid**denominator <= (bonds - mid)**denominator:
            low = mid
        else:
            high = mid - 1
    return low


def old_energy(word, orientation):
    anchor, left, right = word
    a = left ^ anchor
    b = right ^ anchor
    return (2 + 2 * orientation) * a + (2 - orientation) * b - a * b


def enumerate_joint_shells():
    bonds = 12
    target = shell_index(bonds, 1)
    checks = 0
    for orientation in range(2):
        counts = Counter()
        marginals = Counter()
        old_counts = Counter()
        old_means = Counter()
        grounds = []
        for word in product(range(2), repeat=3):
            energy = old_energy(word, orientation)
            for leaves in product(range(2), repeat=bonds):
                differences = [bit ^ word[i // 4] for i, bit in enumerate(leaves)]
                total = sum(differences) + energy
                counts[total] += 1
                old_counts[word, total] += 1
                old_means[total] += energy
                if not total:
                    grounds.append(word + leaves)
                for i, bit in enumerate(differences):
                    marginals[i, total] += bit
        assert len(grounds) == 2 and all(len(set(full)) == 1 for full in grounds)
        for level in (target, target + 1):
            for word in product(range(2), repeat=3):
                assert old_counts[word, level] == comb(bonds, level - old_energy(word, orientation))
            for i in range(bonds):
                assert bonds * marginals[i, level] == level * counts[level] - old_means[level]
                checks += 1
        assert counts[target] - marginals[0, target] == marginals[0, target + 1]
    return checks


def tilted_coefficients():
    cases = 0
    for denominator in (1, 2, 3, 8):
        bonds = 997
        mode = shell_index(bonds, denominator)
        assert 2 * mode**denominator <= (bonds - mode)**denominator
        assert 2 * (mode + 1)**denominator > (bonds - mode - 1)**denominator
        for target in (mode, mode + 1):
            origin = comb(bonds, target)
            ratio = Fraction(1)
            for energy in range(13):
                assert ratio == Fraction(comb(bonds, target - energy), origin)
                # Raising to D makes comparison to the ideal Gibbs odds rational.
                power = ratio**denominator * 2**energy
                assert Fraction(1, 2**denominator) <= power <= 2**denominator
                ratio *= Fraction(target - energy, bonds - target + energy + 1)
                cases += 1
    return cases


def reporter_shells():
    copies = 16
    bonds = copies * 64
    target = shell_index(bonds, 1)
    threshold = Fraction(1, 3) - Fraction(copies, bonds) * Fraction(19, 26)
    slopes = []
    for orientation in range(2):
        density = Counter({0: 1})
        for _ in range(copies):
            new = Counter()
            for old, count in density.items():
                for word in product(range(2), repeat=3):
                    new[old + old_energy(word, orientation)] += count
            density = new
        thermal_z = sum(Fraction(count, 2**e) for e, count in density.items())
        assert thermal_z == Fraction(13, 4)**copies
        counts, probabilities = [], []
        for level in (target, target + 1):
            weights = {e: count * comb(bonds, level - e) for e, count in density.items()}
            total = sum(weights.values())
            mean = Fraction(sum(e * weight for e, weight in weights.items()), total)
            probe = (level - mean) / bonds
            prob_from_edge = Fraction(sum(count * comb(bonds - 1, level - e - 1)
                                          for e, count in density.items()), total)
            assert probe == prob_from_edge
            assert (probe > threshold) == bool(orientation)
            counts.append(total)
            probabilities.append(probe)
        slope = Fraction(counts[1], counts[0])
        assert slope == (1 - probabilities[0]) / probabilities[1]
        assert (slope < (1 - threshold) / threshold) == bool(orientation)
        slopes.append(float(slope))
    return slopes


def recentered_temperatures():
    copies = 48
    bonds = copies * 64
    mode = shell_index(bonds, 1)
    level = mode + copies * 19 // 26
    ratios = []
    for active in range(2):
        states = [old_energy(word, active) for word in product(range(2), repeat=3)]
        histogram = Counter({0: 1})
        for _ in range(copies):
            expanded = Counter()
            for old, count in histogram.items():
                for energy in states:
                    expanded[old + energy] += count
            histogram = expanded
        counts = []
        for j in (level, level + 1):
            weights = {energy: count * comb(bonds, j - energy) for energy, count in histogram.items()}
            size = sum(weights.values())
            total_old_energy = sum(energy * mass for energy, mass in weights.items())
            bond_bias = Fraction(j * size - total_old_energy, bonds * size)
            assert (bond_bias > Fraction(1, 3)) == bool(active)
            counts.append(size)
        ratio = Fraction(counts[1], counts[0])
        assert (ratio < 2) == bool(active)
        ratios.append(float(ratio))
        for odds in (Fraction(4999, 10000), Fraction(1, 2), Fraction(5001, 10000)):
            weights = [odds**energy for energy in states]
            mean_old = copies * sum(e * w for e, w in zip(states, weights)) / sum(weights)
            mean_bath = bonds * odds / (1 + odds)
            assert (mean_old + mean_bath < level) == bool(active)
    return ratios


if __name__ == "__main__":
    print("Enumerated joint spin words and verified individual bond identities:",
          2 * 2**15, enumerate_joint_shells())
    print("Exact rational Gibbs-factor checks at four energy denominators:", tilted_coefficients())
    print("Adjacent shell count ratios on opposite 16-reporter spectra:", reporter_shells())
    print("Recentered coefficient ratios straddling calibration two:", recentered_temperatures())
