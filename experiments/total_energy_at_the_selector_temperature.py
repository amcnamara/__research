"""Exhaustive rational checks for the two-spin energy reporter."""
from collections import defaultdict
from fractions import Fraction
from itertools import product

def gadget(selector, a, b):
    return (2 + 2 * selector) * a + (2 - selector) * b - a * b

def identity():
    for reference, selector, left, right in product((-1, 1), repeat=4):
        bits = [(1 - reference * sign) // 2 for sign in (selector, left, right)]
        energy = gadget(*bits)
        assert energy >= sum(bits[1:])
        four_energy = (8 - reference * selector - 5 * reference * left
                       - 2 * reference * right + 2 * selector * left
                       - selector * right - left * right)
        assert four_energy == 4 * energy
    for selector in (0, 1):
        values = [gadget(selector, a, b) for a, b in product((0, 1), repeat=2)]
        weights = [Fraction(1, 2**value) for value in values]
        assert sum(weights) == Fraction(13, 8)
        assert sum(v*w for v, w in zip(values, weights)) / sum(weights) == Fraction(11-3*selector, 13)

def finite_system():
    pairs = [(0, 1), (2, 3)]
    copies = 2
    for reverse in (0, 1):
        old_mass = {}
        new_mass = defaultdict(Fraction)
        new_energy_sum = Fraction()
        predicted_sum = Fraction()
        grounds = []
        for word in product((0, 1), repeat=4):
            base = 2 * sum(a != b for a, b in zip(word, word[1:])) - (word[0] != word[-1])
            assert base >= Fraction(1, 2) * min(sum(word), 4 - sum(word))
            old_mass[word] = Fraction(1, 2**base)
            conditional_mean = Fraction(base)
            for parent, ref in pairs:
                select = reverse ^ word[parent] ^ word[ref]
                conditional_mean += copies * Fraction(11-3*select, 13)
            predicted_sum += old_mass[word] * conditional_mean
            for leaves in product((0, 1), repeat=2*copies*len(pairs)):
                energy = base
                for j, (parent, ref) in enumerate(pairs):
                    select = reverse ^ word[parent] ^ word[ref]
                    for k in range(copies):
                        start = 2*(j*copies+k)
                        a, b = leaves[start:start+2]
                        energy += gadget(select, a ^ word[ref], b ^ word[ref])
                full = word + leaves
                assert energy >= Fraction(min(sum(full), len(full)-sum(full)), 2*(1+2*copies))
                if energy == 0:
                    grounds.append(full)
                weight = Fraction(1, 2**energy)
                new_mass[word] += weight
                new_energy_sum += weight * energy
        scale = Fraction(13, 8)**(len(pairs)*copies)
        assert all(new_mass[word] == scale*mass for word, mass in old_mass.items())
        assert new_energy_sum == predicted_sum * scale
        assert len(grounds) == 2 and all(len(set(word)) == 1 for word in grounds)

def bulk_tail():
    # Entries are integer weights on energy bins, each row sums to 13.
    kernels = [[(0, 8), (2, 4), (3, 1)], [(0, 8), (1, 4), (4, 1)]]
    total = 512
    d = Fraction(3, 13)
    threshold = Fraction(19, 52)
    tails = []
    for dominant in (0, 1):
        histogram = [1]
        for i in range(total):
            selector = dominant ^ (i < total // 16)
            new = [0] * (len(histogram) + 4)
            for energy, weight in kernels[selector]:
                for old, count in enumerate(histogram):
                    new[energy+old] += weight*count
            histogram = new
        assert sum(histogram) == 13**total
        # Worst permitted base offset on YES and worst site dilution on NO.
        base = total*d//16 if dominant else 0
        n = 2*total if dominant else 2*total + total*d//16
        error = sum(count for e, count in enumerate(histogram)
                    if (Fraction(e+base, n) >= threshold) == bool(dominant))
        probability = Fraction(error, sum(histogram))
        assert probability < Fraction(1, 16)
        tails.append(float(probability))
    return tails

if __name__ == '__main__':
    identity()
    finite_system()
    print('Both orientations passed 8192 full-word tests. Worst endpoint error probabilities on 512 reporters:', bulk_tail())
