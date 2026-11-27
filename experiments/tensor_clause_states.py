"""Exact controls for the two-copy phase moment and conditional total variation."""
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from math import prod


def phase_pairings(t):
    labels = tuple(product(range(2), repeat=t))
    pairs = tuple(combinations(range(t), 2))
    signatures = set()
    for left, right in combinations_with_replacement(labels, 2):
        linear = tuple(a + b for a, b in zip(left, right))
        quadratic = tuple((left[i] * left[j] + right[i] * right[j]) % 2 for i, j in pairs)
        signature = (linear, quadratic)
        assert signature not in signatures
        signatures.add(signature)
    return len(signatures)


def collision_average(t):
    # Integer Gaussian amplitudes divided by 10. All arithmetic on these small
    # integers is exact in binary64; bound |amplitude numerator| <= 8**t.
    rows = ((3, 4), (3, -4), (4, 3j), (4, -3j))
    assert sum(a.conjugate() * b for a, b in rows) == 0
    assert all(a * a.conjugate() + b * b.conjugate() == 25 for a, b in rows)
    labels = tuple(product(range(2), repeat=t))
    pairs = tuple(combinations(range(t), 2))
    outcomes = [tuple(prod(rows[x][l] for x, l in zip(site, label)) for label in labels)
                for site in product(range(4), repeat=t)]
    total, count = 0, 0
    for linear in product(range(4), repeat=t):
        for quadratic in product(range(2), repeat=len(pairs)):
            phases = []
            for label in labels:
                exponent = sum(a * bit for a, bit in zip(linear, label))
                exponent += 2 * sum(b * label[i] * label[j] for b, (i, j) in zip(quadratic, pairs))
                phases.append((1j) ** (exponent % 4))
            masses = []
            for values in outcomes:
                amp = sum(value * phase for value, phase in zip(values, phases))
                masses.append(int(amp.real) ** 2 + int(amp.imag) ** 2)
            assert sum(masses) == 100 ** t
            total += sum(m * m for m in masses)
            count += 1
    base = Fraction(4 * sum(3 ** 4 + 4 ** 4 for _ in rows), 10 ** 4)
    assert Fraction(4 ** t * total, count * 100 ** (2 * t)) == 2 - base ** t
    return count


def conditional_tables():
    count = 0
    for entries in product(range(4), repeat=6):
        mass = sum(entries)
        if not mass:
            continue
        column_mass = [entries[j] + entries[j + 3] for j in range(3)]
        # Expected conditional distance from the uniform bit uses denominator
        # 4*mass. Joint distance to uniform on six uses denominator 12*mass.
        conditional = sum(abs(2 * w - column_mass[i % 3]) for i, w in enumerate(entries))
        joint = sum(abs(6 * w - mass) for w in entries)
        assert 3 * conditional <= 2 * joint
        smallest = min(Fraction(abs(entries[j] - entries[j + 3]), 2 * size)
                       for j, size in enumerate(column_mass) if size)
        assert Fraction(joint, 12 * mass) >= smallest / (2 - smallest)
        count += 1
    return count


if __name__ == "__main__":
    print("Distinct unordered phase-pair signatures:", sum(phase_pairings(t) for t in range(1, 7)))
    print("Circuit seeds in exact collision averages:", sum(collision_average(t) for t in range(1, 4)))
    print("Conditional probability tables:", conditional_tables())
