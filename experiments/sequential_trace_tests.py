"""Exact trace and outcome-cylinder checks for ordered Lüders measurements."""

from fractions import Fraction
from itertools import product


IDENTITY = (1, 0, 0, 1)
X = (0, 1, 1, 0)
Z = (1, 0, 0, -1)
TILTED = tuple(Fraction(x, 5) for x in (3, 4, 4, -3))


def multiply(a, b):
    return tuple(sum(a[2*i+k] * b[2*k+j] for k in range(2))
                 for i, j in product(range(2), repeat=2))


def tau(a):
    return Fraction(a[0] + a[3], 2)


def check_reflections():
    operators = (IDENTITY, X, Z, TILTED)
    nonzero = 0
    for a, b in product(operators, repeat=2):
        assert multiply(a, a) == IDENTITY
        ab, ba = multiply(a, b), multiply(b, a)
        norm_squared = Fraction(sum((u-v)**2 for u, v in zip(ab, ba)), 2)
        assert norm_squared == 2 - 2 * tau(multiply(ab, ab))
        assert tau(ab) == Fraction(sum(x*y for x, y in zip(a, b)), 2)
        nonzero += norm_squared > 0
    assert nonzero == 6
    return len(operators)**2


def direct_probabilities(sequence):
    states = {(): IDENTITY}  # Normalized trace incorporates the initial factor 1/2.
    for a in sequence:
        branches = {}
        for outcome in (-1, 1):
            projector = tuple(Fraction(x + outcome*y, 2) for x, y in zip(IDENTITY, a))
            for prefix, state in states.items():
                branches[(*prefix, outcome)] = multiply(multiply(projector, state), projector)
        states = branches
    probabilities = {word: tau(state) for word, state in states.items()}
    assert sum(probabilities.values()) == 1 and min(probabilities.values()) >= 0
    return probabilities


def check_sequence(sequence):
    probabilities = direct_probabilities(sequence)
    masks = list(product((0, 1), repeat=len(sequence)))
    # For left and right coin masks l,r, the random term is tau(U_l U_r^T).
    products = {}
    for mask in masks:
        word = IDENTITY
        for bit, a in zip(mask, sequence):
            if bit:
                word = multiply(a, word)
        products[mask] = word
    traces = {(left, right): Fraction(sum(x*y for x, y in zip(a, b)), 2)
              for left, a in products.items() for right, b in products.items()}
    assert all(abs(value) <= 1 for value in traces.values())

    cylinders = 0
    for observed in product((-1, 0, 1), repeat=len(sequence)):
        # Zero ignores the outcome and shares its one unitary-conjugation coin.
        direct = sum(mass for word, mass in probabilities.items()
                     if all(s == 0 or s == x for s, x in zip(observed, word)))
        weighted = total = 0
        for (left, right), value in traces.items():
            if any(s == 0 and a != b for s, a, b in zip(observed, left, right)):
                continue
            phase = (-1)**sum(a != b and s == -1 for s, a, b in zip(observed, left, right))
            weighted += phase * value
            total += 1
        specified = sum(s != 0 for s in observed)
        assert total == 4**specified * 2**(len(sequence)-specified)
        assert direct == weighted / total
        cylinders += 1
    for i in range(len(sequence)-1):
        j = i+1
        assert sum(m * word[i] * word[j] for word, m in probabilities.items()) == tau(
            multiply(sequence[i], sequence[j]))
    return cylinders


if __name__ == "__main__":
    pairs = check_reflections()
    count = sum(check_sequence(sequence) for sequence in ((Z, TILTED, X, Z), (Z, Z, X, IDENTITY)))
    print(f"{pairs} two- and four-reflection trace identities and {count} exact cylinder means passed")
