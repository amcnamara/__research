"""Explicit signed complement multipliers for semantic subcube identities."""

from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import log
from random import Random


SIGNS = (-1, 1, 1)  # H = x + bar(x) - 1. Label 0 denotes a missing literal.


def terms_dict(terms, modulus):
    coeffs = defaultdict(int)
    for coeff, key in terms:
        coeffs[key] += coeff
    if modulus:
        coeffs = {key: c % modulus for key, c in coeffs.items()}
    return {key: c for key, c in coeffs.items() if c}


def complete(terms, n, modulus):
    """Return (coefficient, original variable index, monomial) for each H multiple."""
    emitted = []
    nodes = 0

    def visit(current, prefix):
        nonlocal nodes
        if not current:
            return
        nodes += 1
        j = len(prefix)
        if j == n:
            total = sum(c for c, _ in current)
            assert total % modulus == 0 if modulus else total == 0
            return
        groups = [[], [], []]
        for coeff, word in current:
            groups[word[j]].append((coeff, word))
        rare = min(range(3), key=lambda k: len(groups[k]))
        hr = SIGNS[rare]
        for coeff, word in groups[rare]:
            emitted.append((coeff * hr, j, prefix + (0,) + word[j+1:]))
        for k in range(3):
            if k != rare:
                propagated = [(coeff * -hr * SIGNS[k], word) for coeff, word in groups[rare]]
                visit(groups[k] + propagated, prefix + (k,))

    visit(terms, ())
    return emitted, nodes


def formal_replay(raw, emitted, modulus):
    # The two dual variables are independent formal indeterminates here. Every
    # correction avoids its own position, so all expanded words remain simple.
    actual = []
    for c, j, monomial in emitted:
        assert monomial[j] == 0
        for k, factor in enumerate(SIGNS):
            word = monomial[:j] + (k,) + monomial[j+1:]
            actual.append((c * factor, word))
    assert terms_dict(actual, modulus) == terms_dict(raw, modulus)


def null_sum_on_cube(terms, n, modulus):
    for bits in product(range(2), repeat=n):
        value = sum(c for c, word in terms if all(
            k == 0 or k == (1 if b else 2) for k, b in zip(word, bits)))
        if (value % modulus if modulus else value):
            return False
    return True


def run(terms, n, modulus, counts):
    assert null_sum_on_cube(terms, n, modulus)
    explicit, nodes = complete(terms, n, modulus)
    formal_replay(terms, explicit, modulus)
    s = len(terms)
    exponent = log(2) / log(1.5)
    assert len(explicit) <= s**exponent - s + 0.000001
    assert nodes <= (n + 1) * max(1, s*s)
    counts['identities'] += 1
    counts['emitted'] += len(explicit)
    counts['largest'] = max(counts['largest'], len(explicit))


def static_tests(rng):
    counts = defaultdict(int)
    universe = list(product(range(3), repeat=2))
    for chosen in range(1 << len(universe)):
        terms = [(1, word) for j, word in enumerate(universe) if chosen >> j & 1]
        if null_sum_on_cube(terms, 2, 2):
            run(terms, 2, 2, counts)
    for modulus in (2, 3, 5, None):
        for _ in range(55):
            n = rng.randrange(2, 8)
            terms = []
            for _ in range(rng.randrange(4, 24)):
                j = rng.randrange(n)
                word = tuple(rng.choice((0, 0, 1, 2)) for _ in range(n))
                a = (rng.randrange(1, modulus) if modulus else
                     Fraction(rng.choice((-7, -1, 2, 5)), rng.randrange(1, 9)))
                for k, factor in enumerate(SIGNS):
                    t = word[:j] + (k,) + word[j+1:]
                    terms.append((a*factor, t))
            reduced = [(c, w) for w, c in terms_dict(terms, modulus).items()]
            rng.shuffle(reduced)
            run(reduced, n, modulus, counts)
    # A genuine source odd refutation: odd vertex charge on a cycle.
    for n in range(3, 9):
        terms = [(1, (0,)*n)]
        for vertex in range(n):
            for left, right in product(range(2), repeat=2):
                if (left ^ right) != (vertex == 0):
                    word = [0]*n
                    word[(vertex-1) % n] = 1 if left else 2
                    word[vertex] = 1 if right else 2
                    terms.append((1, tuple(word)))
        run(terms, n, 2, counts)
    return dict(counts)


def f4_product(a, b):
    product_value = 0
    for _ in range(2):
        if b & 1:
            product_value ^= a
        b >>= 1
        a <<= 1
        if a & 4:
            a ^= 7
    return product_value


def field_local_checks():
    values = (1, 2, 3)
    inv = {x: next(y for y in values if f4_product(x, y) == 1) for x in values}

    def multiply(seq):
        result = 1
        for value in seq:
            result = f4_product(result, value)
        return result

    def indicator(a, x):
        ratio = f4_product(x, inv[a])
        return 1 ^ ratio ^ f4_product(ratio, ratio)

    checks = 0
    for arity, goals in ((2, (1,)), (3, values)):
        words = list(product(values, repeat=arity))
        for goal in goals:
            for a in words:
                violated = multiply(a) ^ goal
                if not violated:
                    continue
                for z in words:
                    hit = multiply(indicator(i, j) for i, j in zip(a, z))
                    coefficient = f4_product(hit, inv[violated])
                    discrepancy = multiply(z) ^ goal
                    assert f4_product(coefficient, discrepancy) == hit == int(a == z)
                    checks += 1
    return checks


if __name__ == "__main__":
    print("explicit characteristic-two, three, five and rational certificates",
          static_tests(Random(44127)))
    print("F4 point-indicator ideal probes", field_local_checks())
