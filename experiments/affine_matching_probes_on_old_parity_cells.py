"""Evaluate raw and row-error observables using the four points of an old XOR cell."""

from collections import Counter
from fractions import Fraction
from itertools import product

from robust_matching_repairs_on_four_row_lifts import RobustMatchingLift


def affine_probe(scope, table, parity_bit):
    """Return four times the real affine bit function on the specified parity cell.

    scope contains three distinct one-bit masks for old sign characters. Table
    bit j is the observable on the old assignment with local bit pattern j.
    """
    character = (0, *scope)
    cell = [x for x in range(8) if x.bit_count() % 2 == parity_bit]
    coefficients = {}
    for m, old_mask in enumerate(character):
        weight = sum(((table >> x) & 1) * (1 if m == 0 else 1-2*((x >> (m-1)) & 1))
                     for x in cell)
        if weight:
            coefficients[old_mask] = weight
    return coefficients


def probe_product_moment(probes, old_moment):
    """Evaluate a product of affine probes from an old sign moment oracle."""
    terms = {0: 1}
    for probe in probes:
        result = Counter()
        for left, a in terms.items():
            for right, b in probe.items():
                result[left ^ right] += a*b
        terms = {m: c for m, c in result.items() if c}
    numerator = sum(c * old_moment(m) for m, c in terms.items())
    return Fraction(numerator, 4**len(probes))


def check_clause(clause):
    lift = RobustMatchingLift([clause], hub_side=17)
    n = 2*lift.fibers
    encodings = [lift.encode({i+1: (x >> i) & 1 for i in range(3)}).to_bytes((n+7)//8, "little")
                 for x in range(8)]
    raw = [sum(((word[i//8] >> (i%8)) & 1) << x for x, word in enumerate(encodings))
           for i in range(n)]
    flags = []
    for row in lift.signed_rows():
        a, b, c = [raw[abs(lit)-1] for lit in row]
        rhs = 1 ^ (sum(lit < 0 for lit in row) % 2)
        flags.append(a ^ b ^ c ^ (255 * rhs))
    parity_bit = 1 ^ (sum(lit < 0 for lit in clause) % 2)
    cell = [x for x in range(8) if x.bit_count() % 2 == parity_bit]
    masks = sorted(set(raw + flags))
    probes = {t: affine_probe((1, 2, 4), t, parity_bit) for t in masks}
    for x in cell:
        for table, form in probes.items():
            value = sum(c * (-1)**((m & x).bit_count()) for m, c in form.items())
            assert value == 4 * ((table >> x) & 1)
    # Use nonsymmetric mass on the four points so sign errors in off-diagonal
    # moments survive. Include repeated raw/flag coordinates in every product.
    weights = (2, 3, 5, 7)
    old = {m: Fraction(sum(w * (-1)**((x & m).bit_count()) for x, w in zip(cell, weights)),
                       sum(weights)) for m in range(8)}
    count = 0
    for t, u in product(masks, repeat=2):
        got = probe_product_moment([probes[t], probes[u], probes[t]], old.__getitem__)
        target = Fraction(sum(w * ((t & u) >> x & 1) for x, w in zip(cell, weights)), sum(weights))
        assert got == target
        count += 1
    return len(raw), len(flags), len(masks)*4, count


if __name__ == "__main__":
    runs = [check_clause(tuple(sign*i for i, sign in enumerate(signs, 1)))
            for signs in product((-1, 1), repeat=3)]
    print("raw tables, signed row flags, local affine values, third moments",
          *(sum(column) for column in zip(*runs)))
