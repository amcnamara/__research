"""Boolean row-space implications of affine probe refutations, and field bias."""

from fractions import Fraction
from itertools import combinations, product


def basis(rows):
    out = {}
    for row in rows:
        while row:
            pivot = row.bit_length()-1
            if pivot not in out:
                out[pivot] = row
                break
            row ^= out[pivot]
    return out


def contains(pivots, row):
    while row and row.bit_length()-1 in pivots:
        row ^= pivots[row.bit_length()-1]
    return not row


def rowspace(equations, degree, monomials):
    return basis(f & monomial for f, fdeg in equations
                 for monomial, mdeg in monomials if fdeg+mdeg <= degree)


def deduction_controls():
    n = 4
    count = 1 << n
    cube = (1 << count)-1
    monomials = [(sum(1 << x for x in range(count) if x&mask == mask), mask.bit_count())
                 for mask in range(count)]
    parities = [(sum(1 << x for x in range(count) if ((x&mask).bit_count() % 2) ^ b), 1)
                for mask in (3, 5, 10, 15) for b in (0, 1)]
    pairs = list(combinations(parities, 2))
    checked = exclusions = 0
    for planted in range(count):
        # Original ternary corners have a common word, with varied signed patterns.
        constraints = [(sum(1 << x for x in range(count) if x&scope == pattern), 3)
                       for scope in (7, 11, 13, 14) for pattern in range(count)
                       if pattern & ~scope == 0 and pattern != (planted & scope)
                       and (pattern + scope + planted) % 3 != 0]
        for degree in (3, 4):
            spaces = {h: rowspace(constraints, degree+h, monomials) for h in (0, 1, 2)}
            for pins in [(p,) for p in parities] + pairs:
                indicator = cube
                for p, _ in pins:
                    indicator &= cube ^ p
                augmented = rowspace(constraints + list(pins), degree, monomials)
                refuted = contains(augmented, cube)
                assert not refuted or contains(spaces[len(pins)], indicator)
                assert not contains(spaces[0], indicator) or refuted
                if refuted:
                    assert not (indicator >> planted) & 1
                    exclusions += 1
                checked += 1
    return checked, exclusions


def field_mul(a, b):
    out = 0
    while b:
        if b & 1:
            out ^= a
        b >>= 1
        a <<= 1
        if a & 4:
            a ^= 7
    return out


def field_rows(d):
    for z, multiplier in product(range(4), (1, 2, 3)):
        power = multiplier
        mask = 0
        for i in range(d):
            for j in (0, 1):
                if field_mul(power, 1 << j) & 1:
                    mask |= 1 << (2*i+j)
            power = field_mul(power, z)
        yield mask


def layout_controls():
    count = 0
    for d in (2, 3):
        rows = list(field_rows(d))
        for width in (1, 2, 3):
            for generators in combinations(range(1, min(1 << (2*d), 20)), width):
                k = len(basis(generators))
                hits = sum(all((row&g).bit_count()%2 == 0 for g in generators) for row in rows)
                mass = Fraction(1, 1 << k)
                assert Fraction(hits, len(rows)) <= mass+(1-mass)*Fraction(d-2, 3)
                count += 1
    return count


if __name__ == "__main__":
    print("Pinned comparisons, refutations, fixed field directions:",
          *deduction_controls(), layout_controls())
