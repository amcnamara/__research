"""Exact finite controls for scoring a specified atom of a two-bin menu."""

from fractions import Fraction as F
from itertools import product
from math import isqrt, prod

from check_affine_physical_xor_path import literal_weight
from check_fractional_matching_orientations import physical_fixture
from fractional_matching_orientations import PhysicalTiltedMatching


def guarded_bin(variables, clauses):
    """Use variable 1 as the flag, then the input, helpers and padding."""
    core_size = 1 + variables + len(clauses)
    width = 3 * core_size + 24
    formula = []
    for index, clause in enumerate(clauses):
        assert len(clause) == 3 and all(1 <= abs(lit) <= variables for lit in clause)
        a, b, c = (lit + (1 if lit > 0 else -1) for lit in clause)
        helper = 2 + variables + index
        formula.extend([(-1, a, helper), (-helper, b, c)])
    # Repeating the second literal prints the implication as a ternary row.
    formula.extend((1, -bit, -bit) for bit in range(2, width + 1))
    return core_size, width, formula


def satisfies(word, formula):
    return all(any(((word >> (abs(lit) - 1)) & 1) == (lit > 0) for lit in row)
               for row in formula)


def check_formula(variables, clauses):
    core_size, width, formula = guarded_bin(variables, clauses)
    padding = width - core_size
    padding_tests = [0, 1, 1 << (padding - 1), (1 << padding) - 1]
    extensions = []
    projected = set()
    evaluations = 0
    for core in range(1 << core_size):
        flag = core & 1
        source_word = (core >> 1) % (1 << variables)
        good = bool(flag)
        if flag:
            # Evaluate each original clause with its own supplied helper.
            for j, (a, b, c) in enumerate(clauses):
                helper = (core >> (1 + variables + j)) & 1
                good &= (satisfies(source_word, [(a,)]) or helper)
                good &= (not helper or satisfies(source_word, [(b, c)]))
            if good:
                extensions.append(core)
                projected.add(source_word)
        for pad in padding_tests:
            word = core | (pad << core_size)
            expected = good if flag else word == 0
            assert satisfies(word, formula) == expected
            evaluations += 1
    for i in range(1, width):
        assert not satisfies(1 << i, formula)
        evaluations += 1
    assert projected == {w for w in range(1 << variables) if satisfies(w, clauses)}
    return core_size, width, extensions, evaluations


def product_mass(word, biases):
    return prod(p if (word >> i) & 1 else 1 - p for i, p in enumerate(biases))


def mixture(width, case):
    biases = [F(1, 3), F(2, 5), F(1, 2), F(7, 12), F(2, 3)]
    weights = ((F(2, 5), F(3, 5)), (F(1, 4), F(1, 3), F(5, 12)),
               (F(5, 8), F(3, 8)))[case]
    return [(weight, [biases[((1 + j) * i + j + 2 * case) % len(biases)]
                      for i in range(width)]) for j, weight in enumerate(weights)]


def sqrt_bounds(x):
    scale = 1 << 168
    floor = isqrt((x.numerator * scale**2) // x.denominator)
    return F(floor, scale), F(floor + 1, scale)


def z_bounds(x):
    a, b = sqrt_bounds(x)
    c, d = sqrt_bounds(1 - x)
    return x * a + (1 - x) * c, x * b + (1 - x) * d


def check_scores(core_size, width, extensions, case):
    law = mixture(width, case)
    assert sum(weight for weight, _ in law) == 1
    sentinel = sum(weight * product_mass(0, biases) for weight, biases in law)
    # Every flag-one core permits all padding strings, including zero padding.
    mass = sentinel + sum(weight * sum(product_mass(core, biases[:core_size])
                                       for core in extensions) for weight, biases in law)
    assert 0 < sentinel <= mass < 1 and sentinel <= F(2, 3)**width
    old_lo, old_hi = z_bounds(sentinel)
    new_lo, new_hi = z_bounds(mass)
    root_lo, root_hi = sqrt_bounds(sentinel / mass)
    # Ratio of the guarded menu's score to the singleton menu's score.
    lo, hi = root_lo * old_lo / new_hi, root_hi * old_hi / new_lo
    if extensions:
        assert mass >= F(1, 3)**core_size and 2 * 64**2 * sentinel < mass
        assert 64 * hi < 1 and 4 * hi < F(1, 16) < F(1, 8)
    else:
        assert mass == sentinel and lo <= 1 <= hi
        assert F(1, 4) > F(1, 8)  # smallest ratio of two factor-two estimates
    return int(bool(extensions))


def check_physical_completion():
    body, rows = physical_fixture()
    pairs = (((0, 1), (2, 3)), ((1, 2), (3, 4)))
    target = PhysicalTiltedMatching(body, pairs, copies=2)
    stage = target.individual(0, 0)
    bits = {abs(lit): 0 for row in rows for lit in row}
    for parent, value in body.stage.pins.items():
        bits[body.parent_ids[parent]] = value
    for first, second in target.matched.blocks:
        bits[body.work_ids[second[0]][0]] = 1
        assert sum(bits[body.work_ids[g][0]] for g in first) == 0
        assert sum(bits[body.work_ids[g][0]] for g in second) == 1
    work = tuple(tuple(bits[v] for v in names) for names in body.work_ids)
    assert stage.allowed(work)
    sites = (stage.base.spacer + 1) * len(rows)
    weight = literal_weight(rows, stage.base, bits, (0,) * sites)
    assert weight == 341 * 342**(sites - 1)
    return len(rows), sites, weight.bit_length()


if __name__ == "__main__":
    cubes = list(product((1, -1), (2, -2), (3, -3)))
    examples = [(1, [(1, 1, 1)]), (1, [(1, 1, 1), (-1, -1, -1)]),
                (3, [(1, 2, 3), (-1, 2, 3)]), (3, cubes[:-1]), (3, cubes)]
    yes = no = evaluations = 0
    for variables, clauses in examples:
        core_size, width, extensions, checks = check_formula(variables, clauses)
        evaluations += checks
        for case in range(3):
            if check_scores(core_size, width, extensions, case):
                yes += 1
            else:
                no += 1
    print("Literal guarded 3-CNF evaluations:", evaluations)
    print("Certified factor-two score decisions (YES, NO):", (yes, no))
    print("Common atom (private rows, ternary sites, weight bits):", check_physical_completion())
