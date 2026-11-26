"""Exact small cube checks and constructive dense-coupling elimination."""

from itertools import product
from math import prod
from random import Random


def parity(word):
    return word.bit_count() & 1


def combine(columns, mask):
    value = 0
    while mask:
        low = mask & -mask
        value ^= columns[low.bit_length() - 1]
        mask ^= low
    return value


def cube_counts(phase, h):
    """Numerator and denominator of the U^h norm to power 2^h."""
    nwords = len(phase)
    total = 0
    for directions in product(range(nwords), repeat=h):
        offsets = [combine(directions, y) for y in range(1 << h)]
        total += sum(prod(phase[x ^ shift] for shift in offsets) for x in range(nwords))
    return total, nwords ** (h + 1)


def small_cube_checks(rng):
    for h in (2, 3):
        size = 1 << h
        monomial = [1] * (size - 1) + [-1]
        # Independent random direction rows form an invertible matrix in this many ways.
        invertible = prod(size - (1 << j) for j in range(h))
        num, den = cube_counts(monomial, h)
        assert num * size**h == den * (size**h - 2 * invertible)
    phase = [(-1) ** (int((x & 3) == 3) ^ int((x & 12) == 12)) for x in range(16)]
    num, den = cube_counts(phase, 2)
    assert 16 * num == den
    tested = 0
    for h, n, repeats in ((2, 4, 8), (3, 3, 4)):
        size = 1 << n
        for _ in range(repeats):
            phase = [rng.choice((-1, 1)) for _ in range(size)]
            num, _ = cube_counts(phase, h)
            linear = rng.randrange(size)
            twisted = [v * (-1) ** parity(x & linear) for x, v in enumerate(phase)]
            assert cube_counts(twisted, h)[0] == num
            for constant in (0, 1):
                flat = phase[constant::2]
                rnum, _ = cube_counts(flat, h)
                # Normalizations cancel the factor 2^(h+1) at codimension one.
                assert rnum <= num
                delta = [1 if x % 2 == constant else 0 for x in range(size)]
                ind_num, ind_den = cube_counts(delta, h)
                assert ind_num * (1 << (h + 1)) == ind_den
                tested += 1
    return tested


def dot_product_rule(z, rank):
    segment = (1 << rank) - 1
    a, b, c, e = (z >> (s * rank) & segment for s in range(4))
    return parity(a & b) | (parity(c & e) << 1)


def affine_section(f, perturbation, width, rng):
    """Return origin and columns for a right inverse of f + perturbation."""
    for trial in range(1, 10001):
        a, u, v = (rng.getrandbits(width) for _ in range(3))
        words = [a, a ^ u, a ^ v, a ^ u ^ v]
        values = [
            f(z) ^ parity(z & perturbation[0]) ^ (parity(z & perturbation[1]) << 1)
            for z in words
        ]
        if len(set(values)) != 4:
            continue
        inverse = [words[values.index(label)] for label in range(4)]
        assert inverse[3] == inverse[0] ^ inverse[1] ^ inverse[2]
        return inverse[0], (inverse[0] ^ inverse[1], inverse[0] ^ inverse[2]), trial
    raise AssertionError("unexpected affine section sampling failure")


def solve_coupling(functions, original_rows, width, rng):
    count = len(functions)
    total_width = count * width
    constant = 1 << total_width
    rows = original_rows.copy()
    back_substitutions = []
    trials = 0
    for i, f in enumerate(functions):
        shift = width * i
        mask = ((1 << width) - 1) << shift
        current = rows[2*i:2*i+2]
        self_rows = [(row & mask) >> shift for row in current]
        rhs = [row & ~mask for row in current]
        a, columns, used = affine_section(f, self_rows, width, rng)
        trials += used
        expressions = [constant if a >> j & 1 else 0 for j in range(width)]
        for j in range(width):
            for column, line in zip(columns, rhs):
                if column >> j & 1:
                    expressions[j] ^= line
        for k in range(2*i+2, len(rows)):
            old = rows[k]
            rows[k] = (old & ~mask) ^ combine(expressions, (old & mask) >> shift)
        back_substitutions.append(expressions)
    word = constant
    for i in reversed(range(count)):
        local = sum(parity(expression & word) << j
                    for j, expression in enumerate(back_substitutions[i]))
        word |= local << (width * i)
    for i, f in enumerate(functions):
        local = (word >> (i * width)) & ((1 << width) - 1)
        target = sum(parity(line & word) << j
                     for j, line in enumerate(original_rows[2*i:2*i+2]))
        assert f(local) == target
    return word ^ constant, trials


def side_constraint_checks(rng):
    rank = 13  # norm 2^(-13/2), small enough even at local pin rank two.
    width = 4 * rank - 2
    trials = 0
    for count in (1, 2, 4, 7, 11):
        # Parametrize a coset of two pin forms per site as a graph on the free bits.
        pins = [[rng.getrandbits(width) for _ in range(2)] for _ in range(count)]
        offsets = [rng.randrange(4) for _ in range(count)]
        def lift(i, u):
            return u | ((offsets[i] ^ parity(u & pins[i][0]) ^
                         (parity(u & pins[i][1]) << 1)) << width)
        functions = [lambda u, i=i: dot_product_rule(lift(i, u), rank) for i in range(count)]
        rows = [rng.getrandbits(width * count + 1) for _ in range(2 * count)]
        solution, used = solve_coupling(functions, rows, width, rng)
        trials += used
        pin_word = 0
        for i in range(count):
            u = (solution >> (width * i)) & ((1 << width) - 1)
            z = lift(i, u)
            local = (z >> width) ^ parity(u & pins[i][0]) ^ (parity(u & pins[i][1]) << 1)
            pin_word |= local << (2 * i)
        target_pins = sum(value << (2*i) for i, value in enumerate(offsets))
        assert pin_word == target_pins
        for _ in range(4 * count):
            mixture = rng.getrandbits(2 * count)
            assert parity(mixture & pin_word) == parity(mixture & target_pins)
    return trials


if __name__ == "__main__":
    rng = Random(891045)
    print("restricted phase norm tests", small_cube_checks(rng))
    print("dense coupled systems at 1,2,4,7,11 sites; sampled cubes", side_constraint_checks(rng))
