"""Exact small controls for four-terminal planar source gluing."""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import isqrt, prod


CYCLE = (0b0011, 0b0110, 0b1100, 0b1001)
DIAGONALS_AND_QUARTET = (0b0101, 0b1010, 0b1111)
FACES = ((0, 1, 4, 3), (1, 2, 5, 4))


def character(mask, word):
    return (-1) ** ((mask & word).bit_count() % 2)


def fourier(table):
    return [
        Fraction(sum(value * character(mask, word) for word, value in enumerate(table)), len(table))
        for mask in range(len(table))
    ]


def wick_defect(h):
    return h[0] * h[15] - h[3] * h[12] + h[5] * h[10] - h[9] * h[6]


def restrict(word, sites):
    return sum(((word >> v) & 1) << i for i, v in enumerate(sites))


def lift(mask, sites):
    return sum(1 << v for i, v in enumerate(sites) if mask & (1 << i))


def sign_shifts():
    shifts = []
    for u, v in product(range(2), repeat=2):
        z = u & v
        shifts.append((z << 1) | (u << 2) | ((v ^ z) << 3))
    return shifts


def clique_tables():
    pairs = list(combinations(range(5), 2))
    finite, minimum = [], []
    for ports in range(16):
        costs = []
        for private in range(32):
            broken = sum(((private >> i) ^ (private >> j)) & 1 for i, j in pairs)
            costs.append(broken + ((private ^ ports) & 15).bit_count())
        # Each single NAE helper contributes 2 or 3/2 at eta=1/2.
        finite.append(sum(4 ** (14 - cost) * 3**cost for cost in costs))
        minimum.append(min(costs))
        assert min(costs) == min(ports.bit_count(), 4 - ports.bit_count())
    return finite, minimum


def gluing_pins(table):
    h = fourier(table)
    terms = defaultdict(Fraction)
    # After summing terminal spins, each surviving Fourier monomial is determined
    # by the symmetric difference of the two lifted port subsets.
    for left, right in product(range(16), repeat=2):
        terms[lift(left, FACES[0]) ^ lift(right, FACES[1])] += h[left] * h[right]
    graph = [(0, 1), (1, 2), (2, 5), (5, 4), (4, 3)]
    pairs = [(1 << i) | (1 << j) for i, j in graph]
    weights = [prod(table[restrict(word, face)] for face in FACES) for word in range(64)]
    checks = 0
    for length in range(6):
        for prefix in range(1 << length):
            evaluated = Fraction()
            for mask in range(1 << length):
                support = 0
                for i in range(length):
                    if mask & (1 << i):
                        support ^= pairs[i]
                evaluated += character(prefix, mask) * terms[support]
            evaluated *= Fraction(64, 1 << length)
            direct = sum(
                weight for word, weight in enumerate(weights)
                if all(character(pairs[i], word) == character(1 << i, prefix) for i in range(length))
            )
            assert evaluated == direct
            checks += 1
    return checks


def parity_minimum(tables):
    planar = defaultdict(Fraction)
    residual = defaultdict(Fraction)
    for face, table in zip(FACES, tables):
        h = fourier(table)
        for term in (0,) + CYCLE:
            planar[lift(term, face)] += h[term]
        for term in DIAGONALS_AND_QUARTET:
            residual[lift(term, face)] += h[term]
    residual = {a: b for a, b in residual.items() if b}
    generated = [0]
    basis = []
    for mask in residual:
        if mask not in generated:
            basis.append(mask)
            generated += [previous ^ mask for previous in generated]
    sectors = 1 << len(basis)
    energies = [
        sum(coefficient * character(term, word) for term, coefficient in planar.items())
        for word in range(64)
    ]
    direct_min = min(sum(table[restrict(w, face)] for face, table in zip(FACES, tables)) for w in range(64))
    best = None
    for energy in set(energies):
        # Coefficient of the partition polynomial at one energy for each parity moment.
        moments = [sum(character(mask, w) for w in range(64) if energies[w] == energy) for mask in generated]
        for sector in range(sectors):
            count = Fraction(sum(character(j, sector) * moment for j, moment in enumerate(moments)), sectors)
            direct = sum(
                energies[w] == energy and all(character(mask, w) == character(1 << i, sector)
                                              for i, mask in enumerate(basis))
                for w in range(64)
            )
            assert count == direct
            if count:
                correction = sum(coefficient * character(generated.index(a), sector) for a, coefficient in residual.items())
                total = energy + correction
                best = total if best is None else min(best, total)
    assert best == direct_min
    return len(basis)


def approximate_sixteenth_root(value, precision=180):
    scale = 1 << precision
    numerator = value.numerator * scale**16 // value.denominator
    for _ in range(4):
        numerator = isqrt(numerator)
    lower = Fraction(numerator, scale)
    assert lower ** 16 <= value < (lower + Fraction(1, scale)) ** 16
    return lower


def finite_sector_checks(table):
    perimeter, residual = defaultdict(lambda: Fraction(1)), defaultdict(lambda: Fraction(1))
    for face in FACES:
        for mask in (0,) + CYCLE + DIAGONALS_AND_QUARTET:
            accumulated = prod(Fraction(value) ** character(mask, w) for w, value in enumerate(table))
            group = residual if mask in DIAGONALS_AND_QUARTET else perimeter
            group[lift(mask, face)] *= accumulated
    basis, supports = [], [0]
    for mask, ratio in residual.items():
        if ratio != 1 and mask not in supports:
            basis.append(mask)
            supports += [existing ^ mask for existing in supports]
    factors = {
        mask: {sgn: approximate_sixteenth_root(ratio ** sgn) for sgn in (-1, 1)}
        for mask, ratio in perimeter.items()
    }
    weights = [prod(values[character(mask, w)] for mask, values in factors.items()) for w in range(64)]
    moments = [sum(weight * character(mask, w) for w, weight in enumerate(weights)) for mask in supports]
    for sector in range(1 << len(basis)):
        planar = sum(value * character(sector, j) for j, value in enumerate(moments)) / len(moments)
        ratio = prod(
            value ** character(sector, supports.index(mask))
            for mask, value in residual.items() if value != 1
        )
        estimate = planar * approximate_sixteenth_root(ratio)
        direct = sum(
            prod(table[restrict(word, face)] for face in FACES) for word in range(64)
            if all(character(1 << i, sector) == character(mask, word) for i, mask in enumerate(basis))
        )
        assert abs(estimate - direct) < Fraction(1, 2) and round(estimate) == direct
    return len(supports)


def main():
    shifts = sign_shifts()
    multipliers = [sum(character(mask, shift) for shift in shifts) for mask in range(16)]
    assert [multipliers[m] for m in CYCLE] == [2, 2, -2, 2]
    assert not any(multipliers[m] for m in DIAGONALS_AND_QUARTET)
    finite, minimum = clique_tables()
    dressed = [prod(finite[w ^ d] for d in shifts) for w in range(16)]
    optimal = [sum(minimum[w ^ d] for d in shifts) for w in range(16)]
    assert finite[0] > finite[3]
    assert wick_defect(fourier(finite)) != 0
    assert wick_defect(fourier(dressed)) == 0
    assert all(fourier(optimal)[m] for m in CYCLE)
    assert not any(fourier(optimal)[m] for m in DIAGONALS_AND_QUARTET)
    sector_count = finite_sector_checks(finite)
    contraction_pins = gluing_pins(dressed)
    ranks = [parity_minimum(tables) for tables in ((minimum, minimum), (minimum, optimal), (optimal, optimal))]
    print("At eta=1/2 the K5 table fails Wick, while the four signed copies pass exactly.")
    print(f"Recovered {sector_count} exact positive-temperature sector masses by rational rounding.")
    print(f"Verified {contraction_pins} forest-prefix masses and sector minima with residual ranks {ranks}.")


if __name__ == "__main__":
    main()
