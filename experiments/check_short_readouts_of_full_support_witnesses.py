"""Compare adaptive projection laws to exact counts of allowed-letter completions."""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import product


def test_transcripts(q, columns, forbidden, depth):
    rank = len(columns[0])
    targets = list(product(range(q), repeat=rank))
    scales = [tuple(a for a in range(q) if a != v) for v in forbidden]
    origin = (0,) * rank
    available = tuple(range(len(columns)))
    spectral_mass = sum(
        Fraction(1, (q - 1) ** sum(
            sum(x * y for x, y in zip(u, col)) % q != 0 for col in columns
        ))
        for u in targets if u != origin
    )
    # On these four distinct two-dimensional directions a homogeneous quadratic
    # has a 3-dimensional evaluation space. A nonzero linear form misses at
    # most one direction. Its vanishing there imposes one independent equation.
    fine = Fraction(0)
    for u in targets:
        if u == origin:
            continue
        weight = sum(sum(x * y for x, y in zip(u, col)) % q != 0 for col in columns)
        shortened_dimension = 3 if weight == len(columns) else 2
        fine += Fraction(q**shortened_dimension, (q - 1)**weight)
    fine *= 2 * q**rank
    assert 0 < spectral_mass <= fine / (2 * q**(rank + 1)) < 1
    assert fine < 1

    @lru_cache(maxsize=None)
    def counts(sites):
        if not sites:
            return {origin: 1}
        index = sites[-1]
        out = Counter()
        for prev, ways in counts(sites[:-1]).items():
            for a in scales[index]:
                value = tuple((x + a * y) % q for x, y in zip(prev, columns[index]))
                out[value] += ways
        return out

    tested = 0
    max_distance = Fraction(0)
    for target in targets:
        denominator = counts(available)[target]

        def inspect(sites, residual, seed, level):
            nonlocal tested
            ways = counts(sites).get(residual, 0)
            reference = Fraction(1, (q - 1) ** level)
            observed = Fraction(ways, denominator)
            ratio = observed / reference
            assert abs(ratio - 1) <= ((q - 1) ** level + 1) * spectral_mass / (1 - spectral_mass)
            if (q - 1) ** level * spectral_mass < 1:
                assert ways > 0
            tested += 1
            if level == depth or (level >= 2 and seed % 7 == 0):
                return abs(observed - reference)
            pos = seed % len(sites)
            index = sites[pos]
            tail = sites[:pos] + sites[pos + 1:]
            variation = Fraction(0)
            for value in scales[index]:
                new_residual = tuple((x - value * y) % q for x, y in zip(residual, columns[index]))
                variation += inspect(tail, new_residual, 3 * seed + value + 2, level + 1)
            return variation

        for seed in (0, 1, 5):
            distance = inspect(available, target, seed, 0) / 2
            assert distance <= ((q - 1) ** depth + 1) * spectral_mass / (2 * (1 - spectral_mass))
            max_distance = max(max_distance, distance)
    return tested, max_distance, fine


def repeated_blocks(rank):
    # Take the least w with 2**w >= 96*3**rank.
    width = (96 * 3**rank - 1).bit_length()
    sizes = [width] + [2 * width] * (rank - 1)
    fine_product = Fraction(1)
    for size in sizes:
        fine_product *= 1 + Fraction(6, 2**size)
    fine = 2 * 3**rank * (fine_product - 1)
    assert 0 < fine < 1
    sums = Counter({0: 1})
    for _ in range(width):
        sums = {v: sums.get((v - 1) % 3, 0) + sums.get((v - 2) % 3, 0) for v in range(3)}
    assert sum(sums.values()) == 2**width
    tv = 1 - Fraction(sums[0], 2**width)
    assert tv == Fraction(2, 3) * (1 - Fraction((-1)**width, 2**width))
    # Fixing this full block to the wrong syndrome leaves no completion.
    assert sums[1] > 0
    # Always prescribing the first letter to 1 still permits a solution:
    # the remaining width-1 signs attain each residue once width >= 3.
    assert width >= 3 and {(1 + i + j) % 3 for i in (1, 2) for j in (1, 2)} == {0, 1, 2}
    return width, tv


def heralded_bounds():
    # Use the least allowed inner-decoder success for each tested fine bound.
    # Check the inequalities in squared form, using exact integer fractions.
    cases = 0
    gamma = Fraction(13, 20)
    for rank in range(1, 41):
        for q in (3, 5, 9):
            for fine in (Fraction(1, 10000), Fraction(1, 2), Fraction(999999, 1000000)):
                inner = 1 - fine / (2 * q**rank)
                error_squared = q**rank * (1 - inner) / inner
                assert inner > Fraction(5, 6) and error_squared < Fraction(3, 5)
                # sqrt(gamma) - sqrt(error_squared) > 1/40.
                residual = gamma - error_squared - Fraction(1, 1600)
                assert residual > 0 and residual**2 > error_squared / 400
                assert inner / 1600 > Fraction(1, 1920)
                cases += 1
    return cases


if __name__ == '__main__':
    for q, repeats in ((3, 5), (5, 3)):
        cols = [(1, 0), (0, 1), (1, 1), (1, q - 1)] * repeats
        forbidden = [(3 * i + i // 2) % q for i in range(len(cols))]
        tested, worst, fine = test_transcripts(q, cols, forbidden, depth=4)
        print(f'F_{q}: {tested} counted prefixes, greatest tested transcript TV {worst}, Q={fine}')
    controls = [repeated_blocks(r) for r in range(1, 41)]
    print(f'40 certified block matrices, detecting widths {controls[0][0]} to {controls[-1][0]}')
    print(f'{heralded_bounds()} exact heralded-event parameter controls')
