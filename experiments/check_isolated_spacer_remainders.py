"""Compare tiled run coefficients with literal cyclic endpoint contractions."""

from fractions import Fraction as F
from itertools import product
from math import prod
from random import Random

from isolated_spacer_remainders import (
    blind_weight, color_factor, covered, isolated, left_distribution, physical_rate_bound,
    tile_shapes, valid_tiles,
)
from known_parent_xor_gas import COLORS
from physical_xor_parent_law import open_factor


def literal(length, opened, controls, probes, demand):
    relevant = sorted(opened | {(j+1) % length for j in opened})
    result = F(0)
    for choice in product(COLORS, repeat=len(relevant)):
        colors = dict(zip(relevant, choice))
        mass = prod(left_distribution(controls[j], probes[j])[colors[j]] for j in relevant)
        result += mass*prod(open_factor(controls[j], colors[j], colors[(j+1) % length], j == demand)
                            for j in opened)
    return result


def main():
    differences = [isolated(p, q, s, c, d)-blind_weight(p, q, s)
                   for p, q, s, c, d in product(range(2), repeat=5)]
    assert min(differences) == 0 < max(differences) < F(1, 32)
    for j in range(3, 1025):
        assert physical_rate_bound(j) <= physical_rate_bound(3) < F(63, 1000)
    rng = Random(32971)
    masks = 0
    for n in range(3, 8):
        probes = [int(j == n//2) for j in range(n)]
        for w in range(1 << n):
            controls = [rng.randrange(2) for _ in range(n)]
            opened = {j for j in range(n) if w >> j & 1}
            tiles = tile_shapes(n, opened)
            assert sorted(j for t in tiles for j in covered(n, t)) == sorted(opened)
            total = F(0)
            for kinds in product(*[(0, 1) if k == 1 else (k,) for _, k in tiles]):
                marked = [(j, k) for (j, _), k in zip(tiles, kinds)]
                assert valid_tiles(n, marked)
                value = color_factor(n, marked, controls, probes, n//3)
                assert 0 <= value <= F(1, 32)**sum(k == 1 for k in kinds)
                total += value
            assert total == literal(n, opened, controls, probes, n//3)
            masks += 1
    for n in range(3, 12):
        assert not valid_tiles(n, [(0, 0), (1, 1)])
        assert not valid_tiles(n, [(0, 2), (1, 2)])
        assert not valid_tiles(n, [(1, 2), (0, 1)])
    print(f"32 isolated color ranges, {masks} literal cyclic support sums, 1022 strength bounds")
    print(f"maximum singleton remainder {max(differences)}, peak rate {float(physical_rate_bound(3)):.9f}")


if __name__ == '__main__':
    main()
