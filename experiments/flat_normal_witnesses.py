"""Finite checks for two-bit flat colors and three-bit normal witnesses."""

from functools import reduce
from itertools import product
from operator import xor
from random import Random

from graph_moment_certificates import hull
from quadratic_pair_dichotomy import image, rank, solve_columns


TABLE = (3, 3, 2, 1, 2, 3, 2, 2, 3, 1, 1, 3, 3, 2, 1, 1)
COLORS = tuple(tuple(i for i, value in enumerate(TABLE) if value == color)
               for color in (1, 2, 3))


def odd_zero_sum(points):
    for mask in range(1, 1 << len(points)):
        if mask.bit_count() % 2 and image(points, mask) == 0:
            return tuple(p for i, p in enumerate(points) if mask >> i & 1)
    raise AssertionError('zero is outside the affine hull')


def check_pivots():
    assert all(len(hull(points)) == 16 for points in COLORS)
    odd_sets = [odd_zero_sum(points) for points in COLORS]
    minimum = 1000
    for cols in product(range(4), repeat=4):
        count = 0
        for p, q, r in product(*odd_sets):
            count += rank([1 ^ image(cols, q ^ r), 2 ^ image(cols, p ^ r)]) == 2
        assert count % 2
        minimum = min(minimum, count)
    return minimum


def normalize(sites, target):
    """Choose real color points with successively invertible leading blocks."""
    chosen = []
    columns = []
    constant = target
    for i, site in enumerate(sites):
        mask = (1 << (2*i+2)) - 1
        for p, q, r in product(*COLORS):
            a, s, t = p ^ q ^ r, q ^ r, p ^ r
            pair = [(1 << (2*i)) ^ image(site, s),
                    (2 << (2*i)) ^ image(site, t)]
            if rank([c & mask for c in columns + pair]) == 2*i+2:
                break
        else:
            raise AssertionError('every candidate pivot was singular')
        columns.extend(pair)
        chosen.append((a, s, t))
        constant ^= image(site, a)
    return (chosen, solve_columns(columns, constant),
            [solve_columns(columns, c) for site in sites for c in site[4:]])


def span(columns):
    values = {0}
    for col in columns:
        if col not in values:
            values |= {s ^ col for s in values}
    return values


def normal_search(cols, constant, diagonal):
    """Solve by enumerating the contribution outside the supplied local maps."""
    extra = [c ^ d for c, d in zip(cols, diagonal)]
    count = len(cols) // 3
    for total in sorted(span(extra)):
        local_rhs = total ^ constant
        states = {0: 0}
        for i in range(count):
            start = 3*i
            added = {}
            for z in range(8):
                y = ((local_rhs ^ image(diagonal[start:start+3], z)) >> (2*i)) & 3
                if (z == 0) != (y != 0):
                    continue
                contribution = image(extra[start:start+3], z)
                for value, word in states.items():
                    added[value ^ contribution] = word | (z << start)
            states = added
        if total in states:
            z = states[total]
            y = constant ^ image(cols, z)
            assert complementary(count, y, z)
            return y, z
    raise AssertionError('no witness')


def complementary(count, y, z):
    return all(bool(y >> (2*i) & 3) != bool(z >> (3*i) & 7) for i in range(count))


def check_lift(sites, target, reps, y, z):
    result = target
    for i, site in enumerate(sites):
        label = y >> (2*i) & 3
        normal = z >> (3*i) & 7
        a, s, t = reps[i]
        word = (normal << 4) | (a ^ image((s, t), label))
        assert label == (0 if normal else TABLE[word])
        result ^= image(site, word)
    assert result == y


def check_networks(rng):
    normalized = invisible = with_diagonal = max_local_rank = 0
    for count in range(1, 13):
        for _ in range(8):
            width = 2*count
            common = [rng.getrandbits(width) for _ in range(3)]
            sites = [[rng.getrandbits(width) for _ in range(4)] +
                     [image(common, rng.randrange(8)) for _ in range(3)]
                     for _ in range(count)]
            target = rng.getrandbits(width)
            reps, b, cols = normalize(sites, target)
            assert rank(cols) <= 3
            y, z = normal_search(cols, b, [0]*len(cols))
            check_lift(sites, target, reps, y, z)
            normalized += 1
            # Six independently visible input columns and one invisible normal.
            sites = [[rng.getrandbits(width) for _ in range(6)] + [0]
                     for _ in range(count)]
            max_local_rank = max(max_local_rank, *(rank(site) for site in sites))
            reps, b, cols = normalize(sites, target)
            z = sum(4 << (3*i) for i in range(count) if (b >> (2*i) & 3) == 0)
            assert image(cols, z) == 0
            check_lift(sites, target, reps, b, z)
            invisible += 1
            diagonal = [rng.randrange(4) << (2*i) for i in range(count) for _ in range(3)]
            cols = [d ^ image(common, rng.randrange(8)) for d in diagonal]
            normal_search(cols, rng.getrandbits(width), diagonal)
            with_diagonal += 1
    return normalized, invisible, with_diagonal, max_local_rank


def check_odd(rng):
    checked = 0
    for count in range(1, 5):
        for _ in range(15):
            cols = [rng.getrandbits(2*count) for _ in range(3*count)]
            b = rng.getrandbits(2*count)
            solutions = sum(complementary(count, image(cols, z) ^ b, z)
                            for z in range(1 << (3*count)))
            assert solutions % 2 == 1
            checked += 1
    return checked


def check_triangle_pin():
    # At a guard with first normal coordinate 0, all four output words occur.
    # With that coordinate 1, only zero occurs. Check these local truth tables.
    guard = {bit: {0 if z else color for z in range(8) if z & 1 == bit
                   for color in TABLE} for bit in (0, 1)}
    assert guard == {0: {0, 1, 2, 3}, 1: {0}}
    pinned = 0
    for edges in product(range(1, 8), repeat=3):
        cycle_sum = reduce(xor, edges)
        possible = []
        for guard_bits in product((0, 1), repeat=3):
            if all(((1 ^ guard_bits[(i+1) % 3]) | ((cycle_sum >> i & 1) << 1))
                   in guard[s] for i, s in enumerate(guard_bits)):
                possible.append(guard_bits)
        assert (0, 0, 0) in possible
        pinned += any(bits[0] for bits in possible)
        assert any(bits[0] for bits in possible) == (cycle_sum == 0)
    assert pinned == 42
    return pinned


if __name__ == '__main__':
    rng = Random(578912)
    print('256 local linear maps, minimum odd-family good triples', check_pivots())
    print('bounded-rank lifts, invisible-normal lifts, local-plus-low-rank solves, '
          'maximum invisible-case column rank', check_networks(rng))
    print('unweighted odd counts', check_odd(rng))
    print('343 triangle edge assignments, pinned-feasible', check_triangle_pin())
