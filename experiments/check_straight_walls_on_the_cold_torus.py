"""Check both periods, all spin words and exact native moments for winding repair."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from random import Random

from check_affine_xor_path_evidence import direct_loss
from check_toroidal_cold_clause_partition import grid_shape, torus_clauses
from straight_walls_on_the_cold_torus import column_defects, occupation_histogram, wall_moment
from toroidal_cold_clause_partition import COLD, TorusClauseLoss


def row_histogram(width):
    """Independently visit every spin word with its top-left spin fixed."""
    size = 1 << width
    pop = [x.bit_count() for x in range(size)]
    curls = [pop[x ^ ((x >> 1) | ((x & 1) << (width - 1)))] for x in range(size)]
    counts = Counter()
    for a in range(0, size, 2):
        end_counts = [width - pop[d ^ a] for d in range(size)]
        for b, c in product(range(size), repeat=2):
            top = (pop[a ^ b], pop[b ^ c])
            across = curls[a] + curls[b] + curls[c]
            for d in range(size):
                rows = tuple(sorted((*top, pop[c ^ d], end_counts[d])))
                counts[across + curls[d], rows] += 1
    return counts


def pushforward_control(width):
    """Push the untwisted measure forward atom by atom at t=1/2."""
    spins = 4 * width
    full_mask = (1 << spins) - 1
    row_mask = (1 << width) - 1
    bands = [(1 << ((j + 1) * width)) - 1 for j in range(3)] + [0]
    targets = {}
    proposal = Counter()
    for word in range(0, 1 << spins, 2):
        rows = [(word >> (j * width)) & row_mask for j in range(4)]
        horizontal = sum((x ^ ((x >> 1) | ((x & 1) << (width - 1)))).bit_count() for x in rows)
        cuts = [(x ^ y).bit_count() for x, y in zip(rows, rows[1:] + rows[:1])]
        trivial = horizontal + sum(cuts)
        targets[word] = 1 << (8 * width - trivial - width + 2 * cuts[3])
        source = 1 << (8 * width - trivial)
        for band in bands:
            output = word ^ band
            if output & 1:
                output ^= full_mask
            proposal[output] += source
    assert targets.keys() == proposal.keys()
    return sum(Fraction(value * value, proposal[x]) for x, value in targets.items()) * Fraction(
        sum(proposal.values()), sum(targets.values()) ** 2)


def balanced_concatenations(rng):
    def occupation(word):
        counts = [sum((column_defects(x, 1) >> j) & 1 for x in word) for j in range(4)]
        horizontal = sum((x ^ y).bit_count() for x, y in zip(word, word[1:] + word[:1]))
        return counts, horizontal

    def rotate(x):
        return (x >> 1) | ((1 - (x & 1)) << 3)

    tests = 0
    for length in (1, 2):
        classes = defaultdict(list)
        for word in product(range(16), repeat=length):
            counts, _ = occupation(word)
            classes[tuple(n - counts[-1] for n in counts[:3])].append(word)
        for members in classes.values():
            for _ in range(4):
                joined = ()
                old_horizontal = old_vertical = 0
                for j in range(4):
                    block = rng.choice(members)
                    counts, horizontal = occupation(block)
                    old_horizontal += horizontal
                    old_vertical += sum(counts)
                    for _ in range(j):
                        block = tuple(rotate(x) for x in block)
                    joined += block
                for extra in range(4):
                    counts, horizontal = occupation(joined + (0,) * extra)
                    assert horizontal <= old_horizontal + 20
                    assert sum(counts) == old_vertical + extra
                    assert 4 * max(counts) - sum(counts) == 3 * extra
                    tests += 1
    return tests


def trivial_transfer_bound():
    for t in (Fraction(1, 64), COLD):
        s = 2 * t
        vector = [1 if x in (0, 15) else 2 * s ** 2 for x in range(16)]
        for x in range(16):
            weighted = sum(s ** ((x ^ y).bit_count() + column_defects(x, 0).bit_count()) * vector[y]
                           for y in range(16))
            assert weighted <= vector[x] * (1 + 11 * s ** 3)


def native_controls(width, rng, histogram):
    grid = grid_shape(4, width)
    seam = {e for e in range(len(grid.edges)) if grid.crossings[e] & 2}
    clauses = torus_clauses(grid, True, seam)
    model = TorusClauseLoss(clauses, grid)
    assert len(clauses) == 96 * width and len(model.free) == 48 * width
    for _ in range(24):
        sample = {v: rng.randrange(2) for v in model.names}
        raw = [sample[a] ^ sample[b] for a, b in grid.edges]
        for j in range(4):
            z = [v ^ int(e // (3 * width) == j and e % 3 != 0) for e, v in enumerate(raw)]
            assert all(not (sum(z[e] for e in triangle) % 2) for triangle in grid.joins.rotations)
            assert all(sum(z[3 * (i * width + k)] for k in range(width)) % 2 == 0 for i in range(4))
            assert all(sum(z[3 * (i * width + k) + 1] for i in range(4)) % 2 == 1 for k in range(width))
            if j == 3:
                cost = sum(b for e, b in enumerate(z) if e % 3 != 2)
                assert direct_loss(clauses, sample) == 8 * width + cost
    # The four signed Pfaffians count the same two sectors without the strip transfer.
    for t in (Fraction(1, 2), Fraction(2, 3)):
        weights = [(1, 1 if e % 3 == 2 else t) for e in range(len(grid.edges))]
        sectors = grid.joins.sectors(weights)
        assert (sectors[0], sectors[2]) == wall_moment(histogram, t)[:2]
    if width == 4:
        x = model.draw(COLD, rng)
        assert set(x) == set(model.names)
        assert direct_loss(clauses, x) == 8 * width + width


def main():
    rng = Random(10973)
    ground = {x for x in range(16) if column_defects(x, 1).bit_count() == 1}
    assert len(ground) == 8
    assert all(sum((x ^ y).bit_count() == 1 for y in ground) == 2 for x in ground)
    trivial_transfer_bound()
    print(f"{balanced_concatenations(rng)} balanced four-word concatenations and 32 exact weighted-row bounds.",
          flush=True)
    for width, cold_exponent, leading in ((4, 512, 199999999), (6, 1027, 112499999)):
        histogram = occupation_histogram(width)
        assert histogram == row_histogram(width)
        assert sum(histogram.values()) == 1 << (4 * width - 1)
        losses = Counter()
        for (horizontal, counts), count in histogram.items():
            losses[horizontal + sum(counts)] += count
        assert min(losses) == width
        assert [losses[k] for k in (width, width + 1, width + 2)] == [4, 0, 4 * width * (width - 1)]
        assert wall_moment(histogram, 1)[2] == 1
        if width == 4:
            assert pushforward_control(width) == wall_moment(histogram, Fraction(1, 2))[2]
        native_controls(width, rng, histogram)
        moment = wall_moment(histogram, COLD)[2]
        assert 10 ** 8 * moment // (1 << cold_exponent) == leading
        assert moment >= Fraction(2) ** (248 * width - 510)
        print(f"w={width}: {sum(histogram.values())} literal spin representatives, {len(histogram)} occupation "
              f"classes, four Pfaffian sector checks, 96 winding repairs, exact cold "
              f"C/2^{cold_exponent} in [{leading / 10**8:.8f}, {(leading + 1) / 10**8:.8f}).", flush=True)


if __name__ == "__main__":
    main()
