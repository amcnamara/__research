"""Check full spans on single-corner packets and the first codimension obstruction."""

from collections import Counter
from itertools import combinations, product
from random import Random

from affine_spans_of_sparse_single_corner_packets import (
    affine_witnesses, separated_pivots, sites, square_neighborhoods,
)
from check_sat_loss_at_five_row_junctions import literal_masks, loss, print_native
from entropy_of_quadratic_encoders_on_energy_shells import binary_rank
from zero_loss_moments_on_the_printed_five_row_source import lift_word


def path_rows(length, signs):
    return [tuple((-1 if signs >> (3*i+j) & 1 else 1)*(2*i+1+j) for j in range(3))
            for i in range(length)]


def check_pairs(rows, q, eqs, pivots):
    origin, pairs = affine_witnesses(rows, q, eqs, pivots)
    masks = literal_masks(rows)
    directions = []
    words = [origin]
    for i, (x, y, selected) in zip(sites(((1 << q)-1) ^ pivots), pairs):
        assert len(selected) == len(set(selected)) == len(rows)
        assert all((v+1 in row or -v-1 in row) and v != i and not pivots >> v & 1
                   for v, row in zip(selected, rows))
        assert (x ^ y) & ~pivots == 1 << i
        directions.append(x ^ y)
        words.extend((x, y))
    assert binary_rank(directions) == q-len(eqs)
    for x in words:
        assert not loss(masks, x)
        assert all((mask & x).bit_count() % 2 == b for mask, b in eqs)
    return directions, words


def single_hyperplane():
    stats = Counter()
    q = 7
    allwords = range(1 << q)
    flat = {(mask, bit): sum(1 << x for x in allwords if (x & mask).bit_count() % 2 == bit)
            for mask in range(1, 1 << q) for bit in (0, 1)}
    for signs in range(1 << 9):
        rows = path_rows(3, signs)
        masks = literal_masks(rows)
        sat = sum(1 << x for x in allwords if not loss(masks, x))
        for (mask, b), allowed in flat.items():
            words = allowed & sat
            anchor = (words & -words).bit_length()-1
            assert anchor >= 0 and binary_rank(y ^ anchor for y in sites(words)) == q-1
            stats["complete affine hulls"] += 1
            if signs % 83 == 0 and mask % 5 == 0:
                _, pairs = check_pairs(rows, q, [(mask, b)], mask & -mask)
                stats["constructive satisfying points"] += len(pairs)
    return stats


def many_pivots():
    rng = Random(2030)
    stats = Counter()
    for length in (5, 9, 16, 32):
        q = 2*length+1
        rows = path_rows(length, rng.getrandbits(3*length))
        balls = square_neighborhoods(rows, q)
        pset = []
        blocked = 0
        for j in range(q):
            if not blocked >> j & 1:
                pset.append(j)
                blocked |= balls[j]
        pivots = sum(1 << j for j in pset)
        assert all(balls[p] & pivots == 1 << p for p in pset)
        for _ in range(12):
            matrix = [(rng.getrandbits(q) & ~pivots) | (1 << j) for j in pset]
            eqs = [(m, rng.getrandbits(1)) for m in matrix]
            dirs, words = check_pairs(rows, q, eqs, pivots)
            stats["many-pivot literal witnesses"] += len(words)
            for _ in range(60):
                mask = rng.getrandbits(q)
                if any((d & mask).bit_count() % 2 for d in dirs):
                    values = [((w & mask).bit_count() & 1) for w in words[1:]]
                    assert min(values.count(0), values.count(1)) >= 1
                    stats["surviving parity halves"] += 1
        if length <= 9:
            scopes = [sum(1 << (abs(v)-1) for v in row) for row in rows]
            for subset in range(1, 1 << length):
                union = 0
                hit = 0
                for j in sites(subset):
                    union |= scopes[j]
                    hit += int(bool(scopes[j] & pivots))
                u = subset.bit_count()
                rest = (union & ~pivots).bit_count()
                assert 8*union.bit_count() >= 15*u
                assert rest >= 2*hit and 8*rest >= 15*u-8*hit and 4*rest >= 5*u
                stats["two surviving neighbors and Hall bounds"] += 1
    # Dense random constraints with small rank meet the stated distance test on a longer path.
    q = 129
    rows = path_rows(64, rng.getrandbits(192))
    balls = square_neighborhoods(rows, q)
    size = max(m.bit_count() for m in balls)
    for _ in range(24):
        matrix = [rng.getrandbits(q) for _ in range(4)]
        space = {0}
        for mask in matrix:
            space |= {v ^ mask for v in space}
        assert len(space) == 16 and min(v.bit_count() for v in space if v) > 3*size
        pivots = separated_pivots(matrix, balls)
        assert pivots is not None and pivots.bit_count() == 4
        eqs = [(m, rng.getrandbits(1)) for m in matrix]
        _, words = check_pairs(rows, q, eqs, pivots)
        stats["dense-code matching witnesses"] += len(words)
    return stats


def sharpened_controls():
    stats = Counter()
    for signs in range(8):
        row = path_rows(1, signs)[0]
        scopes = literal_masks([row])
        for a, b in combinations(range(1, 8), 2):
            for x, y in product(range(2), repeat=2):
                plane = [u for u in range(8) if (u & a).bit_count() % 2 == x
                         and (u & b).bit_count() % 2 == y]
                genuine = [u for u in plane if not loss(scopes, u)]
                assert len(plane) == 2 and len(genuine) in (1, 2)
                stats["rank-two local half removed"] += len(genuine) == 1
                stats["rank-two local lines examined"] += 1
    rows = path_rows(5, 13891)
    q = 11
    pivots = (1 << 0) | (1 << 6)
    eqs = [(0b10110110001 & ~pivots | 1, 1), (0b11101100010 & ~pivots | 64, 0)]
    _, words = check_pairs(rows, q, eqs, pivots)
    for decorated in (False, True):
        _, _, blocks = print_native(rows, decorated)
        native = literal_masks([r for group in blocks for r in group])
        for word in words:
            for anchor in (0, 1):
                assert not loss(native, lift_word(rows, word, decorated, anchor, False))
                stats["native satisfying rows"] += len(native)
    return stats


if __name__ == "__main__":
    print("All signings, hyperplanes and attainable differences", single_hyperplane(), flush=True)
    print("Separated pivot systems and dense parity constraints", many_pivots(), flush=True)
    print("Rank-two endpoints and physical witness extensions", sharpened_controls(), flush=True)
