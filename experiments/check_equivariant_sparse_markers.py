"""Exact density and worst-gap checks for the dyadic cycle marker construction."""

from fractions import Fraction as F
from itertools import product
from math import comb, prod
from random import Random


def rotate(mask, k, shift=1):
    shift %= k
    return ((mask << shift) | (mask >> (k-shift))) & ((1 << k)-1)


def bits(mask, k):
    return tuple((mask >> i) & 1 for i in range(k))


def as_mask(word):
    return sum(bit << i for i, bit in enumerate(word))


def row_open(raw, size):
    """Word of sites whose two disjoint backward windows both have even counts."""
    k = len(raw)
    assert k > 2*size
    return tuple(all(sum(raw[(i-offset) % k] for offset in range(start, start+size)) % 2 == 0
                     for start in (1, size+1)) for i in range(k))


def literal(raw):
    k, levels = len(raw[0]), len(raw)
    accepted = [False] * k
    open_here = [True] * k
    for j, word in enumerate(raw):
        for i, value in enumerate(word):
            accepted[i] |= open_here[i] and bool(value)
        local = row_open(word, 1 << (levels-j))
        open_here = [a and b for a, b in zip(open_here, local)]
    return tuple(int(a or b) for a, b in zip(accepted, open_here))


def previous_distances(word):
    """Measure the backward distance to a mark, including the site itself."""
    n = len(word)
    last = max(i for i, mark in enumerate(word) if mark) - n
    distances = []
    for i, mark in enumerate(word):
        if mark:
            last = i
        distances.append(i-last)
    return distances


def window_density(length):
    # Direct binomial sums for the two parity windows. Start from the final
    # deterministic candidate and integrate the levels from smallest upward.
    p = F(1)
    for j in range(1, length.bit_length()):
        size = 1 << j
        even = F(sum(comb(size, w)*(size-1)**(size-w) for w in range(0, size+1, 2)),
                 size**size)
        p = F(1, size) + F(size-1, size) * even**2 * p
    return p


def exhaustive(k, length):
    all_sites = (1 << k)-1
    sizes = [1 << j for j in range(length.bit_length()-1, 0, -1)]
    open_masks = [[as_mask(row_open(bits(mask, k), size)) for mask in range(1 << k)]
                  for size in sizes]
    multiplicities = [[(size-1)**(k-mask.bit_count()) for mask in range(1 << k)]
                      for size in sizes]
    shifted = [rotate(mask, k) for mask in range(1 << k)]
    counts = [mask.bit_count() for mask in range(1 << k)]
    gaps = [-1] + [max(previous_distances(bits(mask, k))) for mask in range(1, 1 << k)]
    denominator = prod(size**k for size in sizes)

    def marked(masks):
        # Reverse composition: this scale's candidate OR (both windows even
        # AND the result of all finer scales and the final all-ones layer).
        value = all_sites
        for j in reversed(range(len(sizes))):
            value = masks[j] | (open_masks[j][masks[j]] & value)
        return value

    total_weight = total_marks = schedules = largest = 0
    for masks in product(range(1 << k), repeat=len(sizes)):
        output = marked(masks)
        assert output and gaps[output] <= 4*length-4
        assert (4*length-3)*counts[output] >= k
        assert shifted[output] == marked(tuple(shifted[m] for m in masks))
        weight = prod(table[m] for table, m in zip(multiplicities, masks))
        total_weight += weight
        total_marks += counts[output]*weight
        schedules += 1
        largest = max(largest, gaps[output])
    assert total_weight == denominator
    density = F(total_marks, k*denominator)
    assert density == window_density(length)
    return schedules, density, largest


def suppression_trace(raw, start):
    """Follow actual blocking raw candidates to a strictly coarser accepted one."""
    k, level, current = len(raw[0]), len(raw), start
    displacement = 0
    while True:
        edge = None
        for j in range(level):
            size = 1 << (len(raw)-j)
            for begin in (1, size+1):
                on = [d for d in range(begin, begin+size) if raw[j][(current-d) % k]]
                if len(on) % 2:
                    edge = j, on[0]
                    break
            if edge is not None:
                break
        if edge is None:
            assert level == len(raw) or raw[level][current]
            return current, displacement
        level, offset = edge
        current = (current-offset) % k
        displacement += offset


def public_controls(markers, density):
    rng = Random(1864)
    fixtures = traces = rotations = 0

    def check(raw, shifts, sharp=False, uniform=False):
        nonlocal fixtures, traces, rotations
        k, length = len(raw[0]), 1 << len(raw)
        physical = tuple(markers(raw))
        assert physical == literal(raw)
        distances = previous_distances(physical)
        assert max(distances) <= 4*length-4
        assert sum(physical)*(4*length-3) >= k
        if sharp:
            assert physical == tuple(int(i % (4*length-3) == 0) for i in range(k))
            assert max(distances) == 4*length-4
        if uniform:
            assert all(physical)
        for i, d in enumerate(distances):
            anchor, traveled = suppression_trace(raw, i)
            assert physical[anchor] and (i-traveled) % k == anchor
            assert d <= traveled <= 4*length-4
            traces += 1
        for shift in shifts:
            rotated = [word[-shift:] + word[:-shift] if shift else word for word in raw]
            expected = physical[-shift:] + physical[:-shift] if shift else physical
            assert tuple(markers(rotated)) == expected
            rotations += 1
        fixtures += 1

    # Cover all production schedules on the five-site, one-layer circle.
    for mask in range(1 << 5):
        check([bits(mask, 5)], range(5))
    for levels in range(1, 7):
        length = 1 << levels
        period = 4*length-3
        k = 2*period
        for value in (0, 1):
            check([(value,)*k for _ in range(levels)], (0, k//2, k-1), uniform=True)
        offset, rows = 0, []
        for j in range(levels):
            size = length >> j
            rows.append(tuple(int(i % period == offset) for i in range(k)))
            offset += 2*size
        assert offset == period-1
        check(rows, (1, 2, period, k-1), sharp=True)
        periodic = [tuple((i+j) % 2 for i in range(k)) for j in range(levels)]
        check(periodic, (1, 2, k-1))
        for _ in range(4):
            random_rows = [tuple(int(rng.randrange(length >> j) == 0) for _ in range(k))
                           for j in range(levels)]
            check(random_rows, (1, k-1))
    for j in range(1, 9):
        length = 1 << j
        actual = density(length)
        assert actual == window_density(length)
        assert F(1, length) <= actual < F(3, length)
    return fixtures, traces, rotations


def main():
    from equivariant_sparse_markers import density, markers

    total = 0
    for k, length in ((5, 2), (6, 2), (7, 2), (9, 4)):
        count, exact, largest = exhaustive(k, length)
        assert density(length) == exact
        print(f"{k} sites, L={length}: {count} schedules, density {exact}, max distance {largest}")
        total += count
    cases, traces, rotations = public_controls(markers, density)
    print(f"{total} exhaustive schedules and cyclic shifts; {cases} public fixtures, "
          f"{traces} suppression traces, {rotations} additional rotations")
    print("Exact worst gap 4L-3 and minimum marker count k/(4L-3) on periodic families.")


if __name__ == "__main__":
    main()
