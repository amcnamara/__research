"""Check exact separator counts on all seven-leaf trees and on signed proper stars."""

from collections import Counter
from functools import cache


@cache
def trees(mask):
    if mask.bit_count() == 1:
        return (mask,)
    first = mask & -mask
    part = (mask - 1) & mask
    shapes = []
    while part:
        if part & first:
            shapes.extend((left, right) for left in trees(part) for right in trees(mask ^ part))
        part = (part - 1) & mask
    return tuple(shapes)


def fano_test():
    # Output coordinate i is the value of a binary functional on nonzero vector i+1.
    words = [sum((((i & x).bit_count() & 1) << (i - 1)) for i in range(1, 8))
             for x in range(8)]
    full = 127
    width = {}
    for side in range(1, full):
        fibers = {}
        for word in words:
            fibers.setdefault(word & side, set()).add(word & (full ^ side))
        classes = set(map(frozenset, fibers.values()))
        assert sum(map(len, classes)) == len(set.union(*fibers.values()))
        width[side] = len(classes).bit_length() - 1
        assert 1 << width[side] == len(classes)
        if side.bit_count() == 2:
            assert len(fibers) == 4

    def walk(tree, pieces):
        if isinstance(tree, int):
            return tree, tree, 0
        left, left_rem, left_width = walk(tree[0], pieces)
        right, right_rem, right_width = walk(tree[1], pieces)
        below = left | right
        remainder = left_rem | right_rem
        if remainder.bit_count() >= 2 and below != full:
            assert remainder.bit_count() == 2
            pieces.append((below, remainder))
            remainder = 0
        return below, remainder, max(left_width, right_width, width[left], width[right])

    histogram = Counter()
    for tree in trees(full):
        pieces = []
        _, root, maximum = walk(tree, pieces)
        assert root.bit_count() <= 2
        assert root.bit_count() + sum(piece.bit_count() for _, piece in pieces) == 7
        assert sum(width[shore] for shore, _ in pieces) >= 7 - 3
        assert maximum >= 2
        histogram[maximum] += 1
    assert sum(histogram.values()) == 10395
    return histogram


def signed_stars():
    # Two proper 15+15 stars use the same 60 exterior names and distinct pivots.
    # Traverse 20 alternating bank rows. Negating their first literal flips
    # the request, and every individual request vector is attainable.
    rows = 20
    edge_mask = (1 << (rows - 1)) - 1
    change = 0x5A1B7
    expected_offset = (change ^ (change >> 1)) & edge_mask
    right_for_left = {}
    for requests in range(1 << rows):
        left = (requests ^ (requests >> 1)) & edge_mask
        other = requests ^ change
        right = (other ^ (other >> 1)) & edge_mask
        assert right == left ^ expected_offset
        if left in right_for_left:
            assert right_for_left[left] == right
        else:
            right_for_left[left] = right
    assert len(set(right_for_left.values())) == len(right_for_left) == 1 << 19
    for exterior in (0, 1, 0x589ABCD1036DCB, (1 << 60) - 1):
        marks = []
        for sign_change in (0, change):
            bits = []
            for row in range(30):
                first = ((exterior >> (2 * row)) ^ (sign_change >> row)) & 1
                second = (exterior >> (2 * row + 1)) & 1
                # Positive bank requests one at equality; negative requests zero.
                bits.append(int(first == second) ^ (row % 2))
            marks.append(sum((bits[j] ^ bits[j + 1]) << j for j in range(rows - 1)))
        assert right_for_left[marks[0]] == marks[1]
    return len(right_for_left)


if __name__ == "__main__":
    print("Rooted seven-leaf trees by maximum cut rank:", dict(sorted(fano_test().items())))
    print("Exact rectangular classes across the signed two-star cut:", signed_stars())
