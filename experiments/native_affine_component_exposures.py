"""Bound optimized ordinary-clause loss when subsets of exterior names change."""

from collections import Counter, defaultdict


def star_banks(rows):
    """Index by the named pivot, retaining the two banks and both exterior signs."""
    banks = defaultdict(lambda: ([], []))
    for pivot, a, b in rows:
        banks[abs(pivot)][int(pivot < 0)].append((a, b))
    return tuple(banks.values())


def minimized_loss(banks, word):
    """Exterior name v reads bit v-1 of word."""
    def vulnerable(pair):
        return all(((word >> (abs(v)-1)) & 1) == (v < 0) for v in pair)

    return sum(min(sum(vulnerable(pair) for pair in side) for side in star) for star in banks)


def exposure(banks, mask):
    """A valid bounded-differences charge on any subcollection of full stars."""
    signs = defaultdict(Counter)
    bank_charge = 0
    for star in banks:
        touched = []
        for side in star:
            hits = 0
            for pair in side:
                changed = [v for v in pair if mask & (1 << (abs(v)-1))]
                hits += bool(changed)
                for v in changed:
                    signs[abs(v)][v < 0] += 1
            touched.append(hits)
        bank_charge += max(touched)
    return min(bank_charge, sum(max(counts.values()) for counts in signs.values()))


def component_masks(width, retained):
    """The exterior components, including every free singleton address."""
    leader = list(range(width))

    def root(i):
        while leader[i] != i:
            leader[i] = leader[leader[i]]
            i = leader[i]
        return i

    for mask in retained:
        if not 0 <= mask < (1 << width):
            raise ValueError("retained row outside the exterior roster")
        if mask:
            first = (mask & -mask).bit_length()-1
            rest = mask & (mask-1)
            while rest:
                bit = rest & -rest
                leader[root(bit.bit_length()-1)] = root(first)
                rest ^= bit
    groups = defaultdict(int)
    for i in range(width):
        groups[root(i)] |= 1 << i
    return tuple(groups.values())
