"""Exact cut checks for parity observations on repeated XOR blocks."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb


def parity(x):
    return x.bit_count() % 2


def split_counts(h, weight):
    """Counts for both left parities within one weight slice of 24 copies."""
    counts = [0, 0]
    for left in range(max(0, weight-(24-h)), min(h, weight)+1):
        counts[left % 2] += comb(h, left)*comb(24-h, weight-left)
    assert sum(counts) == comb(24, weight)
    return counts


def homogeneous_slices():
    checks = 0
    for h in range(1, 24):
        small = min(h, 24-h)
        for weight in range(1, 24, 2):
            masses = split_counts(h, weight)
            assert 24*min(masses) >= small*sum(masses)
            if h == 12 or weight in (1, 23):
                assert 24*min(masses) == small*sum(masses)
            checks += 1
        for p, syndrome in product((Fraction(1, 23), Fraction(1, 2), Fraction(19, 20)), (0, 1)):
            weights = [Fraction(), Fraction()]
            for j in range(syndrome, 25, 2):
                mass = p**j * (1-p)**(24-j)
                for b, count in enumerate(split_counts(h, j)):
                    weights[b] += count*mass
            u = 1-2*p
            for bit in (0, 1):
                left = (1+(-1)**bit*u**h)/2
                right = (1+(-1)**(bit ^ syndrome)*u**(24-h))/2
                assert weights[bit] == left*right
                checks += 1
    return checks


def shared_label_moments():
    checks = 0
    for k in range(1, 8):
        labels = 1 << k
        for shared in range(k+1):
            # Equal mixture over shared prefixes. Suffixes are independent in each half.
            components = 1 << shared
            suffixes = labels//components
            proposals = Counter()
            for prefix in range(components):
                for left, right in product(range(suffixes), repeat=2):
                    proposals[prefix*suffixes+left, prefix*suffixes+right] += 1
            total = sum(proposals.values())
            moment = sum(Fraction(total, labels**2 * proposals[z, z]) for z in range(labels))
            assert moment == Fraction(2**k, components)
            checks += 1
    return checks


def changing_cuts():
    # Two four-copy edges. Each component chooses its own two copies per edge.
    side_masks = [sum(1 << j for j in pair) for pair in combinations(range(4), 2)]
    rectangles = splice_checks = 0
    for first, second in product((0, 1), repeat=2):
        support = {w for w in range(256) if parity(w & 15) == first and parity(w >> 4) == second}
        for lo, hi in product(side_masks, repeat=2):
            cut = lo | hi << 4
            fibers = {}
            for word in support:
                label = parity(word & lo) | parity((word >> 4) & hi) << 1
                fibers.setdefault(label, set()).add(word)
            for fiber in fibers.values():
                left = {w & cut for w in fiber}
                right = {w & (255 ^ cut) for w in fiber}
                assert {x | y for x, y in product(left, right)} == fiber
                assert len(fiber) == len(support)//4
                rectangles += 1
            # A rectangle in the support must contain this splice of any two of its words.
            # Every cross-label splice is forbidden, regardless of the chosen cut.
            for a, b in combinations(fibers, 2):
                for x, y in product(fibers[a], fibers[b]):
                    assert ((x & cut) | (y & (255 ^ cut))) not in support
                    splice_checks += 1
    return rectangles, splice_checks


def unequal_microscopic_odds():
    # At fixed exterior each bit may have its own preferred sign. All odds here
    # lie between 1/6 and 6. Check the worst compatible syndrome at every split.
    width = 6
    u = Fraction(5, 7)
    checks = 0
    for h in range(1, width):
        floor = (1-u**h)*(1-u**(width-h))/(2*(1+u**width))
        minimum = 1
        for preferred in range(1 << width):
            masses = [[0, 0], [0, 0]]
            for word in range(1 << width):
                distance = (preferred ^ word).bit_count()
                masses[parity(word)][parity(word & ((1 << h)-1))] += 6**(width-distance)
            for pair in masses:
                minimum = min(minimum, Fraction(min(pair), sum(pair)))
                checks += 1
        assert minimum == floor
    return checks


if __name__ == "__main__":
    print(f"{homogeneous_slices()} exact odd-slice bounds and conditional parity identities at 24 copies")
    print(f"{shared_label_moments()} exact shared-prefix second moments")
    boxes, splices = changing_cuts()
    print(f"{boxes} maximal support rectangles and {splices:,} forbidden splices across changing cuts")
    print(f"{unequal_microscopic_odds()} fixed-exterior syndrome tables at heterogeneous odds")
