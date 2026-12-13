"""Explicit binary tensor and syndrome controls for a forced SAT input label.

The small encoder writes all 16 binary linear forms on four labels, including
zero. Coordinates of the full 16^4 sign list are stored as bits of Python ints.
"""

from itertools import combinations_with_replacement, permutations, product
from functools import lru_cache

from tagged_rings_for_exact_affine_prism_switches import parity, sites


def span(basis):
    words = [0]
    for row in basis:
        words += [x^row for x in words]
    return words


def linear_basis(words):
    table = {}
    for word in words:
        while word:
            pivot = word.bit_length()-1
            if pivot in table:
                word ^= table[pivot]
            else:
                table[pivot] = word
                break
    return sorted(table.items(), reverse=True)


def nullspace(width, equations):
    basis = dict(linear_basis(equations))
    out = []
    for free in range(width):
        if free in basis:
            continue
        z = 1 << free
        for pivot, row in sorted(basis.items()):
            z |= parity(z & row) << pivot
        out.append(z)
    return out


def compatible_fourth_order(allowed):
    """Two input pairs (0,1), (2,3) and any allowed binary relation."""
    def good(labels):
        a, b = set(labels) & {0, 1}, set(labels) & {2, 3}
        return len(a) <= 1 and len(b) <= 1 and all(
            (i, j-2) in allowed for i in a for j in b)

    raw = [s for s in combinations_with_replacement(range(4), 4) if good(s)]
    index = {s: 1 << i for i, s in enumerate(raw)}
    equations = [sum(index.get(tuple(sorted((*tail, i))), 0) for i in range(4))
                 for tail in combinations_with_replacement(range(4), 3)]
    return [set().union(*(set(permutations(raw[i])) for i in sites(z)))
            for z in nullspace(len(raw), equations)]


def coordinate(labels):
    return sum(x << (4*j) for j, x in enumerate(labels))


@lru_cache(maxsize=None)
def bit_column(index):
    """Truth bits of one of sixteen input-coordinate bits."""
    run = 1 << index
    block = ((1 << run)-1) << run
    while 2*run < 65536:
        block |= block << (2*run)
        run *= 2
    return block


def encode(tensor):
    out = 0
    for labels in tensor:
        bit = (1 << 65536)-1
        for j, i in enumerate(labels):
            bit &= bit_column(4*j+i)
        out ^= bit
    return out


def factor_power(a):
    out = (1 << 65536)-1
    for index in range(4):
        parity_mask = 0
        for i in sites(a):
            parity_mask ^= bit_column(4*index+i)
        out &= parity_mask
    return out


def unit_evaluation(i):
    return 1 << coordinate((1 << i,)*4)


class Miniature:
    """An exact parity-check matrix stored by its column elimination rule."""

    def __init__(self, allowed):
        self.allowed = set(allowed)
        self.t = 8**4
        self.raw = compatible_fourth_order(self.allowed)
        self.basis = linear_basis(encode(tensor) for tensor in self.raw)
        assert len(self.basis) == len(self.raw)
        self.y = unit_evaluation(1)
        self.mu = unit_evaluation(0)^unit_evaluation(1)
        self.sigma = 1 << 65536

    def syndrome(self, mask):
        assert mask >= 0 and mask.bit_length() <= 65536
        residue = mask
        for pivot, row in self.basis:
            if (residue >> pivot) & 1:
                residue ^= row
        return residue | (parity(mask & self.mu) << 65536)

    def split(self):
        words = span([row for _, row in self.basis])
        coset = [z for z in words if self.syndrome(z) == self.sigma]
        kernel = [z for z in words if self.syndrome(z) == 0]
        assert len(kernel)+len(coset) == len(words)
        return kernel, coset


def inconsistent_five():
    """An affine fourth-order decoy from incompatible residues on five vertices.

    The sixth block selects the active or the dummy branch. The seventh gives
    two true witnesses and a short zero-offset word. Labels are integer IDs.
    """
    blocks = []
    charges = (1, 0, 0, 0, 0)
    labels = []
    for i in range(5):
        start = len(labels)
        labels.append((i, None))
        for digits in product(range(3), repeat=4):
            if sum(digits)%3 == charges[i]:
                labels.append((i, (*digits[:i], 0, *digits[i:])))
        blocks.append(tuple(range(start, len(labels))))
        assert len(blocks[-1]) == 28
    for v in (5, 6):
        blocks.append((len(labels), len(labels)+1))
        labels.extend([(v, 0), (v, 1)])

    def compatible(a, b):
        i, x = labels[a]
        j, y = labels[b]
        if i == j:
            return a == b
        if i > j:
            return compatible(b, a)
        if j == 6:
            return True
        if j == 5:
            return y == int(x is not None)
        if x is None or y is None:
            return x is y
        return (x[j]+y[i])%3 == 0

    legal = [sum(1 << b for b in range(len(labels)) if compatible(a, b))
             for a in range(len(labels))]
    return blocks, legal
