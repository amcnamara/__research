"""Short-dependence pinning and an explicit two-query menu for the physical XOR promise."""

from functools import cache

from fourier_moments_on_canonical_xor_trees import fwht
from relative_quotient_padding import irreducible
from witness_pencils import gf_mul


def binary_span(rows):
    words = {0}
    for row in rows:
        if row not in words:
            words.update(tuple(w ^ row for w in words))
    return words


def pin_short_dependencies(dual_rows, query_rows, order):
    """Finite proof control. Finding these adversarial pins may require exponential work."""
    if order < 1:
        raise ValueError("positive independence order required")
    space = sorted(binary_span((*dual_rows, *query_rows)))
    pins, added = 0, []
    while True:
        short = next((row & ~pins for row in space if 0 < (row & ~pins).bit_count() <= order), 0)
        if not short:
            return pins, tuple(added)
        added.append(short)
        pins |= short


def greedy_pairs(bits, length):
    """Deterministic conditional-expectation construction of the short binary pair table."""
    size = 1 << bits
    weight = [0] + [1]*(size-1)
    pairs = []
    for _ in range(length):
        transform = fwht(weight)
        a = min(range(size), key=transform.__getitem__)
        b = min(range(size), key=lambda j: transform[j] + transform[j ^ a])
        pairs.append((a, b))
        for v in range(1, size):
            zero = not ((v & a).bit_count() % 2 or (v & b).bit_count() % 2)
            weight[v] *= 4 if zero else 3
    return tuple(pairs)


@cache
def inner_pairs(bits):
    size = 1 << bits
    length = 1 << (256*(bits+1)-1).bit_length()
    if size <= length:
        modulus = irreducible(bits)
        return tuple((a, gf_mul(a, 2, modulus)) for a in range(size))
    return greedy_pairs(bits, length)


class TwoParityMenu:
    """Choose one public pair of binary parity masks with a uniform fixed-length seed."""

    def __init__(self, checks):
        self.checks = tuple(checks)
        if not self.checks:
            raise ValueError("this menu requires at least one syndrome bit")
        self.dimension = len(self.checks)
        t = 1
        while (1 << t) < 32*((self.dimension+t-1)//t):
            t += 1
        self.bits = t
        self.size = 1 << t
        self.modulus = irreducible(t)
        self.inner = inner_pairs(t)
        self.seeds = self.size * len(self.inner)

    def symbol(self, syndrome, point):
        if not 0 <= syndrome < 1 << self.dimension or not 0 <= point < self.size:
            raise ValueError("evaluation outside the menu")
        value = 0
        for i in reversed(range(0, self.dimension, self.bits)):
            value = gf_mul(value, point, self.modulus) ^ ((syndrome >> i) & (self.size-1))
        return value

    def masks(self, seed):
        if not 0 <= seed < self.seeds:
            raise IndexError("seed outside the public table")
        point, inner_index = divmod(seed, len(self.inner))
        a, b = self.inner[inner_index]
        first = second = 0
        power = 1
        for start in range(0, self.dimension, self.bits):
            for j, check in enumerate(self.checks[start:start+self.bits]):
                symbol = gf_mul(power, 1 << j, self.modulus)
                if (a & symbol).bit_count() % 2:
                    first ^= check
                if (b & symbol).bit_count() % 2:
                    second ^= check
            power = gf_mul(power, point, self.modulus)
        return first, second

    def physical_queries(self, projection, seed):
        """Return two affine XORs of sign bits, each as an offset and numbered literal rows."""
        queries = []
        for mask in self.masks(seed):
            rows = tuple(projection.charge_row(e) for e in range(mask.bit_length()) if mask >> e & 1)
            # A positive literal encodes one, while the stored sign bit encodes negative.
            queries.append((len(rows) % 2, rows))
        return tuple(queries)
