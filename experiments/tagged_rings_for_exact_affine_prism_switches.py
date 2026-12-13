"""A family with many different phase histories per syndrome.

Columns are grouped by tag, then layer. Each column records the two
neighboring vertices of a cycle, omitting vertex zero, and its tag bits.
"""

from dataclasses import dataclass
from itertools import combinations
from functools import cached_property


def parity(x):
    return x.bit_count() % 2


def sites(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask ^= bit


def small_masks(size, limit):
    for k in range(limit+1):
        for s in combinations(range(size), k):
            yield sum(1 << i for i in s)


@dataclass(frozen=True)
class TaggedRing:
    length: int
    tags: tuple

    def __post_init__(self):
        if self.length < 3 or self.length%2 == 0 or len(self.tags) < 2:
            raise ValueError("Need an odd cycle and at least two tags")
        if self.tags[0] != 0 or len(set(self.tags)) != len(self.tags) or min(self.tags) < 0:
            raise ValueError("Need distinct binary tags led by zero")

    @property
    def t(self):
        return self.length//2

    @property
    def order(self):
        return len(self.tags)*self.length

    @property
    def seed_bits(self):
        return self.length-1+max(self.tags).bit_length()

    @cached_property
    def columns(self):
        n = self.length
        return tuple((tag << (n-1)) | (1 << i if i+1 < n else 0)
                     | (1 << (i-1) if i else 0)
                     for tag in self.tags for i in range(n))

    @property
    def offset(self):
        return sum(1 << (j*self.length) for j in range(len(self.tags)))

    def syndrome(self, mask):
        if mask < 0 or mask.bit_length() > self.order:
            raise ValueError("address outside host")
        ans = 0
        for i in sites(mask):
            ans ^= self.columns[i]
        return ans

    def phase_bit(self, syndrome):
        """The switch uses the low layer bits only. No preimage is found."""
        if syndrome < 0 or syndrome.bit_length() > self.seed_bits:
            raise ValueError("invalid syndrome length")
        count = digit = 0
        for i in range(self.length-1):
            digit ^= (syndrome >> i) & 1
            count += digit
        return int(2*count > self.length)

    def representative(self, syndrome):
        """Optional full decoder for zero and unit tags."""
        n = self.length
        if self.tags != (0, *(1 << j for j in range(len(self.tags)-1))):
            raise ValueError("this full decoder requires the unit alphabet")
        digit = self.phase_bit(syndrome)
        layers = []
        for i in range(n):
            if digit:
                layers.append(i)
            digit ^= (syndrome >> i) & 1
        tags = [1+j for j in sites(syndrome >> (n-1))]
        while len(layers) < len(tags):
            layers.extend((0, 0))
        if len(layers) > self.t:
            return None
        tags.extend([0]*(len(layers)-len(tags)))
        result = 0
        for tag, layer in zip(tags, layers, strict=True):
            result ^= 1 << (tag*n+layer)
        assert self.syndrome(result) == syndrome
        return result

    def file(self, seed, side):
        return sum(parity(seed & col) << i for i, col in enumerate(self.columns)) ^ (self.offset*side)

    def cut_words(self):
        """Opposite signs with the same syndrome at the first illegal delay."""
        first = (1 << self.t)-1
        second = ((1 << self.length)-1) ^ first
        assert self.syndrome(first) == self.syndrome(second)
        assert parity(self.offset & first) != parity(self.offset & second)
        return first, second


def tagged_program(ring, mask):
    """A running parity on zero-tag columns and a private echo at every other site."""
    from two_unmeasured_sat_names_in_a_parsimonious_prism import GuardedExactOne, compile_exact_one_prism
    rows = [(1, 1, -1)]
    for i in range(ring.order):
        previous = i+1 if i < ring.length else 1
        rows.append((-previous if (mask >> i) & 1 else previous, 1, -i-2))
    return compile_exact_one_prism(GuardedExactOne(ring.order+1, tuple(rows), ring.length+1))
