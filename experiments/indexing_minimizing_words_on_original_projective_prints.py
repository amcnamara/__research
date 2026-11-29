"""Access any coordinate of a complete minimizing private filling in the original canonical order."""

from functools import cache

from projective_line_native_profiles import ProjectiveLines
from sampling_signed_projective_line_quartets import complete_minimum_source_word


def line_at(order, index):
    if order < 4 or order & (order - 1) or not 0 <= index < (order - 1) * (order - 2) // 6:
        raise ValueError("invalid binary projective line address")
    for k in range(order.bit_length() - 2):
        span = 1 << k
        per_point = order // 2 - span
        block = span * per_point
        if index < block:
            offset, rank = divmod(index, per_point)
            upper, low = divmod(rank, span)
            a, b = span + offset, 2*span*(1 + upper) + low
            return a, b, a ^ b
        index -= block
    raise ArithmeticError("line enumeration did not cover the requested address")


@cache
def conditional_word(joined, decorated, sign, pattern):
    geometry = ProjectiveLines(4 if joined else 2)
    target = geometry.stars[3] if sign else 0
    candidates = (pattern | (rest << 3) for rest in range(1 << (geometry.points - 3)))
    filling = min(candidates, key=lambda word: (geometry.syndrome(word) ^ target).bit_count())
    sources = {i: (filling >> (i - 1)) & 1 for i in range(1, geometry.order)}
    return complete_minimum_source_word(geometry.raw_rows(target), decorated, sources)


class IndexedNativeMinimum:
    def __init__(self, order, sign_at, port_bit, *, joined, decorated):
        if order < 4 or order & (order - 1):
            raise ValueError("the outer projective order must be a power of two")
        self.order, self.sign_at, self.port_bit = order, sign_at, port_bit
        self.joined, self.decorated = joined, decorated
        self.lines = (order - 1) * (order - 2) // 6
        self.raw_per_line = 140 if joined else 4
        self.private_per_line = self.raw_per_line * (13 if decorated else 10)
        self.anchor = order + (12 * self.lines if joined else 0)
        self.variables = self.anchor + self.lines * self.private_per_line
        self.clauses = self.lines * self.raw_per_line * (25 if decorated else 19)

    def local(self, index):
        line = line_at(self.order, index)
        pattern = sum(self.port_bit(a) << i for i, a in enumerate(line))
        return conditional_word(self.joined, self.decorated, self.sign_at(*line), pattern)

    def __getitem__(self, site):
        if type(site) is not int or not 1 <= site <= self.variables:
            raise KeyError(site)
        if site < self.order:
            return self.port_bit(site)
        if site == self.anchor:
            return 0
        if site < self.anchor:
            line, offset = divmod(site - self.order, 12)
            return self.local(line)[4 + offset]
        line, offset = divmod(site - self.anchor - 1, self.private_per_line)
        local_anchor = 16 if self.joined else 4
        return self.local(line)[local_anchor + 1 + offset]
