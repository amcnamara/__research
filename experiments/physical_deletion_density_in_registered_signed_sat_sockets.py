"""Evaluate the deletion bound and transport a numbered word through the signed socket stage."""

from bisect import bisect_left
from collections import Counter
from fractions import Fraction

from exact_exterior_sign_balance_on_the_complete_pivot_reduction import (
    BASE_ERROR, DEGREE, connect_and_complement, log_bounds,
)
from numbering_and_sibling_pairs_on_both_native_sat_printers import record_source
from supported_signed_triangles_in_both_folded_sat_banks import switched_triangle_source


def retained_base():
    fixture = switched_triangle_source(117, one_clique=True, copies=1, trap_rounds=2,
                                       bank_choices=(0, 0, 0, 1, 1, 1))
    frames = tuple(tuple(v for _, a, b in fixture.rows[i:i+30] for v in (a, b))
                   for i in range(0, len(fixture.rows), 30))
    actual = connect_and_complement(frames[::2], 2*31**2*BASE_ERROR.denominator,
                                    complete_connectors=True)
    if frames != actual or len(frames) != 32:
        raise ArithmeticError("the registered connected-star preparation changed the retained base")
    return fixture, frames


def lower_rate():
    """A rigorous lower bound on the exponent per U/D, before the six mode factors."""
    _, upper_two = log_bounds(Fraction(2))
    lower_three, _ = log_bounds(Fraction(3))
    return 35*Fraction(255, 256) - Fraction(353, 4)*upper_two + 24*lower_three


class SocketBlockWord:
    """Random-access native bits on every actual socket layout of the retained frames.

    Reconstruct a pair from the original numbered base first. All clones of the same
    base site inherit its bit. A private address uses its own base row's private bit.
    """

    def __init__(self, rows, base_word, repetitions, copies, degree, decorated):
        if repetitions < 1 or copies < 1 or degree < 2 or degree % 2:
            raise ValueError("expected positive frame multiplicities and a positive even degree")
        source = record_source(rows)
        self.pivots = tuple(s.pivot for s in source.stars)
        if len(self.pivots) != 32:
            raise ValueError("expected the 32 complemented retained frames")
        self.word = base_word
        self.repetitions = repetitions
        self.copies = copies
        self.width = 13 if decorated else 10
        counts = Counter(v for _, a, b in rows for v in (a, b))
        self.names = sorted({abs(v) for v in counts})
        self.ends = []
        total = 0
        for v in self.names:
            if counts[v] != counts[-v]:
                raise ValueError("a retained exterior type has unequal sign counts")
            count, remainder = divmod(2 * counts[v] * repetitions * copies, degree)
            if remainder or not count:
                raise ValueError("a retained cloud has nonintegral or empty size")
            total += count
            self.ends.append(total)
        self.exterior_count = total
        self.pivot_count = len(self.pivots) * repetitions * copies
        self.anchor = self.exterior_count + self.pivot_count + 1
        self.base_anchor = self.pivots[-1] + 1
        self.size = self.anchor + self.width * 30 * self.pivot_count

    def base_frame(self, pivot_index):
        frame = pivot_index // self.copies
        return 2 * (frame // (2*self.repetitions)) + frame % 2

    def bit(self, address):
        if not 1 <= address <= self.size:
            raise IndexError("outside the numbered native print")
        if address <= self.exterior_count:
            return self.word[self.names[bisect_left(self.ends, address)]]
        if address < self.anchor:
            pivot = address - self.exterior_count - 1
            return self.word[self.pivots[self.base_frame(pivot)]]
        if address == self.anchor:
            return self.word[self.base_anchor]
        raw_index, slot = divmod(address - self.anchor - 1, self.width)
        pivot, row = divmod(raw_index, 30)
        base_row = 30 * self.base_frame(pivot) + row
        return self.word[self.base_anchor + 1 + self.width*base_row + slot]
