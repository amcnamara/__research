"""Price ordinary and not-all-equal losses for one named exterior of a balanced SAT print."""

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from functools import cache
from math import comb

from exterior_pair_waves_before_pivot_repair import role_rows
from recovering_signed_five_row_paths import recover_printed_junctions
from scoring_pivot_words_from_comparison_histograms import comparison_count
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word


@cache
def reversal_or_cost(a, b):
    """Ordinary minimum averaged over one independent exterior-literal reversal per row."""
    count = sum(comb(a, i) * comb(b, j) * min(i, j)
                for i in range(a + 1) for j in range(b + 1))
    return Fraction(count, 2 ** (a + b))


@cache
def reversal_nae_cost(k):
    """Minimum number of monochromatic rows after orienting their common pivot."""
    return Fraction(sum(comb(k, i) * min(i, k - i) for i in range(k + 1)), 2**k)


@dataclass
class ExteriorPrice:
    word: dict
    odd_word: dict
    failed_rows: int
    missed_oppositions: int
    equal_counts: Counter

    @property
    def rows(self):
        return 30 * self.equal_counts.total()

    @property
    def parity_bias(self):
        return Fraction(sum(weight * 2 * abs(a - b)
                            for (a, b), weight in self.equal_counts.items()), self.rows)

    @property
    def comparison_error(self):
        return Fraction(sum(weight * comparison_count(a, b)
                            for (a, b), weight in self.equal_counts.items()),
                        225 * self.equal_counts.total())

    @property
    def orbit_losses(self):
        ordinary = sum(weight * reversal_or_cost(a, b)
                       for (a, b), weight in self.equal_counts.items())
        nae = sum(weight * reversal_nae_cost(a + b)
                  for (a, b), weight in self.equal_counts.items())
        return ordinary, nae


def price_exterior(rows, exterior):
    """Optimize the actual pivot bits at fixed received exterior names and count both costs."""
    rows = tuple(map(tuple, rows))
    names = {abs(lit) for row in rows for lit in row}
    if not exterior.keys() <= names or any(bit not in (0, 1) for bit in exterior.values()):
        raise ValueError("expected Boolean values on received exterior sites")
    groups = role_rows(rows, names - exterior.keys())
    word, odd_word = dict(exterior), dict(exterior)
    histogram = Counter()
    ordinary = nae = 0
    for pivot, star in groups.items():
        equal, false = [0, 0], [0, 0]
        for p, left, right in star:
            x = exterior[abs(left)] ^ (left < 0)
            y = exterior[abs(right)] ^ (right < 0)
            equal[p < 0] += x == y
            false[p < 0] += x == y == 0
        a, b = equal
        i, j = false
        histogram[a, b] += 1
        word[pivot] = int(i > j)
        odd_word[pivot] = word[pivot] if a == b else int(a > b)
        ordinary += min(i, j)
        nae += min(i + b - j, a - i + j)
    return ExteriorPrice(word, odd_word, ordinary, nae, histogram)


def complete_printed_exterior(printed, exterior):
    """Complete the supplied physical exterior without reversing any of its named bits."""
    printed = tuple(map(tuple, printed))
    source, decorated, mapping = recover_printed_junctions(printed, source_hints=exterior)
    sites = {abs(lit) for row in source for lit in row}
    raw = {v: exterior[abs(mapping[v])] ^ (mapping[v] < 0)
           for v in sites if abs(mapping[v]) in exterior}
    if len(raw) != len(exterior):
        raise ValueError("some supplied names do not occur on the recovered exterior")
    price = price_exterior(source, raw)
    word = _physical_word(printed, source, decorated, mapping, price.word, price.failed_rows)
    return word, price
