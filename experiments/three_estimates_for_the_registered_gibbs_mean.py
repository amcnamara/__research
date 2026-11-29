"""Three public numerical candidates and two nonadaptive loss decisions at native precision."""

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import combinations, product
from math import floor

from affine_orbit_tests_for_native_pair_merges import echelon
from intersecting_physical_queries_on_sat_restrictions import printed_restriction
from recover_old_clauses_from_robust_reprints import decode_native
from three_gibbs_levels_on_adjacent_sat_restrictions import (
    ACCURACY, EDIT_RADIUS, ThreeLevelPrint, scaled_share_band, weighted_gap_print,
)


BIAS = F(2387, 5000)
LINEAR = ((1 - BIAS)**3 - BIAS**3) / 3
TEMPERATURES = (224, 192, 160)
THERMAL = sum((F(2, 2*w - 15) for w in TEMPERATURES), F(0)) / len(TEMPERATURES)
TAIL = F(1, 76 * (1 << 76)) + F(8192, 1 << 160)
FAR = F(3, 32)
SLOPE = 2 - THERMAL * F(65, 3)
SIBLING_SHARES = (0, 43, 85, 128)
SIBLING_BITS = ((1, 1), (0, 1), (1, 0), (0, 0))


class FourLevelPrint(ThreeLevelPrint):
    """Sibling readout with two old minimum bands inside the perfect/far gap."""
    def thresholds(self, decorated):
        n = self.row_count(decorated)
        return tuple((4*self.gates + F(i+j, 1024)*self.body_rows) / n
                     for i, j in zip(SIBLING_SHARES, SIBLING_SHARES[1:]))

    def symbol(self, mean, decorated):
        return sum(mean >= cut for cut in self.thresholds(decorated))

    def estimates(self, decorated, edit_fraction=EDIT_RADIUS):
        """Midpoints for this public four-level construction at its actual density."""
        n = self.row_count(decorated)
        bands = [scaled_share_band(F(j, 128), F(self.old_rows, self.body_rows),
                                   F(n, self.old_rows), 0, edit_fraction) for j in SIBLING_SHARES]
        return tuple((4*self.gates + self.body_rows*(lo+hi)/2)/n for lo, hi in bands)


def unpromised_sibling_query(clauses, variables, prefix, gap_compiler):
    if len(prefix) >= variables:
        raise ValueError("the requested restriction must have two children")
    blocks = [gap_compiler(printed_restriction(clauses, variables, tuple(prefix)+(b,))) for b in (0, 1)]
    return weighted_gap_print(*blocks, (43, 85), FourLevelPrint)


@dataclass(frozen=True)
class MeanList:
    intervals: tuple
    thresholds: tuple

    @property
    def estimates(self):
        return tuple((lo + hi) / 2 for lo, hi in self.intervals)

    def select(self, answers):
        lo, hi = answers
        if lo not in (0, 1) or hi not in (0, 1) or lo > hi:
            raise ValueError("inconsistent nested threshold answers")
        return self.estimates[2 - int(lo) - int(hi)]


def mean_list(rows, gates, positives, damage=0):
    """gates and positives are exact counts or the two certified fractional estimates."""
    if type(rows) is not int or rows <= 0 or type(damage) is not int or not 0 <= damage <= rows * EDIT_RADIUS:
        raise ValueError("invalid row count or edit allowance")
    m = (F(gates) - positives) / 2
    if m <= 0:
        raise ValueError("expected a nonempty old source")
    offset = 4 * F(gates)
    lower = FAR * m - F(2*damage, 3)
    upper = BIAS**3 * m + LINEAR * positives + F(2*damage, 3)
    split = (2*lower + SLOPE*upper) / (2 + SLOPE)
    pad = 3 * THERMAL * m + 6 * damage + TAIL * rows
    intervals = (
        (offset - F(5*damage, 4), offset + THERMAL*m + 5*damage + TAIL*rows),
        (offset + 2*lower, offset + SLOPE*split + pad),
        (offset + 2*split, offset + SLOPE*upper + pad),
    )
    thresholds = (floor(offset + FAR*m), floor(offset + 2*split))
    if thresholds[0] > thresholds[1] or any(not 0 <= hi-lo < 2*ACCURACY*rows for lo, hi in intervals):
        raise ValueError("inventory is outside the certified range")
    return MeanList(tuple((lo / rows, hi / rows) for lo, hi in intervals), thresholds)


def anonymous_clean_mean_list(clauses):
    source = decode_native(clauses)
    positives = source.gates - 2 * len(source.clauses)
    return mean_list(source.printed_rows, source.gates, positives)


def block_size_from_order(rows, read_row):
    """Identify the registered microscopic block width, tolerating the full edit budget."""
    candidates = []
    for width in (19, 25):
        if rows % (16 * width):
            continue
        matches = 0
        for i in range(0, rows, width):
            first, second = read_row(i), read_row(i+1)
            matches += (first[0] == -second[0] and first[1] == -second[1] and first[2] == second[2])
        if 50 * matches >= 49 * (rows // width):
            candidates.append(width)
    if len(candidates) != 1:
        raise ValueError("no unique numbered microscopic block width")
    return candidates[0]


def numbered_group_counts(group, width, read_row):
    """Signed counts at slots (0,5) and (3,6), respectively, in one group of sixteen."""
    stride = 5 if width == 19 else 7
    sums = [0, 0]
    for slot in range(16):
        start = (16*group + slot) * width
        negatives = sum(read_row(start + j*stride)[2] < 0 for j in range(3))
        sums[(slot // 4) % 2] += int(negatives % 2 == 0)
    return tuple(sums)


def numbered_mean_list(rows, read_row, damage=None, width=None):
    """Use the received numbered clauses alone. By default charge every permitted edit."""
    if width is None:
        width = block_size_from_order(rows, read_row)
    if width not in (19, 25) or rows % (16 * width):
        raise ValueError("invalid numbered block inventory")
    gate_marks = positive_marks = 0
    for group in range(rows // (16 * width)):
        a, b = numbered_group_counts(group, width, read_row)
        gate_marks += a
        positive_marks += b
    bound = floor(rows * EDIT_RADIUS) if damage is None else damage
    return mean_list(rows, F(gate_marks, 16), F(positive_marks, 8), bound)


def walsh_loss(clauses):
    """Nonconstant signed Fourier coefficients of eight times the old loss."""
    names = sorted({abs(v) for row in clauses for v in row})
    site = {v: 1 << j for j, v in enumerate(names)}
    coefficients = Counter()
    for row in clauses:
        if len(row) != 3 or len(set(map(abs, row))) != 3 or 0 in row:
            raise ValueError("old clauses must be proper signed triples")
        for width in (1, 2, 3):
            for part in combinations(row, width):
                mask = sum(site[abs(v)] for v in part)
                coefficients[mask] += (-1)**sum(v < 0 for v in part)
    return {mask: value for mask, value in coefficients.items() if value}


def entropy_charge(clauses, minimum):
    rank = len(echelon(walsh_loss(clauses)))
    return min(len(clauses) - minimum, rank) + F(7*minimum, 3)


def microscopic_sat_queries(clauses, thresholds):
    """Two ordinary SAT formulas; their common binary counter has linear many gates."""
    original = tuple(tuple(c) for c in clauses)
    fresh = max((abs(v) for c in original for v in c), default=0) + 1
    common = []
    column = []
    for row in original:
        failure = fresh
        fresh += 1
        common.extend((-failure, -literal) for literal in row)
        common.append((failure, *row))
        column.append(failure)
    binary = []
    while column:
        carries = []
        while len(column) >= 2:
            # Reserve a two-input half adder for the last two bits of this weight.
            inputs = tuple(column.pop() for _ in range(min(3, len(column))))
            low, high = fresh, fresh + 1
            fresh += 2
            for values in product((0, 1), repeat=len(inputs)):
                excluded = tuple(-v if bit else v for v, bit in zip(inputs, values))
                count = sum(values)
                common.append((*excluded, low if count % 2 else -low))
                common.append((*excluded, high if count >= 2 else -high))
            column.append(low)
            carries.append(high)
        binary.append(column.pop())
        column = carries
    def compare(limit):
        if limit < 0:
            return ((),)
        if limit >= len(original):
            return ()
        return tuple((-bit, *(v if not (limit >> h & 1) else -v
                              for h, v in enumerate(binary[j+1:], j+1)))
                     for j, bit in enumerate(binary) if not (limit >> j & 1))
    base = tuple(common)
    return tuple(base + compare(bound) for bound in thresholds)
