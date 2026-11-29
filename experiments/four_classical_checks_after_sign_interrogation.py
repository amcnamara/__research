"""Four classical candidate checks after coherent interrogation of a printed tag."""

from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, permutations
from math import comb, factorial, prod

from coherent_sign_reads_for_a_hidden_witness import TagInterrogation
from one_hidden_witness_and_latin_source_operations import OutlierCorrection, outlier_word


class PivotPadding:
    """Address a fixed printed pivot on every idle phase-query slot."""

    def __init__(self, oracle, pivot):
        self.oracle, self.pivot = oracle, pivot

    def phase_layer(self, state, addresses):
        self.oracle.phase_layer(state, {mask: i if i >= 0 else self.pivot
                                        for mask, i in addresses.items()})


class CoordinateFaceChecks(OutlierCorrection):
    """Interrogate an ordinary or pivot-relative prefix and test each suffix."""

    def __init__(self, base_sites, cells, witness_count, reads, free_bits, *, folded=False):
        if not 1 <= free_bits <= cells:
            raise ValueError("the suffix must occupy at least one printed cell")
        super().__init__(base_sites, cells, witness_count, reads, 1 << free_bits)
        self.prefix_bits = cells-free_bits
        self.circuit = (TagInterrogation(self.prefix_bits, min(reads, self.prefix_bits))
                        if self.prefix_bits else None)
        self.coverage = self.circuit.hit if self.circuit else F(1)
        self.folded = folded
        self.probes = 1 << free_bits
        self.identify = self.coverage == 1

    def query_oracle(self, oracle):
        return PivotPadding(oracle, self.prefix_bits) if self.folded else oracle

    def inspect(self, oracle, point_test, rng):
        prefix = self.circuit.measure(self.query_oracle(oracle), rng) if self.circuit else 0
        first = rng.randrange(self.probes)
        for i in range(self.probes):
            suffix = (first+i) % self.probes
            tag = prefix | (suffix << self.prefix_bits)
            if self.folded and suffix & 1:
                tag ^= (1 << self.prefix_bits)-1
            candidate = outlier_word(self.base_sites, self.cells, tag)
            if point_test(candidate):
                return candidate
        return None


class FourCheckedTags(CoordinateFaceChecks):
    """Interrogate an ordinary or pivot-relative prefix, then test its four completions."""

    def __init__(self, base_sites, cells, witness_count, reads, *, folded=False):
        super().__init__(base_sites, cells, witness_count, reads, 2, folded=folded)


def four_hit(cells, reads):
    if cells < 2 or not 0 <= reads <= cells:
        raise ValueError("supply at least two sites and a valid coherent-query budget")
    remaining = cells-2
    return F(sum(comb(remaining, j) for j in range(min(reads, remaining)+1)), 1 << remaining)


def first_zero_budget(cells, witness_count, checks):
    if cells < 2 or witness_count < 2 or checks not in (1, 4):
        raise ValueError("supply a positive witness family and one or four checks")
    remaining = cells - (2 if checks == 4 else 0)
    volume = 0
    for j in range(remaining+1):
        volume += comb(remaining, j)
        if witness_count*volume >= 1 << remaining:
            return j


def column_actions():
    """Reorder four tags, then translate the new first tag to zero."""
    actions = []
    for order in permutations(range(4)):
        action = []
        for pattern in range(8):
            column = (0, *(pattern >> i & 1 for i in range(3)))
            base = column[order[0]]
            action.append(sum((column[j]^base) << i for i, j in enumerate(order[1:])))
        actions.append(tuple(action))
    return tuple(actions)


def words_from_counts(counts):
    words = [0]*4
    offset = 0
    for pattern, count in enumerate(counts):
        mask = ((1 << count)-1) << offset
        for i in range(3):
            if pattern >> i & 1:
                words[i+1] |= mask
        offset += count
    return tuple(words)


def four_list_orbits(cells):
    """All distinct four-point lists modulo cube translations and coordinate permutations."""
    actions = column_actions()
    seen = set()
    for multiset in combinations_with_replacement(range(8), cells):
        counts = tuple(multiset.count(i) for i in range(8))
        if counts in seen:
            continue
        orbit = {tuple(counts[i] for i in action) for action in actions}
        seen.update(orbit)
        words = words_from_counts(counts)
        if len(set(words)) < 4:
            continue
        ordered = (1 << cells)*len(orbit)*factorial(cells)//prod(factorial(a) for a in counts)
        assert ordered % 24 == 0
        yield words, ordered//24


def compressed_projection(cells, reads, tags):
    """Integer numerator of the four-site Walsh projector, denominator 2^cells."""
    scheme = TagInterrogation(cells, reads)
    kernel = [scheme.kernel(d) for d in range(cells+1)]
    return tuple(tuple(kernel[(x^y).bit_count()] for y in tags) for x in tags)


def rectangle_blocks(tags):
    """Free block sizes for a four-word rectangle; zero sizes indicate another shape."""
    if len(set(tags)) != 4:
        raise ValueError("four distinct tags are required")
    a, b, c, d = tags
    if a^b^c^d:
        return ()
    diffs = [a^b, a^c, a^d]
    for x, y in combinations(diffs, 2):
        if not x & y:
            return tuple(sorted((x.bit_count(), y.bit_count())))
    return ()


def maximizing_list(cells, reads, tags):
    """Equality classification for the four-point inequality."""
    if not 0 <= reads <= cells or len(set(tags)) != 4 or any(t not in range(1 << cells) for t in tags):
        raise ValueError("supply four distinct tags and an indexed-read cap on their cube")
    if reads == 0 or reads >= cells-1:
        return True
    blocks = rectangle_blocks(tags)
    if reads == cells-2:
        return bool(blocks)
    return blocks in ((1, 1), (1, cells-1))


def principal_minors(matrix):
    """All principal minors grouped by size, including the empty minor."""
    groups = [(1,)]
    for size in range(1, 5):
        group = []
        for indices in combinations(range(4), size):
            total = 0
            for ordered in permutations(indices):
                inversions = sum(a > b for a, b in combinations(ordered, 2))
                term = prod(matrix[u][v] for u, v in zip(indices, ordered))
                total += -term if inversions % 2 else term
            group.append(total)
        groups.append(tuple(group))
    return groups


def characteristic(matrix):
    return tuple((-1)**j*sum(group) for j, group in enumerate(principal_minors(matrix)))


def eigen_intervals(characteristic_coefficients, cells, bits=12):
    """Enclose all four eigenvalues of the normalized projection by exact integer signs."""
    scale = 1 << bits
    top = (1 << cells)*scale
    degree = len(characteristic_coefficients)-1
    coefficients = [c*scale**j for j, c in enumerate(characteristic_coefficients)]

    def above(numerator):
        # Descartes counts strictly positive roots exactly for a real-rooted
        # polynomial. Shift by the probe and omit zeros (including exact roots).
        signs = []
        for power in reversed(range(degree+1)):
            v = sum(coefficients[j]*comb(degree-j, power)*numerator**(degree-j-power)
                    for j in range(degree-power+1))
            if v:
                signs.append(v > 0)
        return sum(a != b for a, b in zip(signs, signs[1:]))

    intervals = []
    for rank in range(degree):
        lo, hi = 0, top
        while hi-lo > 1:
            mid = (lo+hi)//2
            if above(mid) > rank:
                lo = mid
            else:
                hi = mid
        intervals.append((F(lo, top), F(hi, top)))
    return tuple(intervals)
