"""Merge raw coordinates while preserving every surviving Walsh degree of a ternary loss."""

from collections import Counter

from affine_orbit_tests_for_native_pair_merges import coordinate_solver, echelon, insert
from reprinting_ordinary_loss_at_binary_rank import OrdinaryRankPrint, _compact_rows, gather, scatter
from sampling_separable_native_loss import active_bits


def mergeable_pair(directions, width):
    """Find two nonincident sites whose unit vectors differ modulo the frequency span."""
    directions = tuple(directions)
    rows = echelon(directions)
    syndromes = []
    for i in range(width):
        if i in rows:
            remainder = 0
            for j in active_bits(rows[i] ^ (1 << i)):
                remainder ^= syndromes[j]
            syndromes.append(remainder)
        else:
            syndromes.append(1 << i)
    neighbors = [0]*width
    for mask in directions:
        for i in active_bits(mask):
            neighbors[i] |= mask
    for i in range(width):
        for j in range(i+1, width):
            if syndromes[i] != syndromes[j] and not neighbors[i] & (1 << j):
                return i, j
    return None


def _merge_mask(mask, i, j):
    """Identify old input bits i,j, then remove position j from the numbering."""
    if mask & (1 << j):
        mask ^= (1 << i) | (1 << j)
    below = (1 << j)-1
    return (mask & below) | ((mask >> 1) & ~below)


class MergedProfilePrint(OrdinaryRankPrint):
    """A same-row-count proper print on g ≤ r+floor(log2(g+1)) live sites, plus padding."""

    def __init__(self, rows, *, names=None):
        super().__init__(rows, names=names)
        self.preserve_profile = True
        clusters = [1 << v for v in self.union]
        projected = {old: gather(old, self.union) for old in self.spectrum}
        while True:
            pair = mergeable_pair(projected.values(), len(clusters))
            if pair is None:
                break
            i, j = pair
            clusters[i] |= clusters.pop(j)
            projected = {old: _merge_mask(mask, i, j) for old, mask in projected.items()}
        self.clusters = tuple(clusters)
        self.base_width = len(clusters)
        self.width = max(3, self.base_width) if self.original else 0
        assert (1 << (self.base_width-self.rank))-1 <= self.base_width
        self.layers = [Counter() for _ in range(4)]
        for old, weight in self.spectrum.items():
            mask = projected[old]
            assert mask.bit_count() == old.bit_count()
            self.layers[mask.bit_count()][mask] += weight
        target_names = {v+1: i+1 for i, cluster in enumerate(clusters) for v in active_bits(cluster)}
        self.rows = _compact_rows(self.original, target_names, self.width)

        # Each compact cluster's column is the sum of its original columns.
        # An independent column set in each space encodes the same r syndromes.
        self.compact_basis = tuple(projected[old] for old in self.basis)
        columns = [self._syndrome(cluster) for cluster in clusters]
        pivots = {}
        self.compact_pivots = [i for i, col in enumerate(columns) if insert(pivots, col)]
        assert len(self.compact_pivots) == self.rank
        self.compact_coordinates = coordinate_solver([columns[i] for i in self.compact_pivots])
        selected = set(self.compact_pivots)
        self.compact_other = [i for i in range(self.width) if i not in selected]
        selected = set(self.section)
        old_other = [i for i in range(self.names) if i not in selected]
        self.held = old_other[:len(self.compact_other)]
        self.free = old_other[len(self.compact_other):]
        self.padding = [old for old, new in zip(self.held, self.compact_other) if new >= self.base_width]

    def _compact_syndrome(self, word):
        return sum(((word & row).bit_count() % 2) << j for j, row in enumerate(self.compact_basis))

    def compress(self, word):
        if type(word) is not int or not 0 <= word < 1 << self.names:
            raise ValueError("original word outside its declared names")
        other = scatter(gather(word, self.held), self.compact_other)
        target = self._syndrome(word) ^ self._compact_syndrome(other)
        compact = other | scatter(self.compact_coordinates(target), self.compact_pivots)
        return compact, gather(word, self.free)

    def lift(self, compact, free=0):
        if type(compact) is not int or not 0 <= compact < 1 << self.width:
            raise ValueError("compact word outside its declared names")
        if type(free) is not int or not 0 <= free < 1 << len(self.free):
            raise ValueError("free index outside this named fiber")
        other = scatter(gather(compact, self.compact_other), self.held) | scatter(free, self.free)
        target = self._compact_syndrome(compact) ^ self._syndrome(other)
        return other | scatter(self.coordinates(target), self.section)
