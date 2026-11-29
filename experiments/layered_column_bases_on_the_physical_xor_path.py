"""Two packed column bases, on a subspace and its quotient, for physical XOR evidence."""

from fractions import Fraction
from itertools import combinations
from math import comb, prod

import binary_column_base_packing as packing
from affine_physical_xor_path import local_interval, parity, retained_character_interval


def _xor_units(word, units):
    result = 0
    for j in packing.set_bits(word):
        result ^= units[j]
    return result


class LayeredBasisEnvelope:
    """Exact mixture in the original dual coordinates. Missing column names denote zeros."""

    def __init__(self, columns, rank, internal, eta):
        self.eta = Fraction(eta)
        self.internal = frozenset(internal)
        if not isinstance(rank, int) or rank < 0 or not 0 <= self.eta < 1:
            raise ValueError("expected a nonnegative rank and 0 <= eta < 1")
        if any(not isinstance(i, int) or i < 0 for i in self.internal):
            raise ValueError("internal column names must be nonnegative integers")
        if any(not isinstance(i, int) or i < 0 or not isinstance(v, int)
               or v < 0 or v.bit_length() > rank for i, v in columns.items()):
            raise ValueError("invalid named binary column")
        self.columns = {i: v for i, v in columns.items() if v}
        # First choose an ordered basis of the internal span, then extend it.
        span = packing.LinearBasis()
        basis = []
        def extend(names):
            for i in sorted(names):
                if span.insert(columns[i], len(basis)):
                    basis.append(columns[i])
        extend(columns.keys() & self.internal)
        r0 = len(basis)
        extend(columns.keys() - self.internal)
        if len(basis) != rank:
            raise ValueError("the named columns do not span the declared rank")
        self.rank = rank
        self.ranks = r0, rank-r0
        self.adapted_basis = tuple(basis)
        self._units = packing.dual_units(basis)
        self.coordinates = {i: span.reduce(v)[1] for i, v in columns.items()}
        inside = {i: c for i, c in self.coordinates.items() if i in self.internal and c}
        quotient = {i: c >> r0 for i, c in self.coordinates.items()
                    if i not in self.internal and c >> r0}
        layers = (inside, quotient)
        self.packings = tuple(packing.maximum_packing(cols, r)
                              for cols, r in zip(layers, self.ranks))
        self._envelopes = tuple(packing.BasisEnvelope(cols, r, result.bases, self.eta)
                                if r else None
                                for cols, r, result in zip(layers, self.ranks, self.packings))
        self.rates = tuple(env.rate if env else Fraction(0) for env in self._envelopes)
        self.normalizer = prod((1+x)**r for x, r in zip(self.rates, self.ranks))
        self.lower = prod((1-x)**r for x, r in zip(self.rates, self.ranks))
        # Each quotient basis has its own translation, even when its quotient
        # columns agree with another basis. Retain the original named columns.
        self._outer_blocks = tuple(tuple(self.coordinates[i] for i in block)
                                   for block in self.packings[1].bases)

    def _adapted_weight(self, prefix, suffix):
        inner, outer = self._envelopes
        weight = inner.weight(prefix) if inner else Fraction(1)
        if outer:
            word = prefix | (suffix << self.ranks[0])
            total = sum(outer.powers[sum(parity(word & column) for column in block)]
                        for block in self._outer_blocks)
            weight *= total / len(self._outer_blocks)
        return weight

    def weight(self, dual):
        """Unnormalized weight of an original dual word, dominating eta**|dual A|."""
        if not isinstance(dual, int) or dual < 0 or dual.bit_length() > self.rank:
            raise ValueError("dual word exceeds the row rank")
        word = sum(parity(dual & v) << j for j, v in enumerate(self.adapted_basis))
        r0 = self.ranks[0]
        return self._adapted_weight(word & ((1 << r0)-1), word >> r0)

    def _center(self, prefix, block, units):
        """Suffix giving zero responses on this particular translated quotient basis."""
        center = 0
        for column, unit in zip(block, units):
            if parity(prefix & column):
                center ^= unit
        return center

    def propose(self, rng):
        """Draw an original dual with probability weight(dual)/normalizer."""
        inner, outer = self._envelopes
        prefix = inner.propose(rng)[0] if inner else 0
        suffix = 0
        if outer:
            j = rng.randrange(len(outer.units))
            units = outer.units[j]
            suffix = self._center(prefix, self._outer_blocks[j], units)
            prob = outer.rate/(1+outer.rate)
            for unit in units:
                if packing.coin(prob, rng):
                    suffix ^= unit
        dual = _xor_units(prefix | (suffix << self.ranks[0]), self._units)
        return dual, self._adapted_weight(prefix, suffix)

    def _suffix_words(self, prefix, height):
        r1 = self.ranks[1]
        if height == r1:
            yield from range(1 << r1)
            return
        seen = set()
        for block, units in zip(self._outer_blocks, self._envelopes[1].units):
            center = self._center(prefix, block, units)
            for size in range(height+1):
                for chosen in combinations(units, size):
                    word = center
                    for unit in chosen:
                        word ^= unit
                    if word not in seen:
                        seen.add(word)
                        yield word

    def retained_words(self, heights):
        """All duals light on some basis in each layer, including the zero dual."""
        h0, h1 = heights
        if any(not isinstance(h, int) or not 0 <= h <= r
               for h, r in zip((h0, h1), self.ranks)):
            raise ValueError("each cutoff must be between zero and its layer rank")
        inner = self._envelopes[0]
        def prefixes():
            yield 0
            if inner:
                yield from inner.light_words(h0)
        for prefix in prefixes():
            for suffix in self._suffix_words(prefix, h1):
                yield _xor_units(prefix | (suffix << self.ranks[0]), self._units)


def layered_fourier_budget(envelope, epsilon):
    """Return two heights, an absolute discarded mass bound, count bound and mass floor."""
    epsilon = Fraction(epsilon)
    if not 0 < epsilon <= 1:
        raise ValueError("relative accuracy must be in (0,1]")
    heights = []
    tails = []
    counts_at_zero = []
    counts_at_shift = []
    for r, rate, packing_result in zip(envelope.ranks, envelope.rates, envelope.packings):
        terms = [comb(r, j)*rate**j for j in range(r+1)]
        other_mass = envelope.normalizer / (1+rate)**r
        allowance = epsilon*envelope.lower / (128*other_mass)
        height = r
        tail = Fraction(0)
        while height and tail+terms[height] <= allowance:
            tail += terms[height]
            height -= 1
        heights.append(height)
        tails.append(tail*other_mass)
        # All unshifted bases share their weight-zero word. For a nonzero
        # prefix, translated quotient bases can have distinct centers.
        copies = len(packing_result.bases)
        ball = sum(comb(r, j) for j in range(height+1))
        counts_at_zero.append(min(1 << r, 1+copies*(ball-1)))
        counts_at_shift.append(min(1 << r, max(1, copies*ball)))
    count = counts_at_zero[1]+(counts_at_zero[0]-1)*counts_at_shift[1]
    return tuple(heights), sum(tails), count, envelope.lower


def layered_fourier_interval(system, envelope, epsilon, pin_interval):
    """Enclose the affine mass using local pin intervals and the layered character cap."""
    epsilon = Fraction(epsilon)
    heights, tail, count, lower = layered_fourier_budget(envelope, epsilon)
    if system.rank != envelope.rank or system.columns != envelope.columns:
        raise ValueError("envelope must be built for this system's columns")
    if not system.consistent:
        return Fraction(0), Fraction(0)
    if not system.rank:
        return pin_interval(0, 0, epsilon)
    words = (word for word in envelope.retained_words(heights) if word)
    return retained_character_interval(system, envelope.eta, epsilon, pin_interval,
                                       words, tail, count, lower)


def path_envelope(path, internal=None):
    """Use a supplied set of path-edge indices, or find the internal flat from the matrix."""
    if internal is None:
        from dense_flat_in_binary_evidence import discover_dense_flat
        internal = discover_dense_flat(path.system.columns, path.system.rank, path.eta)
    internal = frozenset(internal)
    if any(not isinstance(i, int) or not 0 <= i < len(path.edges) for i in internal):
        raise ValueError("internal indices must name physical edges")
    return LayeredBasisEnvelope(path.system.columns, path.system.rank, internal, path.eta)


def prepare_layered_sampler(path, internal=None):
    """Prepare an exact draw of the original named physical bits and colors."""
    return path.prepare_sampler('layered', internal=internal)


def layered_count_interval(path, internal=None, epsilon=Fraction(1, 10)):
    """Enclose the complete unnormalized physical mass for the affine observation."""
    epsilon = Fraction(epsilon)
    if not 0 < epsilon <= 1:
        raise ValueError("relative accuracy must be in (0,1]")
    if not path.system.consistent:
        return Fraction(0), Fraction(0)
    if not path.system.rank and internal is None:
        return local_interval(path.local.stage, epsilon)
    envelope = path.layered_envelope if internal is None else path_envelope(path, internal)
    return layered_fourier_interval(
        path.system, envelope, epsilon,
        lambda mask, bits, err: local_interval(path.stage_at(mask, bits), err))
