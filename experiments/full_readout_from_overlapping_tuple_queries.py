"""Finite Fourier calculations for interrogating a canonical hidden tuple table."""

from itertools import combinations, product
from math import prod, sqrt

import numpy as np


class TupleInterrogation:
    def __init__(self, tables):
        self.tables = tables
        self.sites = tables.variables
        self.q = tables.alphabet
        self.shape = (self.q,) * len(self.sites)
        self.size = prod(self.shape)
        self.words = tuple(product(range(self.q), repeat=len(self.sites)))
        self.position = {site: j for j, site in enumerate(self.sites)}
        self.entries = tuple((tuple(self.position[v] for v in tables.scopes[g]), tuple(values))
                             for g, values in tables.entries)

    def sign(self, word, pattern):
        parity = 0
        for address in pattern:
            sites, values = self.entries[address]
            parity ^= all(word[j] == value for j, value in zip(sites, values, strict=True))
        return 1 - 2 * parity

    def energy(self, pattern):
        signs = np.array([self.sign(word, pattern) for word in self.words], dtype=float)
        coefficients = np.fft.fftn(signs.reshape(self.shape)).ravel() / self.size
        return abs(coefficients) ** 2

    def patterns(self, cap):
        for used in range(min(cap, len(self.entries)) + 1):
            yield from combinations(range(len(self.entries)), used)

    def full_tuple_dimension(self, cap):
        """Count characters whose support is covered by at most cap scopes."""
        scope_masks = {sum(1 << self.position[v] for v in scope) for scope in self.tables.scopes}
        reachable = {0}
        for _ in range(min(cap, len(scope_masks))):
            extended = reachable | {a | s for a in reachable for s in scope_masks}
            if extended == reachable:
                break
            reachable = extended
        supports = (sum(1 << i for i, v in enumerate(word) if v) for word in self.words)
        return sum(any(s & ~a == 0 for a in reachable) for s in supports)

    def translated_states(self, mixture):
        """Actual queried states indexed by hidden word, with a private translation register."""
        columns = []
        for pattern, probability in mixture:
            if probability == 0:
                continue
            scale = sqrt(probability / self.size)
            for offset in self.words:
                column = []
                for word in self.words:
                    shifted = tuple((a - b) % self.q for a, b in zip(word, offset, strict=True))
                    column.append(scale * self.sign(shifted, pattern))
                columns.append(column)
        return np.array(columns, dtype=float).T


def spectral_success(energy):
    """Optimal translated measurement for the specified Fourier energy."""
    return float(np.sum(np.sqrt(np.maximum(energy, 0))) ** 2 / len(energy))


def one_scope_nonadaptive(size, cap):
    if size < 1 or cap < 0:
        raise ValueError("positive alphabet size and nonnegative query cap required")
    used = min(cap, size // 2)
    minimum_constant = (1 - 2 * used / size) ** 2
    constant = max(1 / size, minimum_constant)
    value = (sqrt(constant) + sqrt((size - 1) * (1 - constant))) ** 2 / size
    if minimum_constant == 1:
        return value, used, 0.0
    active = (1 - constant) / (1 - minimum_constant)
    return value, used, active
