"""Recognize protected crossed regions directly in the normalized register network."""

from fractions import Fraction as F
from itertools import product

from root_support_on_mixed_quaternary_additions import (
    CertifiedTreeDraw, ClosedQuaternaryLaw, quotient, suppress_regions,
)


def is_crossed_mixture(matrix):
    """Joint feasibility for four binary routing choices in a crossed permutation."""
    # R_i names the input of parity i sent to an even output.
    # C_j names the output of parity j reached by an even input.
    tables = {(i, j): tuple(tuple(matrix[i+2*(r^j)][j+2*(c^i)] for c in (0, 1))
                             for r in (0, 1)) for i, j in product((0, 1), repeat=2)}
    for i in (0, 1):
        left, right = tables[i, 0], tables[i, 1]
        if sum(map(sum, left)) != 1 or tuple(map(sum, left)) != tuple(map(sum, right)):
            return False
    low, high = 0, 1
    for j in (0, 1):
        a, b = tables[0, j], tables[1, j]
        total_low = total_high = 0
        for c in (0, 1):
            mass = a[0][c]+a[1][c]
            if mass != b[0][c]+b[1][c]:
                return False
            total_low += max(0, a[1][c]+b[1][c]-mass)
            total_high += min(a[1][c], b[1][c])
        low, high = max(low, total_low), min(high, total_high)
    return low <= high


def core_size(charges, edges):
    neighbors = {v: set() for v in charges}
    for (u, v), matrix in edges.items():
        if is_crossed_mixture(matrix):
            neighbors[u].add(v)
            neighbors[v].add(u)
    queue = [v for v in neighbors if len(neighbors[v]) < 3]
    for v in queue:
        for w in neighbors.pop(v):
            neighbors[w].remove(v)
            if len(neighbors[w]) == 2:
                queue.append(w)
    return len(neighbors)


class ProtectedCrossedRootLaw(CertifiedTreeDraw):
    """Original signed tree trials with a certified relative bound on their normalizer."""

    def __init__(self, rows, *, names=None):
        self.law = ClosedQuaternaryLaw(rows, names=names)
        charges, edges = quotient(self.law)
        reduced = suppress_regions(charges, edges)
        self.core = max(core_size(charges, edges), core_size(*reduced))
        if not self.core:
            raise ValueError("no protected crossed core was found")
        self.error_seventh_power = F(107, 128)**self.core

    def count_interval(self, epsilon):
        """Fall back to an exact count when the protected-core interval is too wide."""
        epsilon = F(epsilon)
        if not 0 < epsilon <= 1:
            raise ValueError("expected a relative width in (0,1]")
        radius = epsilon/(2+epsilon)
        if self.error_seventh_power <= radius**7:
            middle = 1 << (self.law.n+len(self.law.padding))
            return (1-radius)*middle, (1+radius)*middle
        return self.law.count_interval(epsilon)
