"""Identify the occurrence patterns that failed-row repair cannot create."""

from itertools import pairwise


def protected_edges(model):
    """Return positive-to-negative consecutive work occurrences in planted order."""
    positive = {v for row in model.effective[:model.work_count] for v in row if v > 0}
    return [(left, right) for fiber in model.fibers.values()
            for left, right in pairwise((*fiber, fiber[0]))
            if left in positive and right not in positive]


def guard_pairs(model, k):
    """One protected pair per pinned site, disjoint across all k sites."""
    edges = set(protected_edges(model))
    pairs = [tuple(model.fibers[4*k + 3*i + 2][5:7]) for i in range(k)]
    if any(pair not in edges for pair in pairs):
        raise ValueError("the source lacks the specified order of the second guard")
    return pairs


def rises(word, edges):
    """Count 01 in planted coordinates for a packed word of literal-indexed bits."""
    return sum(not (word >> (left-1)) & 1 and (word >> (right-1)) & 1
               for left, right in edges)
