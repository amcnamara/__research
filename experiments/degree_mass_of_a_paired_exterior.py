"""Read the exterior degree budget and construct a center with a certified neighbor bias."""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from math import comb


def common_scope_budget(clauses, comparison_cap):
    """Upper bound on shared scopes when each balanced pivot has thirty occurrences."""
    if comparison_cap < 0 or len(clauses) % 30:
        raise ValueError("a nonnegative cap and a complete bank of balanced stars are required")
    degree = Counter(abs(literal) for row in clauses for literal in row)
    bulk_pivots = len(clauses) // 30
    available = sum(min(d, comparison_cap) for d in degree.values())
    exterior = available - bulk_pivots * min(30, comparison_cap)
    return exterior // 2


@lru_cache(maxsize=4096)
def shifted_absolute_mean(offset, free):
    total = sum(abs(offset + 2 * i - free) * comb(free, i) for i in range(free + 1))
    return Fraction(total, 2**free)


def neighbor_bias_center(signed_pairs):
    """Choose exterior signs with at least the uniform mean sum of absolute local biases."""
    affected = defaultdict(list)
    seen = set()
    for left, right in signed_pairs:
        v, w = abs(left), abs(right)
        key = tuple(sorted((v, w)))
        if not v or not w or v == w or key in seen:
            raise ValueError("the exterior graph must have distinct neighbors at every site")
        seen.add(key)
        affected[v].append((w, 1 if left > 0 else -1))
        affected[w].append((v, 1 if right > 0 else -1))
    free = {v: len(entries) for v, entries in affected.items()}
    offsets = dict.fromkeys(free, 0)
    initial = sum(shifted_absolute_mean(0, count) for count in free.values())
    word = {}
    for v in sorted(affected):
        def price(sign):
            return sum(shifted_absolute_mean(offsets[w] + coefficient * sign, free[w] - 1)
                       for w, coefficient in affected[v])

        chosen = 1 if price(1) >= price(-1) else -1
        word[v] = chosen
        for w, coefficient in affected[v]:
            offsets[w] += coefficient * chosen
            free[w] -= 1
    return word, initial, sum(abs(value) for value in offsets.values())
