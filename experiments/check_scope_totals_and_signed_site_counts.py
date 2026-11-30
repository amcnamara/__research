"""Recover multiplicities of proper ternary clauses at occurrence bound five."""

from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement


def corner_sums(table):
    return tuple(sum((hole >> j & 1) * n for hole, n in table.items()) for j in range(3))


def read_counts(scope_data, negative_counts):
    """scope_data maps ordered named triples to (total, iterable of distinct holes)."""
    remaining = Counter(negative_counts)
    incidence = Counter()
    decoded = {}
    unresolved = {}
    for sites, (total, holes) in scope_data.items():
        holes = tuple(sorted(set(holes)))
        if len(sites) != 3 or len(set(sites)) != 3 or not holes or not set(holes) <= set(range(8)):
            raise ValueError("expected a proper ternary scope and three-bit holes")
        if not len(holes) <= total <= 5:
            raise ValueError("inconsistent scope total")
        incidence.update({v: total for v in sites})
        if len(holes) == 1:
            table = Counter({holes[0]: total})
        elif len(holes) == total:
            table = Counter(holes)
        else:
            unresolved[sites] = (total, holes)
            continue
        decoded[sites] = table
        remaining.subtract(dict(zip(sites, corner_sums(table))))
    if any(d > 5 for d in incidence.values()):
        raise ValueError("occurrence bound exceeded")
    for sites, (total, holes) in unresolved.items():
        target = tuple(remaining[v] for v in sites)
        solutions = []
        for extra in combinations_with_replacement(holes, total - len(holes)):
            table = Counter(holes) + Counter(extra)
            if corner_sums(table) == target:
                solutions.append(table)
        if len(solutions) != 1:
            raise ValueError("inconsistent signed counts")
        decoded[sites] = solutions[0]
        remaining.subtract(dict(zip(sites, target)))
    if any(remaining.values()):
        raise ValueError("inconsistent signed counts")
    return decoded


def check():
    sites = (1, 2, 3)
    tested = 0
    for size in range(1, 6):
        for tape in combinations_with_replacement(range(8), size):
            table = Counter(tape)
            assert read_counts({sites: (size, set(tape))}, dict(zip(sites, corner_sums(table)))) == {sites: table}
            tested += 1
    # Two unresolved triples, each with two occurrences already paid on common light scopes.
    tables = {(1, 2, 3): Counter({0: 2, 7: 1}), (4, 5, 6): Counter({3: 1, 5: 2}),
              (1, 2, 4): Counter({1: 2}), (3, 5, 6): Counter({3: 1, 7: 1})}
    counts = Counter()
    for names, table in tables.items():
        counts.update(dict(zip(names, corner_sums(table))))
    assert read_counts({names: (sum(t.values()), set(t)) for names, t in tables.items()}, counts) == tables
    left, right = Counter({0: 2, 1: 1, 2: 1, 3: 2}), Counter({0: 1, 1: 2, 2: 2, 3: 1})
    assert left.keys() == right.keys() and sum(left.values()) == sum(right.values()) == 6
    assert corner_sums(left) == corner_sums(right) == (3, 3, 0) and left[0] != right[0]
    for n in range(6):
        p = Fraction(3*n + 4*(5-n), 35)
        assert 5*(4 - 7*p) == n
    print(f"{tested} ternary multisets, one joined degree-five control, one degree-six ambiguity, six exact bias levels")


if __name__ == "__main__":
    check()
