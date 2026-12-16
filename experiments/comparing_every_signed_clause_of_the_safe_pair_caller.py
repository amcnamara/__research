"""Read lean --run lean/SafeFindFiles.lean and compare every signed row.

The Lean and legacy generators share no clause-building code. Compare
multisets after a known site permutation, two signed renamings and two
independent shuffles of the clauses. No clause is inferred from a word.
"""

from collections import Counter
from itertools import combinations
from sys import stdin

from checking_matching_requests_without_the_construction_labels import shuffle
from programming_a_single_ternary_strip_by_matching_requests import (
    design, fixture, literal, pad, prescribe,
)
from recovering_the_clause_matrix_of_a_single_ternary_strip import probe


def one(width, signs, rows, seed, *, ban=False):
    header = next(stdin).split()
    assert header[0] == "signed"
    bits, k, m, size, length = map(int, header[1:])
    assert (bits, m) == (width, len(rows))
    layout = design(bits, signs)
    expected_k, positions, cycle, upper, shifts, gates = layout
    assert k == expected_k and sorted(cycle) == list(range(1, len(positions), 2))
    locked = prescribe(gates, upper, signs, rows)
    base, names = fixture(len(positions), k, shifts, upper[0], upper[2], seed)
    pins = [literal(names, e, t) for e, t in locked.items()]
    formula = pad(base, pins)
    del base
    extra = []
    if ban:
        for i, j in combinations(range(bits // 2), 2):
            # The pair (1, 1) has sum two. As in positions, choose
            # the raw option with negated sum, then negate its literal.
            e = probe(layout, i, j)
            extra.append(-names[9*e + 1 + 3*((-2) % 3)])
        formula = pad(formula, extra)
    clauses, rename = shuffle(formula, seed + 22)
    del formula
    assert length == len(clauses)
    assert size == len(names) + 2 * (len(pins) + len(extra))
    assert length == 180 * len(cycle) + 4 * (len(pins) + len(extra))

    order = []
    for i in cycle:
        for v in (i, (i + k) % len(positions)):
            offset = 2 * len(positions) + 4 * v
            for e in (2*v, 2*v+1, offset, offset+1, offset+2, offset+3):
                order.extend(names[9*e+r] for r in range(1, 10))
    order.extend(range(len(order)+1, size+1))
    key = [0] + [rename(i) for i in order]
    assert sorted(map(abs, key)) == list(range(size+1))
    # Alter one incoming literal and one sign. Even with both
    # crossed outputs pinned to zero these edits change the raw clauses.
    u, v = 54 + 9 + 1, 2 * 108 + 54 + 9 + 1
    counts = Counter(tuple(sorted(c)) for c in clauses)
    del clauses
    bad_sign = bad_swap = 0
    for _ in range(length):
        raw = tuple(map(int, next(stdin).split()))
        assert len(raw) == len(set(map(abs, raw))) == 3
        assert all(1 <= abs(i) <= size for i in raw)
        mapped = [key[i] if i > 0 else -key[-i] for i in raw]
        expected = tuple(sorted(mapped))
        assert counts[expected], (seed, bits, raw, expected)
        if u in raw:
            bad_sign += tuple(sorted(-j if j == key[u] else j for j in mapped)) not in counts
            bad_swap += tuple(sorted(key[v] if j == key[u] else j for j in mapped)) not in counts
        counts[expected] -= 1
    assert not +counts and bad_sign and bad_swap
    print("exact", seed, bits, m, k, size, length, len(pins), len(extra),
          "changed", bad_sign, bad_swap, flush=True)


if __name__ == "__main__":
    one(1, [1], [set()], 37)
    one(2, [-1, 1], [{0}, {1}], 38)
    one(3, [1, -1, -1], [{0, 1, 2}, set(), {0, 2}], 39)
    one(3, [-1, 1, 1], [{0, 1, 2}, set(), {1, 2}], 40)
    for n in (2, 3):
        one(2*n, [1]*n + [-1]*n, [{j, j+n} for j in range(n)]*2, 35+n, ban=True)
    assert not next(stdin, None)
