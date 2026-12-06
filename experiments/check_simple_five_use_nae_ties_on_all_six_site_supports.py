"""Exhaust all simple labelled six-site five-use supports, literal gauges and row signs."""

from collections import Counter
from itertools import combinations, permutations, product
from math import prod


SCOPES = tuple(combinations(range(6), 3))
ALL_WORDS = (1 << 64) - 1


def support_orbits():
    remaining = set()
    for rows in combinations(range(len(SCOPES)), 10):
        degree = Counter(v for row in rows for v in SCOPES[row])
        if all(degree[v] == 5 for v in range(6)):
            remaining.add(sum(1 << row for row in rows))
    assert len(remaining) == 1044
    actions = [tuple(SCOPES.index(tuple(sorted(p[v] for v in scope))) for scope in SCOPES)
               for p in permutations(range(6))]
    while remaining:
        support = min(remaining)
        rows = [r for r in range(len(SCOPES)) if (support >> r) & 1]
        orbit = {sum(1 << p[r] for r in rows) for p in actions}
        assert orbit <= remaining
        remaining.difference_update(orbit)
        yield rows, len(orbit)


def literal_masks(scope, relative_signs):
    # The first literal is positive. Reversing the row interchanges the two false masks.
    signs = (0, relative_signs & 1, relative_signs >> 1)
    false = true = 0
    for word in range(64):
        values = [((word >> site) & 1) ^ sign for site, sign in zip(scope, signs)]
        if not any(values):
            false |= 1 << word
        if all(values):
            true |= 1 << word
    return false | true, false, true


def gauged_rows(rows):
    # Gauge a spanning tree so that its two signs agree on each chosen pair.
    parent = list(range(6))

    def root(v):
        while parent[v] != v:
            v = parent[v]
        return v

    choices = []
    for r in rows:
        scope = SCOPES[r]
        fixed = 0
        for bit, other in enumerate(scope[1:]):
            left, right = root(scope[0]), root(other)
            if left != right:
                parent[right] = left
                fixed |= 1 << bit
        choices.append([literal_masks(scope, flags) for flags in range(4) if not flags & fixed])
    assert prod(map(len, choices)) == 32768
    return choices


def two_failure_cases(rows):
    # Bit w is set in level j exactly when w has accumulated at least j failures.
    for tests in product(*gauged_rows(rows)):
        once = twice = thrice = 0
        for mono, _, _ in tests:
            thrice |= twice & mono
            twice |= once & mono
            once |= mono
        if twice != ALL_WORDS:
            continue
        optimum = ALL_WORDS ^ thrice
        assert optimum
        yield tests, optimum


def all_row_orientations(tests, optimum):
    # Branch on both directions of each actual OR clause. The surviving masks are
    # precisely the NAE-optimal assignments still satisfying all chosen rows.
    surviving = [optimum]
    for _, false, true in tests:
        surviving = [words & ~bad for words in surviving for bad in (false, true)]
    assert len(surviving) == 1024 and all(surviving)
    return min(w.bit_count() for w in surviving)


def parity_check(tests, optimum):
    # A global reversal of a word swaps its two monochromatic directions.
    # Excluding both words demands exactly one false row out of the pair.
    equations = {}
    while optimum:
        word = optimum & -optimum
        optimum ^= word
        i, j = [r for r, (mono, _, _) in enumerate(tests) if mono & word]
        rhs = 1 ^ bool(word & tests[i][1]) ^ bool(word & tests[j][1])
        row = (1 << (i+1)) | (1 << (j+1)) | rhs
        while row > 1 and row.bit_length()-1 in equations:
            row ^= equations[row.bit_length()-1]
        if row == 1:
            return True
        if row:
            equations[row.bit_length()-1] = row
    return False


if __name__ == "__main__":
    summaries = []
    for rows, orbit_size in support_orbits():
        hard = 0
        least = 64
        for tests, optima in two_failure_cases(rows):
            assert parity_check(tests, optima)
            least = min(least, all_row_orientations(tests, optima))
            hard += 1
        summaries.append((orbit_size, hard))
        print("scope indices", rows, "labelled orbit", orbit_size, "min-two gauges", hard,
              "least perfect ties", least if hard else None, flush=True)
    assert summaries == [(90, 25), (90, 12), (72, 11), (360, 15),
                         (180, 22), (240, 0), (12, 60)]
    assert sum(s for s, _ in summaries) == 1044
    assert sum(h for _, h in summaries) == 145
