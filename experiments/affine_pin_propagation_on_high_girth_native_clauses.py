"""Exact rank-only propagation and a short-cycle chain with genuine forced parities."""

from itertools import combinations


def plane(row):
    return {(1 << i) ^ (1 << j) for i, j in combinations(row, 2)}


def closure(seed, planes):
    """Fill partially met planes even when their actual offsets would allow skipping them."""
    normals = set(seed)
    triggered = []
    while True:
        for pos, clause in enumerate(planes):
            if len(clause & normals) == 1:
                missing = min(clause - normals)
                normals.update([v ^ missing for v in normals])
                triggered.append(pos)
                break
        else:
            break
    return normals, triggered


def row_span_rank(planes):
    span = {0}
    for clause in planes:
        for vector in clause:
            if vector not in span:
                span.update([v ^ vector for v in span])
    return len(span).bit_length() - 1


def k33_control():
    rows = [tuple(range(3 * i, 3 * i + 3)) for i in range(3)]
    rows.extend(tuple(range(j, 9, 3)) for j in range(3))
    planes = [plane(row) for row in rows]
    minimum_ranks = [min(row_span_rank(subset) for subset in combinations(planes, t))
                     for t in range(1, 7)]
    assert minimum_ranks == [2, 4, 6, 7, 8, 8]
    for r in (1, 2):
        # The three nonzero elements of a binary plane have a unique increasing order.
        if r == 1:
            seeds = ({0, a} for a in range(1, 512))
        else:
            seeds = ({0, a, b, a ^ b} for a, b in combinations(range(1, 512), 2)
                     if b < (a ^ b))
        count = max_added = max_hits = 0
        for seed in seeds:
            normals, triggered = closure(seed, planes)
            added = len(triggered)
            hits = sum(bool(normals & p) for p in planes)
            assert len(normals) == 2 ** (r + added)
            assert hits <= 2 * (r + added)
            count += 1
            max_added = max(max_added, added)
            max_hits = max(max_hits, hits)
        assert (count, max_added, max_hits) == ((511, 1, 1) if r == 1 else (43435, 2, 2))
        print(f"Rank {r}: {count} spaces, at most {max_added} propagated "
              f"and {max_hits} simplified rows.")
    seed = {0, 3, 12, 15}
    assert sum(bool(seed & p) for p in planes) == 1
    assert len(closure(seed, planes)[1]) == 2


def short_cycle_control(n):
    # Row i is NAE(x_i, x_{i+1}, NOT x_{i+2}). Equal first bits force all three equal.
    allowed = [(a, b, c) for a in (0, 1) for b in (0, 1) for c in (0, 1)
               if not (a == b == (1 ^ c))]
    assert [(a, b, c) for a, b, c in allowed if a == b] == [(0, 0, 0), (1, 1, 1)]
    # Enumerate just the extendible prefixes of the actual signed clauses.
    words = [(0, 0), (1, 1)]
    for _ in range(n - 2):
        words = [word + (bit,) for word in words for bit in (0, 1)
                 if (*word[-2:], bit) in allowed]
        assert len(words) == 2 and all(len(set(word)) == 1 for word in words)
    assert len(words[0]) == n
    print(f"Short-cycle chain: one seed equality forces {n - 2} more, leaving two words.")


if __name__ == "__main__":
    k33_control()
    short_cycle_control(24)
