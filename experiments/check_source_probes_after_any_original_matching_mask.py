"""Exact trade between writing every singleton's extra and probing after a mask."""

from itertools import permutations

from fixed_permission_masks_on_numbered_matching_supergraphs import permutation_edges


def capacity(side, entry_cost, post_reads):
    off = side * (side - 1) * entry_cost
    return min(side * entry_cost + post_reads, (off + post_reads) // 2, off)


def writer(side, cost, post, count):
    """Lists of source locations whose singleton toggles a given target entry."""
    if side < 2 or min(cost, post, count) < 0 or count > capacity(side, cost, post):
        raise ValueError("infeasible local-entry budget")
    primary = max(0, count - post)
    bins = [[] for _ in range(side * side)]
    for w in range(primary):
        i = w // cost
        j = (i + 1) % side
        for row, col in ((i, i), (i, j), (j, i)):
            bins[side * row + col].append(w)
    w = primary
    for row in range(side):
        for col in range(side):
            if row == col:
                continue
            bucket = bins[side * row + col]
            stop = min(count, w + cost - len(bucket))
            bucket.extend(range(w, stop))
            w = stop
    assert w == count and max(map(len, bins)) <= cost
    return bins, range(primary, count)


def returned_answer(side, keep, reserved, input_word):
    queries = []
    diagonal = permutation_edges(range(side))
    if keep & diagonal != diagonal:
        return True, queries
    for w in reserved:
        queries.append(w)
        if w == input_word:
            return True, queries
    return False, queries


def exact_small():
    for side in (2, 3):
        p = permutation_edges(range(side))
        full = (1 << (side * side)) - 1
        candidates = []
        for pi in permutations(range(side)):
            q = permutation_edges(pi)
            for bit in range(side * side):
                extra = 1 << bit
                if extra & q:
                    continue
                z = q | extra
                compatible = tuple(keep for keep in range(full + 1)
                                   if keep & p == p and keep & z == q)
                candidates.append((z ^ p, compatible))

        # At cost one, different singleton targets must toggle disjoint cells.
        # A given mask valid on empty requires a post-read for every compatible singleton.
        best = [0] * (side * (side - 1) + 1)
        prices = [0] * (full + 1)
        families = 0

        def visit(start, occupied, names, needed):
            nonlocal families
            families += 1
            for reads in range(needed, len(best)):
                best[reads] = max(best[reads], names)
            for index in range(start, len(candidates)):
                changed, masks = candidates[index]
                if occupied & changed:
                    continue
                high = needed
                for mask in masks:
                    prices[mask] += 1
                    high = max(high, prices[mask])
                visit(index + 1, occupied | changed, names + 1, high)
                for mask in masks:
                    prices[mask] -= 1

        visit(0, 0, 0, 0)
        assert best == [capacity(side, 1, reads) for reads in range(len(best))]
        print("Side, compatible writer families, exact capacities by downstream budget:",
              side, families, best)


def attained():
    cases = checks = 0
    for side in range(2, 9):
        ident = permutation_edges(range(side))
        full = (1 << (side * side)) - 1
        for cost in (0, 1, 2, 3):
            for post in range(side * (side - 1) * cost + 2):
                count = capacity(side, cost, post)
                bins, remaining = writer(side, cost, post, count)
                for w in (None, *range(count)):
                    delta = sum(1 << k for k, bucket in enumerate(bins) if w in bucket)
                    z = ident ^ delta
                    if w is None:
                        q, extra = ident, 0
                    else:
                        row_counts = [((z >> (side * i)) & ((1 << side) - 1)).bit_count()
                                      for i in range(side)]
                        col_counts = [sum((z >> (side * i + j)) & 1 for i in range(side))
                                      for j in range(side)]
                        assert sorted(row_counts) == sorted(col_counts) == [1] * (side - 1) + [2]
                        extra = 1 << (side * row_counts.index(2) + col_counts.index(2))
                        q = z ^ extra
                        assert (q & z == q and q.bit_count() == side and z & extra)
                    masks = range(full + 1) if side <= 3 else (q, full ^ extra, ident)
                    for keep in masks:
                        if keep & z != q:
                            continue
                        answer, transcript = returned_answer(side, keep, remaining, w)
                        assert answer == (w is not None) and len(transcript) <= post
                        checks += 1
                cases += 1
    assert capacity(3, 1, 1) == 3 and capacity(3, 1, 2) == 4
    assert capacity(5, 1, 11) == 15 and capacity(5, 1, 12) == 16
    print("Attained parameter choices, verified arbitrary-mask or extremal-mask decodes:", cases, checks)


if __name__ == "__main__":
    exact_small()
    attained()
