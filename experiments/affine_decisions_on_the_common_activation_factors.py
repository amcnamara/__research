"""Spectral support of affine leaves before and after averaging out positions."""

from itertools import combinations

from weighted_cut_paths_in_a_planted_tseitin_test import bits, subsets


def span(gens):
    family = {0}
    for a in gens:
        family |= {f ^ a for f in family}
    return frozenset(family)


def live(family, positions):
    """Intersect the span with the coordinate subspace on the placement."""
    keep = frozenset(f for f in family if f & ~positions == 0)
    assert 0 in keep and all(a ^ b in keep for a in keep for b in keep)
    union = 0
    for f in keep:
        union |= f
    for j in bits(union):
        assert sum(1 for f in keep if f >> j & 1) * 2 == len(keep)
    d = max(f.bit_count() for f in keep)
    assert len(keep) * union.bit_count() <= 2 * d * (len(keep) - 1)
    return keep, union


def affine_leaf(calls, n):
    """Return the accepting words of a possibly redundant system."""
    return tuple(x for x in range(1 << n) if all((x & a).bit_count() % 2 == b for a, b in calls))


def below(words, positions, n):
    """Marginal counts, in the free coordinate order."""
    out = {x: 0 for x in subsets(positions)}
    for x in words:
        assert 0 <= x < 1 << n
        out[x & positions] += 1
    return [out[x] for x in range(1 << n) if x in out]


def row_tree(stars, defect, x):
    """Linear query coefficients, answers and one selected failed vertex.
    x uses the fixed false branch. Only the current path is materialized.
    """
    active = tuple(range(len(stars)))
    path = []
    while len(active) > 1:
        sub = active[: len(active) // 2]
        mask = 0
        for j in sub:
            mask ^= stars[j]
        answer = (mask & x).bit_count() % 2
        path.append((mask, answer))
        if answer ^ int(defect in sub):
            active = sub
        else:
            active = active[len(sub) :]
    return active[0], tuple(path)


def tutte():
    """Pairs versus 1-factors of K6. Rows are pairs, columns are 1-factors."""
    duads = [(1 << a) + (1 << b) for a, b in combinations(range(6), 2)]
    totals = [z for z in combinations(duads, 3) if z[0] | z[1] | z[2] == 63]
    assert len(duads) == len(totals) == 15
    gram = [[sum(x in z and y in z for z in totals) for y in duads] for x in duads]
    adj = [[int(x & y == 0) for y in duads] for x in duads]
    for i, j in ((i, j) for i in range(15) for j in range(15)):
        assert gram[i][j] == 3 * (i == j) + adj[i][j]
        assert sum(adj[i][k] * adj[k][j] for k in range(15)) == 3 * (i == j) - 2 * adj[i][j] + 3
    edges = [(a, b + 15) for a, x in enumerate(duads) for b, z in enumerate(totals) if x in z]
    i, j = edges.pop()
    edges.extend(((i, 30), (j, 30)))
    assert len(edges) == 46
    stars = tuple(sum(1 << e for e, ends in enumerate(edges) if v in ends) for v in range(31))
    assert len(set(stars)) == 31 and [t.bit_count() for t in stars] == [3] * 30 + [2]
    return stars


def scales(log_m, log_n, L, K):
    """Conservative dyadic controls. K is the log support bound."""
    m = 1 << log_m
    d = m // 512
    assert m >= 2**19 and 1 <= L <= m // 2**18
    cap = max((log_m + 2) // 3, (L.bit_length() + 1) // 2)
    assert log_n >= 780 + (L * K).bit_length() + cap
    assert K >= d
    assert L + K - (d + 1) * (log_n - log_m) <= -2
    assert 2 * L - (d + 1) * (log_n - log_m) <= -2
