"""Invert literal cut masks and test the finite signed moment construction."""

from collections import Counter, deque
from functools import lru_cache, reduce
from itertools import combinations
from operator import xor
from random import Random

from local_parity_moments_on_spaced_regular_lifts import LocalParityMoments


def matchings(letters):
    if not letters:
        yield ()
        return
    first, *rest = letters
    for mate in rest:
        for tail in matchings(tuple(v for v in rest if v != mate)):
            yield ((first, mate),) + tail


def cubic_incidence():
    """Thirty rows: a pair of letters is incident to the matchings containing it."""
    points = list(combinations(range(6), 2))
    lines = list(matchings(tuple(range(6))))
    edges = [(i, 15+j) for i, point in enumerate(points)
             for j, line in enumerate(lines) if point in line]
    assert len(edges) == 45
    masks = [0] * 30
    for e, (a, b) in enumerate(edges):
        masks[a] |= 1 << e
        masks[b] |= 1 << e
    return edges, masks


def cut_profile(edges):
    """Optimize the second shore exactly at each cardinality after fixing the first."""
    neighbors = [sum(1 << i for i, j in edges if j == v) for v in range(15, 30)]
    minima = [46] * 31
    for points in range(1 << 15):
        size = points.bit_count()
        cut = 3 * size
        minima[size] = min(minima[size], cut)
        changes = sorted(3 - 2*(points & line).bit_count() for line in neighbors)
        for change in changes:
            size += 1
            cut += change
            minima[size] = min(minima[size], cut)
    return minima


def indices(names, degree):
    return [sum(1 << j for j in subset) for k in range(degree+1)
            for subset in combinations(range(names), k)]


def boundary(masks, rows):
    return reduce(xor, (scope for i, scope in enumerate(masks) if rows & (1 << i)), 0)


def signed_clauses(masks, charge):
    clauses = []
    for i, scope in enumerate(masks):
        a, b, c = (j+1 for j in range(scope.bit_length()) if scope & (1 << j))
        clauses.append((a if charge & (1 << i) else -a, b, c))
    return clauses


def inverse_cut(edges, charge):
    # Integrate edge disagreements along one tree, then check all non-tree edges.
    incident = [[] for _ in range(30)]
    for e, (u, v) in enumerate(edges):
        incident[u].append((v, e))
        incident[v].append((u, e))
    paths = {0: 0}
    pending = deque([0])
    while pending:
        u = pending.popleft()
        for v, e in incident[u]:
            if v not in paths:
                paths[v] = paths[u] ^ (1 << e)
                pending.append(v)
    assert len(paths) == 30
    cycles = [paths[u] ^ paths[v] ^ (1 << e) for e, (u, v) in enumerate(edges)]
    cycles = [cycle for cycle in cycles if cycle]

    @lru_cache(None)
    def moment(target):
        if any((cycle & target).bit_count() % 2 for cycle in cycles):
            return 0
        rows = sum(((path & target).bit_count() % 2) << u for u, path in paths.items())
        if rows.bit_count() > 15:
            rows ^= (1 << 30) - 1
        if rows.bit_count() > 8:
            return 0
        return (-1) ** ((rows & charge).bit_count() % 2)

    return moment


def cubic_controls():
    edges, masks = cubic_incidence()
    minima = cut_profile(edges)
    assert all(2*minima[k] > k for k in range(1, 17))
    assert min(minima[3:9]) > 4 and minima[30] == 0
    charge = sum(1 << j for j in (0, 2, 5, 9, 12, 20, 28))
    assert charge.bit_count() % 2 == 1
    moment = inverse_cut(edges, charge)
    short = {0: 1}
    for length in (1, 2):
        for subset in combinations(range(30), length):
            rows = sum(1 << j for j in subset)
            cut = boundary(masks, rows)
            if cut.bit_count() <= 4:
                assert cut not in short
                short[cut] = (-1) ** ((rows & charge).bit_count() % 2)
    words = indices(45, 2)
    tags = {}
    gauges = {}
    for i in words:
        if i in tags:
            continue
        for j in words:
            entry = moment(i ^ j)
            if entry:
                assert j not in tags
                tags[j], gauges[j] = i, entry
    histogram = Counter(Counter(tags.values()).values())
    assert histogram == {1: 721, 2: 90, 3: 45}
    rng = Random(817)
    coefficients = {i: rng.randint(-5, 5) for i in words}
    quadratic = 0
    for i in words:
        for j in words:
            value = moment(i ^ j)
            assert value == short.get(i ^ j, 0)
            assert value == (gauges[i] * gauges[j] if tags[i] == tags[j] else 0)
            quadratic += coefficients[i] * value * coefficients[j]
    totals = Counter()
    for i in words:
        totals[tags[i]] += coefficients[i] * gauges[i]
    assert quadratic == sum(value**2 for value in totals.values())

    corners = 0
    for row, scope in enumerate(masks):
        sites = [bit for bit in indices(45, 1)[1:] if scope & bit]
        parts = [sum(items) for k in range(4) for items in combinations(sites, k)]
        for bad in parts:
            if bad.bit_count() % 2 == ((charge >> row) & 1):
                continue
            for word in indices(45, 1):
                assert sum((-1)**((bad & part).bit_count() % 2) * moment(word ^ part)
                           for part in parts) == 0
                corners += 1
    assert corners == 5520
    model = LocalParityMoments(signed_clauses(masks, charge), 8)
    targets = list(short) + [sum(1 << j for j in rng.sample(range(45), 4)) for _ in range(32)]
    for target in targets:
        names = [i+1 for i in range(45) if (1 << i) & target]
        assert model.entry(names) == moment(target)
    return len(words), len(words)**2, sorted(histogram.items()), corners, len(targets), minima[1:17]


def open_block(first_edge, left, right):
    """Four ternary rows, with two boundary sites replacing one missing K4 edge."""
    masks = [1 << left, 1 << right, 0, 0]
    for e, (u, v) in enumerate(list(combinations(range(4), 2))[1:], first_edge):
        masks[u] |= 1 << e
        masks[v] |= 1 << e
    return masks


def direct_profile(masks):
    minima = [100] * (len(masks)+1)
    for rows in range(1 << len(masks)):
        q = rows.bit_count()
        minima[q] = min(minima[q], boundary(masks, rows).bit_count())
    return minima


def deletion_checks(masks):
    comparisons = 0
    for start in range(1, 1 << len(masks)):
        rows = start
        cap = max(2, boundary(masks, rows).bit_count())
        while rows:
            cut = boundary(masks, rows)
            candidates = [i for i, row in enumerate(masks)
                          if (rows >> i) & 1 and (not cut or row & cut)]
            assert candidates
            for i in candidates:
                assert (cut ^ masks[i]).bit_count() <= max(2, cut.bit_count()) + 1
                comparisons += 1
            rows ^= 1 << candidates[0]
            assert boundary(masks, rows).bit_count() <= cap + start.bit_count() - rows.bit_count()
    return comparisons


def endpoint_controls():
    disjoint = open_block(4, 0, 1) + open_block(9, 2, 3)
    profile = direct_profile(disjoint)
    assert all(q <= 2*b for q, b in enumerate(profile))
    assert profile[4] == 2 and profile[8] == 4
    # Strict-growth entry search uses at most 2|S|-1 rows; this weak-growth input
    # genuinely needs the fourth row to represent its two boundary sites.
    model = LocalParityMoments(signed_clauses(disjoint, 1), 4)
    assert model.entry([1, 2]) == 0
    assert [f for f in range(256) if boundary(disjoint, f) == 3] == [15]
    assert all((3 ^ row).bit_count() > 2 for row in disjoint)
    # The same two signs occur in overlapping representations; the common row cancels.
    phases = lambda f: (-1) ** ((f & 5).bit_count() % 2)
    overlaps = 0
    for f in range(16):
        for g in range(16):
            if f & g:
                assert boundary(disjoint, f ^ g) == boundary(disjoint, f) ^ boundary(disjoint, g)
                assert phases(f ^ g) == phases(f) * phases(g)
                overlaps += 1
    joined = open_block(3, 0, 1) + open_block(8, 1, 2)
    joined_profile = direct_profile(joined)
    assert all(q < 2*joined_profile[q] for q in range(1, 4))
    assert 4 == 2*joined_profile[4]
    assert all(q <= 2*joined_profile[q] for q in range(7))
    assert 7 > 2*joined_profile[7]
    short = {boundary(joined, f) for f in range(256) if f.bit_count() <= 4}
    sites = [1, 2, 4]
    matrix = [[int((i ^ j) in short) for j in sites] for i in sites]
    assert matrix == [[1, 1, 0], [1, 1, 1], [0, 1, 1]]
    witness = [1, -1, 1]
    assert sum(witness[i]*matrix[i][j]*witness[j] for i in range(3) for j in range(3)) == -1
    return profile, joined_profile, overlaps, deletion_checks(disjoint) + deletion_checks(joined)


if __name__ == "__main__":
    print("Gram indices and entries, block histogram, localized corners, named entries, cut minima",
          cubic_controls())
    print("Disjoint and joined boundary profiles, overlapping row pairs, allowed row deletions",
          endpoint_controls())
