"""Exact controls for the metric of all vertex events of an odd cubic charge."""
from collections import Counter, defaultdict
from itertools import combinations, product


def cube_graph():
    return [tuple(sorted(v ^ (1 << j) for j in range(3))) for v in range(8)]


def connected_parts(graph, removed):
    left = set(range(len(graph))).difference(removed)
    parts = []
    while left:
        start = left.pop()
        part, todo = {start}, [start]
        while todo:
            fresh = left.intersection(graph[todo.pop()])
            part.update(fresh)
            todo.extend(fresh)
            left.difference_update(fresh)
        parts.append(part)
    return sorted(parts, key=len, reverse=True)


def expanded_torus(side):
    n = side * side
    base = [set() for _ in range(n)]
    for x, y in product(range(side), repeat=2):
        v = x * side + y
        for a, b in [(x + 1, y), (x, y + 1), (x + 2*y, y), (x + 2*y + 1, y),
                     (x, y + 2*x), (x, y + 2*x + 1)]:
            w = (a % side) * side + b % side
            if v != w:
                base[v].add(w)
                base[w].add(v)
    ports = [(v, w) for v in range(n) for w in sorted(base[v])]
    index = {port: i for i, port in enumerate(ports)}
    graph = []
    for v, w in ports:
        neighbors = sorted(base[v])
        j = neighbors.index(w)
        graph.append((index[v, neighbors[j - 1]], index[v, neighbors[(j + 1) % len(neighbors)]],
                      index[w, v]))
    assert all(len(set(row)) == 3 and i not in row for i, row in enumerate(graph))
    cases = 0
    for u, v in combinations(range(len(graph)), 2):
        assert len(connected_parts(graph, {u, v})) == 1
        cases += 1
    return len(graph), cases


def all_locations(stars, charges, edge_count):
    atoms, lookups, owners = [], [], defaultdict(list)
    for v, star in enumerate(stars):
        local = [word for word in range(8) if word.bit_count() % 2 == charges[v]]
        atoms.append(local)
        lookups.append({word: i for i, word in enumerate(local)})
        for subset in range(16):
            coeff = [subset.bit_count()] + [0] * edge_count
            for j, word in enumerate(local):
                if subset & (1 << j):
                    for k, edge in enumerate(star):
                        coeff[edge + 1] += 1 - 2 * ((word >> k) & 1)
            owners[tuple(coeff)].append((v, subset))
    return atoms, lookups, owners


def metric_checks():
    graph = cube_graph()
    p = len(graph)
    edges = [(v, w) for v, neighbors in enumerate(graph) for w in neighbors if v < w]
    edge_index = {edge: i for i, edge in enumerate(edges)}
    stars = [[edge_index[tuple(sorted((v, w)))] for w in neighbors]
             for v, neighbors in enumerate(graph)]
    charges = [int(v == 0) for v in range(p)]
    atoms, lookups, owners = all_locations(stars, charges, len(edges))
    locations = list(owners)
    assert len(locations) == 11*p + 2
    dist = {(a, b): sum((s - t) ** 2 for s, t in zip(a, b))
            for a in locations for b in locations}
    triangles = 0
    for a, b, c in combinations(locations, 3):
        sides = [dist[a, b], dist[b, c], dist[c, a]]
        assert min(sides) > 0 and 2 * max(sides) <= sum(sides)
        triangles += 1
    sols = [[] for _ in graph]
    for edge_mask in range(1 << len(edges)):
        failed = [v for v in range(p) if sum((edge_mask >> e) & 1 for e in stars[v]) % 2 != charges[v]]
        assert len(failed) % 2
        if len(failed) == 1:
            sols[failed[0]].append(edge_mask)
    fibers = 1 << (len(edges) - p + 1)
    assert all(len(words) == fibers for words in sols)

    def local_mask(word, v):
        return sum(((word >> e) & 1) << j for j, e in enumerate(stars[v]))

    chart_pairs = 0
    cut_mixture = {loc: 0 for loc in locations}
    for w, words in enumerate(sols):
        chart = {}
        for loc in locations:
            for v, subset in owners[loc]:
                if v == w:
                    continue
                mask = sum(((subset >> lookups[v][local_mask(word, v)]) & 1) << i
                           for i, word in enumerate(words))
                assert chart.setdefault(loc, mask) == mask
            v, subset = owners[loc][0]
            corrected = sum(((subset >> lookups[v][local_mask(word, v) ^ int(v == w)]) & 1) << i
                            for i, word in enumerate(words))
            cut_mixture[loc] |= corrected << (w * fibers)
        assert len(chart) == 11*p - 6
        for a, b in combinations(chart, 2):
            assert 16 * (chart[a] ^ chart[b]).bit_count() == fibers * dist[a, b]
            chart_pairs += 1
    worst = max(abs(16 * (cut_mixture[a] ^ cut_mixture[b]).bit_count() -
                    p * fibers * dist[a, b]) for a, b in combinations(locations, 2))
    assert 0 < worst <= 2 * 16 * fibers

    # Keep the entire incident-edge marginal, stronger than any one named evaluation.
    compatible = 0
    for r in range(1, 4):
        for t in map(frozenset, combinations(range(p), r)):
            giant = connected_parts(graph, t)[0]
            if 2 * len(giant) <= p:
                continue
            for j in range(r + 1):
                for small in map(frozenset, combinations(t, j)):
                    small_giant = connected_parts(graph, small)[0]
                    assert giant <= small_giant
                    edge_set = sum(1 << e for e in {e for v in small for e in stars[v]})
                    target = Counter(word & edge_set for word in sols[min(small_giant)])
                    for w in giant:
                        assert Counter(word & edge_set for word in sols[w]) == target
                        compatible += 1
    return len(locations), triangles, chart_pairs, compatible, (worst, 16*p*fibers)


def cube_selection():
    between = []
    for a, b in combinations(range(16), 2):
        for m in range(16):
            if m not in (a, b) and (a ^ m).bit_count() + (m ^ b).bit_count() == (a ^ b).bit_count():
                between.append((a, m, b))
    assert len(between) == 400
    cuts = []
    for interior in range(1 << 14):
        mask = (interior << 1) | (1 << 15)
        def bit(i):
            return (mask >> i) & 1
        if all(bit(m) in (bit(a), bit(b)) for a, m, b in between):
            cuts.append(mask)
    assert set(cuts) == {sum(((m >> j) & 1) << m for m in range(16)) for j in range(4)}
    rectangles = 0
    for a, b in product(range(16), repeat=2):
        if a & b:
            continue
        c = a | b
        for u, m, v in [(0, a, c), (0, b, c), (a, 0, b), (a, c, b)]:
            assert (u ^ m).bit_count() + (m ^ v).bit_count() == (u ^ v).bit_count()
            rectangles += 1
    return len(between), len(cuts), rectangles


if __name__ == '__main__':
    print('Strict locations, triangles, chart pairs, nested marginals and exact mixture error:', metric_checks())
    print('Local cube equalities, permitted oriented cuts and sum-rectangle tests:', cube_selection())
    print('Expanded cubic torus sites and connected two-deletion complements:', expanded_torus(3))
