"""Signed chord determinants and weighted square exchanges on actual cubic graphs."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
from math import prod

from global_prescribed_pin_loss import face_colors_from_tour
from prescribed_planar_hamilton_edges import (
    PlaneMap, components, flags, physical_complements, reduced_pins, trees, truncation,
)
from seeded_cycle_multiplicities import Graph


class Host:
    def __init__(self, ends):
        self.ends = list(ends)
        self.neighbors = defaultdict(dict)
        for i, (u, v) in enumerate(self.ends):
            self.neighbors[u][v] = self.neighbors[v][u] = i
        self.vertices = tuple(self.neighbors)
        assert all(len(row) == 3 for row in self.neighbors.values())

    def cycles(self, edges):
        degrees = Counter(v for i in edges for v in self.ends[i])
        assert set(degrees) == set(self.vertices) and set(degrees.values()) == {2}
        return len(components(self.vertices, (self.ends[i] for i in edges)))

    def squares(self):
        result = set()
        for u, u_neighbors in self.neighbors.items():
            for v, w in combinations(u_neighbors, 2):
                for z in (self.neighbors[v].keys() & self.neighbors[w].keys()) - {u}:
                    result.add(frozenset((u_neighbors[v], u_neighbors[w],
                                          self.neighbors[v][z], self.neighbors[w][z])))
        return sorted(result, key=sorted)

    def order(self, seed):
        sequence = []
        start = site = self.vertices[0]
        previous = None
        while True:
            nxt, e = next((v, edge) for v, edge in self.neighbors[site].items()
                          if edge != previous and edge in seed)
            sequence.append(e)
            site, previous = nxt, e
            if site == start:
                break
        assert len(sequence) == len(self.vertices)
        return {e: i for i, e in enumerate(sequence)}


def determinant(matrix):
    rows = [list(map(Fraction, row)) for row in matrix]
    n, value = len(rows), 1
    for j in range(n):
        pivot = next((p for p in range(j, n) if rows[p][j]), None)
        if pivot is None:
            return 0
        if pivot != j:
            rows[j], rows[pivot] = rows[pivot], rows[j]
            value = -value
        v = rows[j][j]
        value *= v
        for i in range(j + 1, n):
            scale = rows[i][j] / v
            for k in range(j + 1, n):
                rows[i][k] -= scale * rows[j][k]
    return value


def independents(conflicts, weights):
    """Weighted independent sets including the empty set on paths and cycles."""
    unseen = set(range(len(conflicts)))
    total = 1
    while unseen:
        # A path can be read from either endpoint.
        site = next((i for i in unseen if len(conflicts[i]) <= 1), min(unseen))
        order = []
        while site in unseen:
            unseen.remove(site)
            order.append(site)
            nxt = conflicts[site] & unseen
            if not nxt:
                break
            site = min(nxt)
        ring = len(order) >= 3 and order[0] in conflicts[order[-1]]

        def path(sequence):
            no, yes = 1, 0
            for v in sequence:
                no, yes = no + yes, no * weights[v]
            return no + yes

        total *= (path(order[1:]) + weights[order[0]] * path(order[2:-1])
                  if ring else path(order))
    return total


def chart(host, seed, edges, dimer):
    pos = host.order(seed)
    squares, chords = [], []
    for row in host.squares():
        used = row & seed
        if len(used) != 2 or len({v for i in used for v in host.ends[i]}) != 4:
            continue
        squares.append(row)
        chords.append(tuple(sorted(pos[e] for e in used)))

    def cross(i, j):
        a, b = chords[i]
        c, d = chords[j]
        return int(a < c < b < d) - int(c < a < d < b)

    n = len(chords)
    matrix = [[cross(i, j) for j in range(n)] for i in range(n)]
    conflicts = [{j for j, other in enumerate(squares) if j != i and other & row}
                 for i, row in enumerate(squares)]
    powers = [Fraction(prod(dimer[e] for e in row & seed),
                       prod(dimer[e] for e in row - seed)) for row in squares]
    value = prod(dimer[e] for e in edges - seed)

    def partition(forbidden):
        weights = [0 if i in forbidden else a for i, a in enumerate(powers)]
        det = determinant([[int(i == j) + weights[i] * matrix[i][j] for j in range(n)]
                           for i in range(n)])
        return value * det, value * independents(conflicts, weights)

    sums = [[0 for _ in edges] for _ in range(2)]
    totals = [0, 0]
    collisions = 0
    for mask in range(1 << n):
        ids = [i for i in range(n) if (mask >> i) & 1]
        det = determinant([[matrix[i][j] for j in ids] for i in ids])
        legal = all(not (conflicts[i] & set(ids)) for i in ids)
        if not legal:
            collisions += 1
            assert det == 0
            continue
        route = set(seed)
        for i in ids:
            route ^= squares[i]
        one = host.cycles(route) == 1
        assert det == one
        weight = prod(dimer[e] for e in edges - route)
        assert weight == value * prod(powers[i] for i in ids)
        for j, included in enumerate((one, True)):
            if included:
                totals[j] += weight
                for e in route:
                    sums[j][e] += weight
    assert partition(set()) == tuple(totals)
    for e in edges:
        no_touch = partition({i for i, row in enumerate(squares) if e in row})
        for j, fixed in enumerate(no_touch):
            assert (fixed if e in seed else totals[j] - fixed) == sums[j][e]
    return totals, sums, collisions


def prism(k):
    return [(j + r * k, (j + 1) % k + r * k) for r in (0, 1) for j in range(k)] + [
        (j, j + k) for j in range(k)]


def accurate_bounds(k):
    g = Host(prism(k))
    edges = set(range(len(g.ends)))
    covers = list(physical_complements(g, set()))
    ham = [c for c in covers if g.cycles(c) == 1]
    weights = [2 + (7 * i + k) % 9 for i in sorted(edges)]
    total_dimer = sum(prod(weights[e] for e in edges - c) for c in covers)
    total_ham = sum(prod(weights[e] for e in edges - c) for c in ham)
    counts = [0, 0]
    for seed in ham:
        (l, p), (ell, local_all), conflicts = chart(g, seed, edges, weights)
        counts[0] += conflicts
        for e in edges:
            d = sum(prod(weights[i] for i in edges - c) for c in covers if e in c)
            z = sum(prod(weights[i] for i in edges - c) for c in ham if e in c)
            upper1 = ell[e] + d - local_all[e]
            upper0 = l - ell[e] + total_dimer - d - (p - local_all[e])
            assert ell[e] <= z <= upper1 and l - ell[e] <= total_ham - z <= upper0
            counts[1] += 1
    return len(ham), *counts


def opposite_seed_certificate():
    host = Host(prism(5))
    edges = set(range(len(host.ends)))
    covers = list(physical_complements(host, set()))
    hams = [c for c in covers if host.cycles(c) == 1]
    def seam_cycle(j):
        desired = {10 + j, 10 + (j + 1) % 5}
        return next(c for c in hams if c & set(range(10, 15)) == desired)

    seed, target = seam_cycle(0), seam_cycle(2)
    e = 12  # the rung at column two
    assert e in target and e not in seed
    depth = 12
    base = 3 ** depth
    weights = [base ** (2 * (i not in target)) for i in sorted(edges)]
    (l, p), (ell, legal), _ = chart(host, seed, edges, weights)
    d0 = sum(prod(weights[i] for i in edges - f) for f in covers if e not in f)
    upper0 = l - ell[e] + d0 - (p - legal[e])
    certificate = Fraction(ell[e], upper0)
    assert ell[e] == base ** 10
    assert upper0 == base ** 4 + 2 * base ** 2
    assert certificate == Fraction(base ** 8, base ** 2 + 2)

    # Independently compute the true odds from all five undirected Hamilton cycles.
    def score(route):
        return 2 * len((edges - route) & (edges - target))

    histogram = [Counter(score(f) for f in hams if (e in f) == present)
                 for present in (False, True)]
    assert histogram == [{2: 2, 4: 1}, {10: 1, 4: 1}]
    z0, z1 = (sum(m * base ** j for j, m in hist.items()) for hist in histogram)
    actual = Fraction(z1, z0)
    assert actual == Fraction(base ** 8 + base ** 2, base ** 2 + 2)
    assert 2 ** 114 < certificate < actual < 2 ** 115

    physical = Graph(10, prism(5))
    allowed = [set(physical.incident(v)) - target for v in range(10)]
    assert all(len(row) == 1 for row in allowed)
    physical.expand(allowed, depth)
    size = len(Host(physical.endpoints).vertices)
    assert size == 30 + 100 * depth == 1230
    return e, size, certificate, actual


def hard_chart(q, copies):
    if copies is None:
        graph = truncation(q.corridor(2))
        initial_tree = trees(q)[0]
        pins = {i for i, row in enumerate(graph.walls) if 'R' in dict(row)
                and dict(row).get('F', -1) >= len(q.faces)}
        red = {('R', u) for u in q.vertices} | {('F', len(q.faces) + e) for e in initial_tree}
        loss = 2 * (len(q.vertices) - 1)
    else:
        thick = q.corridor(copies)
        graph = flags(thick)
        matching = {i for i, row in enumerate(graph.walls) if {p[0] for p in row} == {'R', 'E'}}
        retained, extra = reduced_pins(q, copies, thick, graph, matching)
        pins = retained | extra
        red = {('R', u) for u in q.vertices} | {('E', copies * e) for e in trees(q)[0]}
        loss = len(q.vertices) - 1
    seed = graph.cut(red)
    seed_col = face_colors_from_tour(graph, seed)
    sizes = Counter(face for pair in graph.walls for face in pair)
    protected = {f for f, size in sizes.items() if size != 4}
    reference = min(protected)
    fixed = frozenset(f for f in protected if seed_col[f] == seed_col[reference])
    same = passing = 0
    for route in physical_complements(graph, set()):
        if graph.circuit_count(route) != 1:
            continue
        passing += int(pins <= route)
        col = face_colors_from_tour(graph, route)
        if frozenset(f for f in protected if col[f] == col[reference]) == fixed:
            assert len(pins - route) == loss
            same += 1
    return same, passing, loss


def main():
    for k in range(3, 9):
        print('prism', k, '(Hamilton seeds, forbidden masks, marginal checks)', accurate_bounds(k))
    print('opposite-seed prism (edge, physical sites, certified lower odds, exact odds)', opposite_seed_certificate())
    q = PlaneMap.simple([(0, 1, 2, 3), (0, 3, 2, 1)])
    print('octagons (fixed-face routes, all-pass routes, fixed-face loss)', hard_chart(q, None))
    print('padded flags (fixed-face routes, all-pass routes, fixed-face loss)', hard_chart(q, 2))
    old = Graph(6, prism(3))
    old_ids = set(range(len(old.endpoints)))
    old.expand([{old.incident(v)[0]} for v in range(6)], 2)
    inflated = Host(old.endpoints)
    squares = inflated.squares()
    assert len(inflated.vertices) == 18 + 10 * 2 * 6 == 138 and len(squares) == 36
    assert all(not (row & old_ids) for row in squares)
    print('inflated graph (sites, internal squares)', len(Host(old.endpoints).vertices), len(squares))


if __name__ == '__main__':
    main()
