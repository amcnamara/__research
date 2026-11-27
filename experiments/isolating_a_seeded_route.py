"""Exact checks of matching switches, rooted dual forests and signed boundary closures."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import prod

from counting_seed_exchanges import Host, determinant
from prescribed_planar_hamilton_edges import PlaneMap, truncation


def prism_map(k):
    return PlaneMap.simple([tuple(range(k)), tuple(reversed(range(k, 2 * k)))] + [
        ((i + 1) % k, i, i + k, (i + 1) % k + k) for i in range(k)])


class Union:
    def __init__(self, sites):
        self.p = {s: s for s in sites}

    def root(self, u):
        while self.p[u] != u:
            self.p[u] = self.p[self.p[u]]
            u = self.p[u]
        return u

    def join(self, u, v):
        p, q = self.root(u), self.root(v)
        self.p[q] = p
        return int(p != q)


def toggle_components(host, m0, m1):
    diff = m0 ^ m1
    union = Union(host.vertices)
    for e in diff:
        union.join(*host.ends[e])
    roots = sorted({union.root(host.ends[e][0]) for e in diff})
    return [frozenset(e for e in diff if union.root(host.ends[e][0]) == r) for r in roots]


def block_ranks(plane, mark, fixed, blocks, m0):
    dual = Union(range(len(plane.faces)))
    def ends(e):
        return tuple(side[0] for side in plane.sides[e])
    dual.join(*ends(mark))
    for e in fixed:
        assert dual.join(*ends(e))
    nodes = sorted({dual.root(v) for v in dual.p})
    def rank(lst):
        f = Union(nodes)
        return sum(f.join(*(dual.root(v) for v in ends(e))) for e in lst)
    defects = []
    for block in blocks:
        current = len(block) // 2
        a, b = block & m0, block - m0
        if rank(a) != current or rank(b) != current:
            return None
        defects.append(rank(block) - current)
    return defects


def expand(plane, m0, m1, mark):
    """Truncate at every vertex and lift both matching sectors."""
    def port(v, e):
        return 2 * e + plane.endpoints[e].index(v)

    faces, successor = [], {}
    for face in plane.faces:
        walk = []
        for i, (v, e) in enumerate(face):
            a, b = port(v, face[i - 1][1]), port(v, e)
            walk.extend((a, b))
            successor[b] = a
        faces.append(walk)
    for v in plane.vertices:
        ports = sorted(port(v, e) for e, ends in enumerate(plane.endpoints) if v in ends)
        a = ports[0]
        faces.append([a, successor[a], successor[successor[a]]])
    lifted = PlaneMap.simple(faces)
    ids = {pair: e for e, pair in enumerate(lifted.endpoints)}

    def outer(e):
        return ids[(2 * e, 2 * e + 1)]

    def match(m):
        edges = {outer(e) for e in m}
        for v in plane.vertices:
            other = tuple(sorted(port(v, e) for e, ends in enumerate(plane.endpoints)
                                 if v in ends and e not in m))
            edges.add(ids[other])
        return frozenset(edges)

    return lifted, match(m0), match(m1), outer(mark)


def kernel(matrix):
    """Rational column relations, returned in free-column order."""
    rows = [list(map(Fraction, row)) for row in matrix]
    width = len(rows[0])
    pivots = []
    for j in range(width):
        i = len(pivots)
        p = next((t for t in range(i, len(rows)) if rows[t][j]), None)
        if p is None:
            continue
        rows[i], rows[p] = rows[p], rows[i]
        rows[i] = [x / rows[i][j] for x in rows[i]]
        for s in range(len(rows)):
            if s != i and rows[s][j]:
                a = rows[s][j]
                rows[s] = [x - a * y for x, y in zip(rows[s], rows[i])]
        pivots.append(j)
    result = []
    for f in set(range(width)) - set(pivots):
        vec = [0] * width
        vec[f] = 1
        for i, j in enumerate(pivots):
            vec[j] = -rows[i][f]
        result.append(vec)
    return result


def blend(columns, coeffs):
    return tuple(sum(a * b for a, b in zip(row, coeffs)) for row in zip(*columns))


def check_pencil(plane, mark, fixed, blocks, m0):
    dual = Union(range(len(plane.faces)))
    for e in {mark} | fixed:
        assert dual.join(*(row[0] for row in plane.sides[e]))
    nodes = sorted({dual.root(f) for f in dual.p})[1:]

    def col(e):
        a, b = (dual.root(row[0]) for row in plane.sides[e])
        return tuple(int(v == a) - int(v == b) for v in nodes)

    states = []
    pencil = []
    for block in blocks:
        sides = [[col(e) for e in sorted(edges)] for edges in (block & m0, block - m0)]
        states.append(sides)
        d = len(sides[0])
        relations = kernel(zip(*sum(sides, [])))
        shared = [blend(sides[0], row[:d]) for row in relations]
        assert len(shared) == d - 1
        scaled = []
        for side in sides:
            for final in side:
                basis = [*shared, final]
                for rows in combinations(range(len(nodes)), d):
                    def minor(columns):
                        return determinant([[c[r] for c in columns] for r in rows])
                    det = minor(basis)
                    if det:
                        scale = minor(side) / det
                        assert scale
                        break
                else:
                    continue
                scaled.append(tuple(scale * v for v in final))
                break
        assert len(scaled) == 2
        pencil.append((shared, scaled))
    coeff = {}
    for bits in product(range(2), repeat=len(blocks)):
        cols = [c for group, bit in zip(states, bits) for c in group[bit]]
        coeff[bits] = determinant(zip(*cols))
    assert sorted(abs(v) for v in coeff.values()) == [0, 0, 1, 1]
    for signs in product((-2, -1, 0, 1, 2, 3), repeat=2):
        cols = []
        for z, (shared, scaled) in zip(signs, pencil):
            cols.extend([*shared, blend(scaled, (1, z))])
        value = determinant(zip(*cols))
        assert value == sum(c * prod(z ** b for z, b in zip(signs, bits))
                            for bits, c in coeff.items())
    # Read the normalized exchange matrix from the actual graph pencil.
    basis, alt, variable = [], [], []
    for shared, scaled in pencil:
        basis.extend(shared)
        variable.append(len(basis))
        basis.append(scaled[0])
        alt.append(scaled[1])
    det0 = determinant(zip(*basis))
    def cramer(j, col):
        copy = basis.copy()
        copy[j] = col
        return determinant(zip(*copy)) / det0
    matrix = [[cramer(j, v) for v in alt] for j in variable]
    assert matrix[0][0] == matrix[1][1] == 0
    scale = [1, -matrix[1][0] / matrix[0][1]]
    assert matrix[0][1] * scale[1] == -matrix[1][0] * scale[0]
    sign = [1 if v > 0 else -1 for v in scale]
    # Each side has its own activity; zero activities enforce arbitrary pins.
    for a, b, c, d in product((0, 1, 3), repeat=4):
        w0, w1 = (a, c), (b, d)
        weighted = [[int(i == j) * w0[j] + matrix[i][j] * sign[j] * w1[j]
                     for j in range(2)] for i in range(2)]
        assert determinant(weighted) == a * c + b * d
    return list(map(int, coeff.values()))


def prism_controls():
    plane = prism_map(5)
    m0, m1, mark = frozenset([0, 8, 12, 13, 14]), frozenset([2, 6, 10, 11, 14]), 3
    stats = []
    for level in range(3):
        host = Host(plane.endpoints)
        edges = frozenset(range(len(host.ends)))
        blocks = toggle_components(host, m0, m1)
        assert list(map(len, blocks)) == [4 * 3 ** level] * 2
        defects = block_ranks(plane, mark, m0 & m1, blocks, m0)
        assert defects == [1, 1]
        loops = []
        for bits in product(range(2), repeat=2):
            matching = m0
            for change, block in zip(bits, blocks):
                if change:
                    matching ^= block
            assert mark not in matching
            loops.append(host.cycles(edges - matching))
        assert loops == [1, 2, 2, 1]
        if not level:
            coeff = check_pencil(plane, mark, m0 & m1, blocks, m0)
        else:
            assert not host.squares()
        stats.append((len(plane.vertices), len(blocks[0]), loops))
        if level < 2:
            plane, m0, m1, mark = expand(plane, m0, m1, mark)
    return stats, coeff


def octagon_controls():
    square = PlaneMap.simple([(0, 1, 2, 3), (0, 3, 2, 1)])
    cube = PlaneMap.simple([(0, 3, 2, 1), (4, 5, 6, 7), (0, 1, 5, 4),
                            (1, 2, 6, 5), (2, 3, 7, 6), (3, 0, 4, 7)])
    results = []
    for q in (square, cube):
        g = truncation(q.corridor(2))
        pins = frozenset(i for i, wall in enumerate(g.walls) if
                         any(p[0] == 'R' for p in wall) and
                         any(p[0] == 'F' and p[1] >= len(q.faces) for p in wall))
        disks = g.disks(pins)
        defects = Counter()
        nodes = {v for wall in g.walls for v in wall}
        for mark in pins:
            def rank(edges):
                ds = Union(nodes)
                ds.join(*g.walls[mark])
                return sum(ds.join(*g.walls[e]) for e in edges)
            for a, b in disks:
                assert rank(a) == rank(b) == 4
                defect = rank(a | b) - 4
                assert defect in (3, 4)
                defects[defect] += 1
        hist = Counter()
        edges = frozenset(range(len(g.ends)))
        for bits in product(range(2), repeat=len(disks)):
            match = frozenset().union(*(disk[b] for disk, b in zip(disks, bits)))
            loops = g.circuit_count(edges - match)
            if not any(bits):
                base = loops
            assert (loops - base - sum(bits)) % 2 == 0
            hist[loops] += 1
        assert hist[1] == (2 if q is square else 0)
        assert sum(v for k, v in hist.items() if k % 2) == 2 ** (len(disks) - 1)
        results.append((len(g.vertices), dict(sorted(hist.items())), dict(defects)))
    return results


def punctured_prisms():
    """Fix a K4 seed and physically splice a punctured prism at each site."""
    local = prism_map(5)
    parts = 4
    ends, fixed, choices = [], set(), []
    # The four old sites are in cyclic order. Their noncycle chords are omitted.
    for u in range(parts):
        ids = {}
        for e, (a, b) in enumerate(local.endpoints):
            if 4 not in (a, b):
                ids[e] = len(ends)
                ends.append(((u, a), (u, b)))
        choices.append(tuple((frozenset(ids[e] for e in a), frozenset(ids[e] for e in b))
                             for a, b in [((0, 8), (10, 11)), ((12, 13), (2, 6))]))
    for u in range(parts):
        ends.append(((u, 0), ((u + 1) % parts, 3)))
    for u in range(parts // 2):
        fixed.add(len(ends))
        ends.append(((u, 9), (u + 2, 9)))
    host = Host(ends)
    edges = frozenset(range(len(ends)))
    histogram = Counter()
    for state in product(range(4), repeat=parts):
        matching = set(fixed)
        for s, (a, b) in zip(state, choices):
            matching.update(a[s & 1], b[s >> 1])
        loops = host.cycles(edges - matching)
        assert (loops == 1) == all(s in (0, 3) for s in state)
        histogram[loops] += 1
    assert histogram[1] == 2 ** parts
    return dict(sorted(histogram.items()))


def closures(m):
    n = 4 * m
    def local(x, exterior):
        pairs, exposed = [], []
        for i, bit in enumerate(x):
            a = 4 * i
            if exterior:
                pairs.append((a + bit, a + bit + 1))
                exposed.append((a if bit else a + 2, a + 3))
            elif bit:
                pairs.extend([(a, a + 3), (a + 1, a + 2)])
            else:
                pairs.extend([(a, a + 1), (a + 2, a + 3)])
        if exterior:
            for i, (_, last) in enumerate(exposed):
                pairs.append((last, exposed[(i + 1) % m][0]))
        assert sorted(v for p in pairs for v in p) == list(range(n))
        ordered = [sorted(p) for p in pairs]
        for (a, b), (c, d) in combinations(ordered, 2):
            assert not (a < c < b < d or c < a < d < b)
        perm = [None] * (n // 2)
        for a, b in pairs:
            if a % 2:
                a, b = b, a
            assert a % 2 == 0 and b % 2 == 1
            perm[a // 2] = b // 2
        sign = (-1) ** sum(a > b for a, b in combinations(perm, 2))
        return pairs, sign
    words = list(product((0, 1), repeat=m))
    inners = [local(x, False) for x in words]
    outers = [local(x, True) for x in words]
    for x, (inner, si) in zip(words, inners):
        winners = []
        for y, (outer, so) in zip(words, outers):
            ds = Union(range(n))
            loops = n - sum(ds.join(a, b) for a, b in inner + outer)
            assert loops == 1 + sum(a == b for a, b in zip(x, y))
            assert (-1) ** loops == (-1) ** (n // 2) * si * so
            if loops == 1:
                winners.append(y)
        assert winners == [tuple(1 - b for b in x)]
    return len(words) ** 2


if __name__ == '__main__':
    print('prism (sites, switch length, components) and signed coefficients', prism_controls())
    print('four punctured prisms on K4, circuit histogram', punctured_prisms())
    print('octagons (sites, loop histogram, root/block defects)', octagon_controls())
    print('noncrossing closure pairs', [closures(m) for m in range(1, 6)])
