"""Test signed term compilation and matching obstructions for implicit odd word tiles."""

from functools import cache
from itertools import combinations, product
from random import Random

from triangle_packing_quotients import Packing, parts


def clique(vertices):
    return {u | v for u, v in combinations(parts(vertices), 2)}


class Graph:
    def __init__(self, vertices, edges):
        self.vertices = vertices
        self.edges = edges
        neighbors = {u: 0 for u in parts(vertices)}
        for e in edges:
            u, v = parts(e)
            neighbors[u] |= v
            neighbors[v] |= u

        @cache
        def pm(mask):
            if mask.bit_count() % 2:
                return False
            if not mask:
                return True
            u = min(parts(mask), key=lambda v: (mask & neighbors[v]).bit_count())
            return any(pm(mask ^ u ^ v) for v in parts(mask & neighbors[u]))

        self.pm = pm


def bitset(number, offset):
    return ((1 << number) - 1) << offset


class ExceptionGadget:
    def __init__(self, r, baseline, extra, rng):
        self.r = r
        k = 2 * r + 2
        k += k % 2 != baseline
        self.k = k
        self.core = bitset(k, 0)
        self.independent = bitset(r, k)
        self.ports = bitset(r, k + r)
        self.local = self.core | self.independent | self.ports
        self.vertices = self.local | bitset(extra, k + 2 * r)
        self.edges = clique(self.core)
        for i in range(r):
            q = 1 << (k + i)
            p = q << r
            self.edges.add(p | q)
            for v in parts(self.core):
                self.edges.add(v | q)
        exterior = self.vertices & ~self.local
        for u, v in combinations(parts(exterior | self.ports), 2):
            if (u | v) & exterior and rng.randrange(2):
                self.edges.add(u | v)
        self.g = Graph(self.vertices, self.edges)

    def tile(self, a):
        return self.core | (a << self.k)

    def augmented(self, c, ones, zeros):
        if self.core & ~c or self.tile(ones) & ~c or ones & zeros:
            return False
        h = c & ~self.tile(ones)
        w = (self.independent & h) & ~(zeros << self.k)
        edges = {e for e in self.edges if not e & ~h}
        edges |= clique(w)
        if h.bit_count() % 2:
            fresh = 1 << self.vertices.bit_length()
            h |= fresh
            edges.update(fresh | v for v in parts(w))
        return Graph(h, edges).pm(h)


    def augmented_blocks(self, c, blocks):
        if self.core & ~c:
            return False
        h = c ^ self.core
        edges = {e for e in self.edges if e & h == e}
        all_vertices = h
        next_vertex = self.vertices.bit_length()

        def vertex():
            nonlocal next_vertex, all_vertices
            v = 1 << next_vertex
            next_vertex += 1
            all_vertices |= v
            return v

        slacks = 0
        for indices, table in blocks:
            active = [i for i in indices if (1 << (self.k + i)) & c]
            support = set()
            for a in range(1 << len(active)):
                projected = sum((a >> active.index(i) & 1) << j
                                for j, i in enumerate(indices) if i in active)
                if table >> projected & 1:
                    support.add(a | ((a.bit_count() % 2) << len(active)))
            if not support:
                return False
            if not active:
                continue
            anchor = min(support)
            core = [vertex() for _ in range(len(active) + 1)]
            ports = [vertex() for _ in core]
            edges.update(u | v for u, v in zip(core, ports))
            for i, j in combinations(range(len(core)), 2):
                if anchor ^ (1 << i) ^ (1 << j) in support:
                    edges.add(core[i] | core[j])
            for i, v in enumerate(ports):
                if anchor >> i & 1:
                    ports[i] = vertex()
                    edges.add(ports[i] | v)
            for i, v in zip(active, ports):
                edges.add((1 << (self.k + i)) | v)
            slacks |= ports[-1]
        if h.bit_count() % 2:
            slacks |= vertex()
        edges.update(clique(slacks))
        return Graph(all_vertices, edges).pm(all_vertices)


def pair_controls():
    rng = Random(31329)
    cases = positive = 0
    for r in range(1, 6):
        for base in range(2):
            g = ExceptionGadget(r, base, 3, rng)
            for _ in range(65):
                order = list(range(r))
                rng.shuffle(order)
                blocks = []
                while order:
                    indices = order[:2]
                    del order[:2]
                    blocks.append((indices, rng.randrange(1, (1 << (1 << len(indices))))))
                c = g.core | (rng.getrandbits(g.vertices.bit_length()) & g.vertices)
                if not c.bit_count() % 2:
                    c ^= 1 << g.k
                actual = g.augmented_blocks(c, blocks)
                expected = False
                for a in range(1 << r):
                    if a.bit_count() % 2 == base or g.tile(a) & ~c:
                        continue
                    if all(t >> sum((a >> i & 1) << j for j, i in enumerate(block)) & 1
                           for block, t in blocks) and g.g.pm(c ^ g.tile(a)):
                        expected = True
                assert actual == expected
                cases += 1
                positive += actual
    assert 0 < positive < cases
    return cases, positive


def star_controls():
    families = [[(0, 1, 2)] * 3, list(combinations(range(4), 3))]
    totals = []
    for clauses in families:
        n = 1 + max(max(row) for row in clauses)
        blocks = [[3 * j + i for j, row in enumerate(clauses) for i, v in enumerate(row) if v == u]
                  for u in range(n)]
        assert all(len(b) == 3 for b in blocks)
        source = sum(all(sum(a >> i & 1 for i in row) == 1 for row in clauses)
                     for a in range(1 << n))
        hub = 0
        for choices in product(range(3), repeat=len(clauses)):
            bits = sum(1 << (3 * j + c) for j, c in enumerate(choices))
            accepts = (bits.bit_count() % 2 != len(clauses) % 2
                       or all(len({bits >> i & 1 for i in block}) == 1 for block in blocks))
            hub += accepts
        assert hub == source
        totals.append(hub)
    return totals


def signed_gadgets():
    rng = Random(310803)
    local = augment = supported = residuals = 0
    for r in range(1, 6):
        for baseline in range(2):
            g = ExceptionGadget(r, baseline, 3, rng)
            terms = []
            for _ in range(5):
                ones = rng.randrange(1 << r)
                zeros = rng.randrange(1 << r) & ~ones
                terms.append((ones, zeros))
            for a in range(1 << r):
                mask = g.local ^ (a << (g.k + r))
                eligible = [b for b in range(1 << r) if b.bit_count() % 2 != baseline
                            and any(b & y == y and not b & z for y, z in terms)]
                actual = g.g.pm(mask) or any(not g.tile(b) & ~mask and g.g.pm(mask ^ g.tile(b))
                                            for b in eligible)
                expected = a.bit_count() % 2 == baseline or a in eligible
                assert actual == expected
                local += 1
                if a.bit_count() % 2 != baseline:
                    t = g.tile(a)
                    for v in parts(t):
                        assert g.g.pm(t ^ v)
                        residuals += 1
                    for _ in range(5):
                        outside_q = r - a.bit_count()
                        core_removed = sum(rng.sample(list(parts(g.core)), rng.randint(0, outside_q)))
                        q_removed = (rng.randrange(1 << r) & a) << g.k
                        removed = core_removed | q_removed
                        if removed.bit_count() % 2:
                            assert g.g.pm(t ^ removed)
                            residuals += 1
            for _ in range(40):
                free_bits = g.vertices & ~g.core
                c = g.core | (rng.getrandbits(g.vertices.bit_length()) & free_bits)
                if not c.bit_count() % 2:
                    c ^= 1 << g.k
                for y, z in terms:
                    actual = g.augmented(c, y, z)
                    expected = any(a.bit_count() % 2 != baseline and a & y == y and not a & z
                                   and not g.tile(a) & ~c and g.g.pm(c ^ g.tile(a))
                                   for a in range(1 << r))
                    assert actual == expected
                    augment += 1
                    supported += actual
    assert 0 < supported < augment
    return local, augment, supported, residuals


def general_hall():
    rng = Random(9403)
    tested = noncliques = mixed_crossings = 0
    for n in (5, 6, 7, 8, 9):
        verts = (1 << n) - 1
        for _ in range(70):
            edges = {e for e in clique(verts) if rng.random() < 0.55}
            fast = Graph(verts, edges)
            graph = Packing(n, edges, [])
            candidates = []
            for t in range(1, verts + 1):
                if t.bit_count() not in (3, 5, 7) or not all(fast.pm(t ^ v) for v in parts(t)):
                    continue
                if len(list(graph.components(t))) != 1:
                    continue
                boundary = 0
                for e in edges:
                    if e & t and e & ~t:
                        boundary |= e & t
                if all(fast.pm(t ^ s) for s in range(t + 1)
                       if not s & ~boundary and s.bit_count() % 2):
                    candidates.append(t)
            tiles = set(rng.sample(candidates, min(len(candidates), 5)))
            noncliques += sum(bool(clique(t) - edges) for t in tiles)

            @cache
            def can_cover(mask):
                if fast.pm(mask):
                    return True
                return any(not t & ~mask and can_cover(mask ^ t) for t in tiles)

            comps, a = graph.gallai(verts)
            bad = [c for c in comps if not any(not t & ~c and fast.pm(c ^ t) for t in tiles)]
            counts = []
            for c in bad:
                assert not can_cover(c)
                adjacent = 0
                for e in edges:
                    if e & c:
                        adjacent |= a & e
                counts.append(adjacent)
            halls = True
            for s in range(1 << len(bad)):
                neighbors = 0
                for i, h in enumerate(counts):
                    if s >> i & 1:
                        neighbors |= h
                if neighbors.bit_count() < s.bit_count():
                    halls = False
            assert halls == can_cover(verts)
            for t in tiles:
                if sum(bool(t & c) for c in bad) >= 2:
                    mixed_crossings += 1
            tested += 1
    assert noncliques
    return tested, noncliques, mixed_crossings


if __name__ == "__main__":
    local, augment, yes, residuals = signed_gadgets()
    graphs, irregular, crossing = general_hall()
    pairs, pair_yes = pair_controls()
    stars = star_controls()
    print(f"{local} signed-DNF word checks, {augment} term/component matching equivalences "
          f"({yes} yes), {residuals} implicit-tile residual matchings, "
          f"{graphs} global Hall comparisons ({irregular} nonclique tiles, {crossing} meeting two bad components), "
          f"{pairs} disjoint-binary-block comparisons ({pair_yes} yes), cubic star counts {stars}")
