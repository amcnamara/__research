"""Check the local ternary packings, one-triangle conversion, and global Hall test."""

from collections import deque
from functools import cache
from itertools import combinations
from random import Random

from pfaffian_prefix_quotients import delta


def parts(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


class Packing:
    def __init__(self, n, edges, odd_cliques):
        self.mask = (1 << n) - 1
        self.edges = set(edges)
        self.odd_cliques = set(odd_cliques)
        self.inc = {v: [e for e in self.edges if e & v] for v in parts(self.mask)}
        assert all(t.bit_count() % 2 and all(u | v in self.edges for u, v in combinations(parts(t), 2))
                   for t in self.odd_cliques)

        @cache
        def maximum(mask):
            if not mask:
                return ()
            v = mask & -mask
            best = maximum(mask ^ v)
            for e in self.inc[v]:
                if e & mask == e:
                    alt = (e,) + maximum(mask ^ e)
                    if len(alt) > len(best):
                        best = alt
            return best

        @cache
        def cover(mask):
            if not mask:
                return ()
            v = mask & -mask
            for t in sorted(self.odd_cliques, reverse=True) + self.inc[v]:
                if t & v and t & mask == t:
                    rest = cover(mask ^ t)
                    if rest is not None:
                        return (t,) + rest
            return None

        self.maximum = maximum
        self.cover = cover

    def pm(self, mask):
        return 2 * len(self.maximum(mask)) == mask.bit_count()

    def components(self, mask):
        while mask:
            root = mask & -mask
            comp = frontier = root
            while frontier:
                new = 0
                for v in parts(frontier):
                    for e in self.inc[v]:
                        new |= e
                frontier = new & mask & ~comp
                comp |= frontier
            mask ^= comp
            yield comp

    def gallai(self, mask):
        size = len(self.maximum(mask))
        d = sum(v for v in parts(mask) if len(self.maximum(mask ^ v)) == size)
        a = 0
        for v in parts(d):
            for e in self.inc[v]:
                a |= e & mask & ~d
        return tuple(self.components(d)), a

    def check_hall(self):
        d, a = self.gallai(self.mask)
        bad = []
        barriers = 0
        for c in d:
            near = self.maximum(c)
            assert 2 * len(near) + 1 == c.bit_count()
            internal = [t for t in self.odd_cliques if t & c == t]
            if any(self.pm(c ^ t) for t in internal):
                continue
            assert self.cover(c) is None
            for t in internal:
                rest = c ^ t
                _, barrier = self.gallai(rest)
                odd = sum(h.bit_count() % 2 for h in self.components(rest ^ barrier))
                assert odd > barrier.bit_count()
                barriers += 1
            neighbors = 0
            for v in parts(c):
                for e in self.inc[v]:
                    neighbors |= e & a
            bad.append(neighbors)
        # Direct Hall enumeration independent of the tiling search.
        for subset in range(1 << len(bad)):
            neighbors = 0
            for i, row in enumerate(bad):
                if subset >> i & 1:
                    neighbors |= row
            if subset.bit_count() > neighbors.bit_count():
                assert self.cover(self.mask) is None
                return barriers
        assert self.cover(self.mask) is not None
        return barriers

    def one_clique(self, tiling, matching):
        exposed = self.mask ^ sum(matching)
        assert exposed.bit_count() == 1
        tile_of = {v: t for t in tiling for v in parts(t)}
        adj = {t: {} for t in tiling}
        for e in matching:
            a, b = (tile_of[v] for v in parts(e))
            if a != b:
                adj[a][b] = adj[b][a] = e
        seen = set()
        chosen = []
        keep = None
        for root in tiling:
            if root in seen:
                continue
            seen.add(root)
            parent = {root: None}
            depth = {root: 0}
            order = []
            queue = deque([root])
            while queue:
                x = queue.popleft()
                order.append(x)
                for y in adj[x]:
                    if y not in seen:
                        parent[y] = x
                        depth[y] = depth[x] + 1
                        queue.append(y)
                        seen.add(y)
            marks = {x for x in order if x.bit_count() % 2}
            if tile_of[exposed] in parent:
                assert len(marks) % 2 == 1
                keep = max(marks, key=depth.get)
                marks.remove(keep)
            else:
                assert len(marks) % 2 == 0
            for x in reversed(order):
                p = parent[x]
                if x in marks:
                    assert p is not None
                    chosen.append(adj[p][x])
                    marks.symmetric_difference_update({p})
        covered = sum(chosen)
        assert not (covered & keep)
        for tile in tiling:
            if tile == keep:
                continue
            left = tile & ~covered
            remaining = list(parts(left))
            assert len(remaining) % 2 == 0
            for u, v in zip(remaining[::2], remaining[1::2]):
                assert u | v in self.edges
                chosen.append(u | v)
        assert sum(chosen) == self.mask ^ keep and len(chosen) * 2 + keep.bit_count() == self.mask.bit_count()
        assert self.pm(self.mask ^ keep)
        return keep


class Gadget:
    def __init__(self):
        self.n = 0
        self.edges = []
        self.triangles = []

    def v(self):
        self.n += 1
        return 1 << (self.n - 1)

    def edge(self, a, b):
        self.edges.append(a | b)

    def flip(self, p):
        q = self.v()
        self.edge(p, q)
        return q

    def triangle(self):
        ports = [self.v() for _ in range(3)]
        self.triangles.append(sum(ports))
        for u, v in combinations(ports, 2):
            self.edge(u, v)
        return ports

    def ports(self, table):
        support = {i for i in range(8) if table >> i & 1}
        comp = [i for i in support if (7 ^ i) in support]
        if len(comp) == 2:
            flip = next(m for m in range(8) if {(i ^ m).bit_count() for i in support} == {0, 2, 3}
                        and len(support) == 5)
            return [self.flip(v) if not (flip >> i & 1) else v
                    for i, v in enumerate(self.triangle())]
        if not support:
            self.v()
            return [self.v() for _ in range(3)]
        extend = lambda a: a | ((a.bit_count() % 2) << 3)
        anchor = extend(next(iter(comp or support)))
        lifted = {extend(i) ^ anchor for i in support}
        core = [self.v() for _ in range(4)]
        ports = [self.flip(v) for v in core]
        for i, j in combinations(range(4), 2):
            if (1 << i) | (1 << j) in lifted:
                self.edge(core[i], core[j])
        for i in range(4):
            if anchor >> i & 1:
                ports[i] = self.flip(ports[i])
        self.edge(ports.pop(), self.triangle()[0])
        return ports


def check_local():
    count = 0
    for table in range(256):
        if not delta(table):
            continue
        gadget = Gadget()
        ports = gadget.ports(table)
        g = Packing(gadget.n, gadget.edges, gadget.triangles)
        for a in range(8):
            removed = sum(p for i, p in enumerate(ports) if a >> i & 1)
            assert (g.cover(g.mask ^ removed) is not None) == bool(table >> a & 1)
            count += 1
    return count


def graph_cases():
    for n in range(1, 6):
        es = [sum(pair) for pair in combinations([1 << i for i in range(n)], 2)]
        for word in range(1 << len(es)):
            edges = {e for i, e in enumerate(es) if word >> i & 1}
            triangles = [sum(t) for t in combinations([1 << i for i in range(n)], 3)
                         if all(sum(p) in edges for p in combinations(t, 2))]
            for allowed in range(1 << len(triangles)):
                yield Packing(n, edges, [t for i, t in enumerate(triangles) if allowed >> i & 1])
    rng = Random(3031)
    for _ in range(150):
        n = rng.choice((7, 9, 10, 11, 12))
        bits = [1 << i for i in range(n)]
        edges = {sum(pair) for pair in combinations(bits, 2) if rng.random() < 0.45}
        triangles = [sum(t) for t in combinations(bits, 3)
                     if all(sum(p) in edges for p in combinations(t, 2)) and rng.randrange(2)]
        yield Packing(n, edges, triangles)
    # Three prescribed tiles joined by a chain, forcing the conversion to discard two triangles.
    bits = [1 << i for i in range(9)]
    tris = [bits[3 * i:3 * i + 3] for i in range(3)]
    edges = {sum(p) for t in tris for p in combinations(t, 2)}
    yield Packing(9, edges | {bits[2] | bits[3], bits[5] | bits[6]}, [sum(t) for t in tris])
    # A factor-critical 7-cycle with a three-spoke modification can carry a nonremovable triangle.
    n = 7
    edge_sets = [{(i, (i + 1) % n) for i in range(n)} | {(0, 3), (3, 5), (0, 5)}]
    for es in edge_sets:
        edges = {(1 << i) | (1 << j) for i, j in es}
        yield Packing(n, edges, [1 | (1 << 3) | (1 << 5)])


def large_cliques():
    rng = Random(3127)
    controls = 0
    for r in range(3, 8):
        ports = [1 << i for i in range(r)]
        for baseline in range(2):
            n = r + 3 + ((r + 3) % 2 != baseline)
            private = [1 << i for i in range(r, n)]
            edges = {sum(p) for p in combinations(ports + private, 2)}
            terms = [rng.randrange(1 << r) for _ in range(3)]
            cliques = []
            for term in terms:
                padding = max(0, 3 - term.bit_count())
                if (term.bit_count() + padding) % 2 == 0:
                    padding += 1
                cliques.append(term | sum(private[:padding]))
            g = Packing(n, edges, cliques)
            for x in range(1 << r):
                allowed = x.bit_count() % 2 == baseline or any(x & term == 0 for term in terms)
                assert (g.cover(g.mask ^ x) is not None) == allowed
                controls += 1
    groups = [tuple(1 << (5 * k + i) for i in range(5)) for k in range(3)]
    edges = {sum(p) for group in groups for p in combinations(group, 2)}
    edges.update(groups[i][-1] | groups[i + 1][0] for i in (0, 1))
    cliques = [sum(group) for group in groups]
    g = Packing(15, edges, cliques)
    assert g.one_clique(cliques, g.maximum(g.mask)) in cliques
    assert g.check_hall() == 0
    return controls


def main():
    local = check_local()
    high_arity = large_cliques()
    total = reductions = multiple = barriers = 0
    for g in graph_cases():
        total += 1
        barriers += g.check_hall()
        p, m = g.cover(g.mask), g.maximum(g.mask)
        if p is not None and 2 * len(m) + 1 == g.mask.bit_count():
            g.one_clique(p, m)
            reductions += 1
            if sum(t.bit_count() == 3 for t in p) >= 3:
                multiple += 1
    assert local == 1248 and multiple >= 1 and barriers >= 1
    print(f"{local} local support values, {total} marked graphs, "
          f"{reductions} explicit single-triangle conversions ({multiple} from at least three), "
          f"{barriers} internal Tutte barriers, {high_arity} unate-DNF tests and one three-K5 conversion")


if __name__ == "__main__":
    main()
