"""Independent small packing check for nested term predicates with optional deletions."""

from functools import cache
from itertools import combinations
from random import Random

from pfaffian_prefix_quotients import delta
from signed_dnf_parity_quotients import ExceptionGadget, Graph, parts
from triangle_packing_quotients import Gadget


def term_test(g, component, blocks):
    h = component ^ g.core
    active = h
    edges = {e for e in g.edges if e & h == e}
    tiles = set()
    offset = g.vertices.bit_length()
    for scope, table in blocks:
        local = Gadget()
        ports = local.ports(table)
        active |= ((1 << local.n) - 1) << offset
        edges.update(e << offset for e in local.edges)
        tiles.update(t << offset for t in local.triangles)
        for i, p in zip(scope, ports):
            q = 1 << (g.k + i)
            if q & component:
                edges.add(q | (p << offset))
        offset += local.n
    base = Graph(active, edges)

    @cache
    def pack(mask):
        if base.pm(mask):
            return True
        return any(t & mask == t and pack(mask ^ t) for t in tiles)

    return pack(active)


def check():
    rng = Random(94012)
    good = [t for t in range(1, 256) if delta(t)]
    exceptional = [sum(1 << (i ^ shift) for i in range(8) if i.bit_count() != 1)
                   for shift in range(8)]
    tests = yes = residual = 0
    for r in (3, 6):
        for baseline in range(2):
            g = ExceptionGadget(r, baseline, 3, rng)
            for _ in range(80):
                order = list(range(r))
                rng.shuffle(order)
                blocks = [(order[i:i+3], rng.choice(exceptional if rng.randrange(2) else good))
                          for i in range(0, r, 3)]
                c = g.core | (g.vertices & rng.getrandbits(g.vertices.bit_length()))
                if not c.bit_count() % 2:
                    c ^= 1 << g.k
                actual = term_test(g, c, blocks)
                expected = any(
                    a.bit_count() % 2 != baseline and g.tile(a) & c == g.tile(a)
                    and all((t >> sum(((a >> i) & 1) << j for j, i in enumerate(scope))) & 1
                            for scope, t in blocks) and g.g.pm(c ^ g.tile(a))
                    for a in range(1 << r)
                )
                assert actual == expected
                tests += 1
                yes += actual
                residual += any(t in exceptional for _, t in blocks)
    assert 0 < yes < tests
    return tests, yes, residual


def star():
    edges = list(combinations(range(4), 2))
    scopes = [[i for i, e in enumerate(edges) if v in e] for v in range(4)]
    good = [t for t in range(256) if delta(t)]
    rng = Random(91052)
    tested = 0
    for t in range(256):
        if delta(t):
            continue
        tables = [t] + rng.choices(good, k=3)
        source = stars = 0
        for word in range(1 << 6):
            values = [[(word >> i) & 1 for i in scope] for scope in scopes]
            source += all((table >> sum(v << j for j, v in enumerate(row))) & 1
                          for row, table in zip(values, tables))
        for leaf_values in range(1 << 6):
            hub = [sum(((leaf_values >> i) & 1) << j for j, i in enumerate(scope))
                   for scope in scopes]
            assert sum(v.bit_count() for v in hub) % 2 == 0
            stars += all(table & (1 << v) for table, v in zip(tables, hub))
        assert stars == source
        tested += 1
    return tested


if __name__ == "__main__":
    tests, yes, special = check()
    print(f"{tests} ternary term/component comparisons ({yes} yes, {special} with a residual table), "
          f"{star()} non-delta star controls")
