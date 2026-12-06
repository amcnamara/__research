"""A triangle factor and directed implications print a six-use signed SAT reduction."""

from collections import Counter
from dataclasses import dataclass
from functools import cache
from itertools import product

from compiling_cubic_exact_one_to_signed_rainbow_sat import COLORS, comparison_template, fits, port_pattern


PORT = (((0, 0), (1, 2)), ((0, 1), (2, 0)), ((0, 2), (1, 0)),
        ((0, 2), (2, 1)), ((1, 0), (2, 1)))
DIRECTIONS = ((1, 1, 2), (1, 2, 1), (1, 2, 2), (1, 1, 1))


def shifted(u, delta, scale):
    return tuple((x + scale*d) % 3 for x, d in zip(u, delta, strict=True))


@cache
def sparse_template():
    template = comparison_template(3)
    edges, labels = list(template.edges), template.labels.copy()
    clauses = []
    first = DIRECTIONS[0]
    root_lines = []
    for u in template.vertices:
        v, w = shifted(u, first, 1), shifted(u, first, -1)
        if u == min(u, v, w):
            root_lines.append((u, v, w))
            cycle = (labels[u, v], labels[v, w], labels[w, u])
            clauses.extend((cycle, tuple(-x for x in cycle)))
    for u in template.vertices:
        for current, following in zip(DIRECTIONS, DIRECTIONS[1:]):
            guard = tuple(labels[shifted(u, current, s), u] for s in (1,-1))
            for s in (1,-1):
                clauses.append((*guard, labels[u, shifted(u, following, s)]))
    # These separate output bits carry the same honest colors as their matching
    # core comparisons. Each needs just one implication from each possible tail.
    for j in COLORS:
        for a, b in PORT:
            u = tuple(a[int(i == j)] for i in COLORS)
            v = tuple(b[int(i == j)] for i in COLORS)
            edges.append((u, v))
            site = len(edges)
            for x, sign in ((u, 1), (v, -1)):
                guard = tuple(labels[shifted(x, DIRECTIONS[-1], s), x] for s in (1,-1))
                clauses.append((*guard, sign * site))
    return tuple(edges), tuple(clauses), tuple(root_lines)


def decode_port(bits):
    roles = {t for t in (0,1) if any(fits(port_pattern(PORT, t, c), bits) for c in COLORS)}
    assert len(roles) <= 1
    return next(iter(roles), 0)


@dataclass
class SparsePrint:
    source: tuple
    ports: dict
    names: tuple

    def clauses(self):
        _, rows, _ = sparse_template()
        for mapping in self.names:
            for row in rows:
                yield tuple(mapping[abs(x)-1] * (1 if x > 0 else -1) for x in row)

    def honest_arcs(self, bits):
        edges, _, _ = sparse_template()
        coloring = {}
        for row, mapping in zip(self.source, self.names, strict=True):
            chosen, = [i for i, v in enumerate(row) if bits[v]]
            for p, (u, v) in zip(mapping, edges, strict=True):
                arc = u[chosen], v[chosen]
                assert coloring.setdefault(p, arc) == arc
        return coloring

    def decode(self, word):
        return {v: decode_port(tuple(word[s] for s in port)) for v, port in self.ports.items()}


def compile_six(source):
    source = tuple(tuple(row) for row in source)
    if not source or any(len(row) != 3 or len(set(row)) != 3 for row in source):
        raise ValueError("expected proper nonempty exact-one triples")
    counts = Counter(v for row in source for v in row)
    if max(counts.values()) > 3:
        raise ValueError("the six-use claim requires at most three occurrences per old site")
    ports = {v: tuple(range(5*i+1, 5*i+6)) for i, v in enumerate(sorted(counts))}
    local_count = len(comparison_template(3).edges)
    next_site = 5*len(ports) + 1
    names = []
    for row in source:
        names.append((*range(next_site, next_site+local_count), *(p for v in row for p in ports[v])))
        next_site += local_count
    return SparsePrint(source, ports, tuple(names))
