"""A proper signed ternary reduction using tensor powers of the three-color graph."""

from collections import Counter
from dataclasses import dataclass
from functools import cache
from itertools import combinations, product


COLORS = range(3)
PORT_EDGES = (
    ((0, 0), (1, 2)),
    ((0, 0), (2, 1)),
    ((0, 1), (2, 0)),
    ((0, 2), (1, 0)),
    ((1, 2), (2, 1)),
)


@dataclass
class Template:
    vertices: tuple
    edges: tuple
    clauses: tuple
    labels: dict


@cache
def comparison_template(arity):
    vertices = tuple(product(COLORS, repeat=arity))
    neighbors = {u: [v for v in vertices if all(a != b for a, b in zip(u, v))]
                 for u in vertices}
    edges = tuple((u, v) for u in vertices for v in neighbors[u] if u < v)
    labels = {}
    for site, (u, v) in enumerate(edges, 1):
        labels[u, v] = site
        labels[v, u] = -site
    clauses = []
    for u, v in edges:
        w = tuple(3 - a - b for a, b in zip(u, v))
        if w <= v:
            continue
        for p, q, r in product(neighbors[u], neighbors[v], neighbors[w]):
            row = (labels[u, p], labels[v, q], labels[w, r])
            if len({abs(lit) for lit in row}) == 3:
                clauses.append(row)
    return Template(vertices, edges, tuple(clauses), labels)


def port_pattern(edges, role, color):
    """Signed coordinates that must point out of this winner slice."""
    return tuple(i if u[role] == color else -i
                 for i, (u, v) in enumerate(edges, 1) if color in (u[role], v[role]))


def fits(signed_coordinates, bits):
    return all(bits[abs(lit) - 1] == (lit > 0) for lit in signed_coordinates)


@cache
def port_roles(bits):
    return frozenset(t for t in range(2) if any(
        fits(port_pattern(PORT_EDGES, t, c), bits) for c in COLORS))


def translated(lit, mapping):
    value = mapping[abs(lit)]
    return value if lit > 0 else -value


def embedded_names():
    labels = comparison_template(3).labels
    names = []
    for position in COLORS:
        def lift(vertex):
            return tuple(vertex[int(choice == position)] for choice in COLORS)
        names.append(tuple(labels[lift(u), lift(v)] for u, v in PORT_EDGES))
    assert len({abs(site) for names_at_position in names for site in names_at_position}) == 15
    return tuple(names)


@dataclass
class RainbowPrint:
    old_rows: tuple
    ports: dict
    maps: tuple
    site_count: int

    def rows(self):
        local_rows = comparison_template(3).clauses
        for mapping in self.maps:
            for row in local_rows:
                yield tuple(translated(lit, mapping) for lit in row)

    def decode(self, bits):
        decoded = {}
        for v, port in self.ports.items():
            roles = port_roles(tuple(bits[p] for p in port))
            if len(roles) > 1:
                raise AssertionError("ambiguous five-comparison port")
            decoded[v] = next(iter(roles), 0)
        return decoded

    def honest_arcs(self, old_bits):
        arcs = {}
        local_edges = comparison_template(3).edges
        for row, mapping in zip(self.old_rows, self.maps, strict=True):
            choices = [i for i, v in enumerate(row) if old_bits[v]]
            if len(choices) != 1:
                raise ValueError("source word must satisfy exact-one")
            k, = choices
            for name, (u, v) in enumerate(local_edges, 1):
                target = mapping[name]
                arc = (u[k], v[k]) if target > 0 else (v[k], u[k])
                if arcs.setdefault(abs(target), arc) != arc:
                    raise AssertionError("inconsistent shared color")
        return arcs


def compile_exact_one(old_rows):
    old_rows = tuple(tuple(row) for row in old_rows)
    if not old_rows or any(len(row) != 3 or len(set(row)) != 3 for row in old_rows):
        raise ValueError("expected nonempty proper exact-one triples")
    original = sorted({v for row in old_rows for v in row})
    ports = {v: tuple(range(5*i + 1, 5*i + 6)) for i, v in enumerate(original)}
    next_site = 5 * len(original)
    roles = embedded_names()
    edge_count = len(comparison_template(3).edges)
    maps = []
    for row in old_rows:
        mapping = [0] * (edge_count + 1)
        for old_site, role in zip(row, roles, strict=True):
            for local, target in zip(role, ports[old_site], strict=True):
                mapping[abs(local)] = target if local > 0 else -target
        for local in range(1, edge_count + 1):
            if not mapping[local]:
                next_site += 1
                mapping[local] = next_site
        maps.append(tuple(mapping))
    return RainbowPrint(old_rows, ports, tuple(maps), next_site)


def regularize_five(old_rows):
    """Retain fifteen signed copies and fill the deficit with positive transversals."""
    old_rows = tuple(old_rows)
    counts = Counter(abs(v) for row in old_rows for v in row)
    if not counts or max(counts.values()) > 5 or any(
            len(row) != 3 or len({abs(v) for v in row}) != 3 or 0 in row for row in old_rows):
        raise ValueError("expected proper ternary rows with at most five occurrences per site")
    copies = {(v, s, i): 15*k + 5*s + i + 1
              for k, v in enumerate(sorted(counts)) for s in COLORS for i in range(5)}
    rows = [tuple(copies[abs(lit), s, i] * (1 if lit > 0 else -1) for lit in row)
            for s in COLORS for i in range(5) for row in old_rows]
    for v, count in counts.items():
        for j in range(5 - count):
            for i in range(5):
                rows.append(tuple(copies[v, s, (i + s*j) % 5] for s in COLORS))
    return tuple(rows), copies


def positive_graph_rows(edges):
    """Split graph-edge ports by paths of paired rainbow triples."""
    incident = {}
    rows = []
    last = 0
    for u, v in edges:
        if u == v:
            raise ValueError("expected a loopless graph")
        a, b, c = range(last + 1, last + 4)
        last = c
        incident.setdefault(u, []).append(a)
        incident.setdefault(v, []).append(b)
        rows.append((a, b, c))
    for ports in incident.values():
        for x, y in zip(ports, ports[1:]):
            a, b = last + 1, last + 2
            last += 2
            rows.extend(((x, a, b), (y, a, b)))
    return tuple(rows), incident
