"""Compile a positive cubic exact-one instance to the signed rainbow SAT promise at degree five."""

from collections import defaultdict
from dataclasses import dataclass
from functools import cache
from itertools import product

from compiling_cubic_exact_one_to_signed_rainbow_sat import COLORS, comparison_template
from six_occurrences_for_the_signed_rainbow_sat_promise import PORT, DIRECTIONS, decode_port, shifted


@cache
def five_block():
    graph = comparison_template(3)
    first = DIRECTIONS[0]
    edges = list(graph.edges)
    rows = []
    def new_edge(u, v):
        edges.append((u, v))
        return len(edges)

    leaves_to_force = defaultdict(list)
    for u in graph.vertices:
        v, w = shifted(u, first, 1), shifted(u, first, -1)
        if u == min(u, v, w):
            circuit = (graph.labels[u,v], graph.labels[v,w], graph.labels[w,u])
            rows.extend((circuit, tuple(-x for x in circuit)))
        leaves_to_force[u].extend(graph.labels[u, shifted(u, d, s)]
                                  for d in DIRECTIONS[1:] for s in (1,-1))

    for j, side in product(COLORS, (0,1)):
        for a,b in PORT:
            u = tuple(a[int(k == j)] for k in COLORS)
            v = tuple(b[int(k == j)] for k in COLORS)
            out = new_edge(u, v)
            leaves_to_force[u].append(out)
            leaves_to_force[v].append(-out)
    assert len(edges) == 138

    for u in graph.vertices:
        v, w = shifted(u, first, 1), shifted(u, first, -1)
        x, y = graph.labels[u,v], graph.labels[u,w]
        a, b = new_edge(u,v), new_edge(u,w)
        rows.extend(((-x,-y,a), (-a,-y,b)))

        def child(parent):
            left, right = parent
            next_left, next_right = new_edge(u,v), new_edge(u,w)
            rows.extend(((-left,-right,next_left), (-left,-right,next_right)))
            return next_left, next_right

        start = child((a,b))
        branch, last = child(start), child(start)
        terminals = (child(branch), child(branch), last)
        tasks = leaves_to_force[u]
        assert 6 <= len(tasks) <= 12
        for i, target in enumerate(tasks):
            left, right = terminals[i//4]
            rows.append((-left,-right,target))
    return tuple(edges), tuple(rows)


@dataclass
class FiveUsePrint:
    source: tuple
    names: tuple
    interfaces: dict

    def clauses(self):
        _, rows = five_block()
        for mapping in self.names:
            for row in rows:
                yield tuple(mapping[abs(x)-1] * (1 if x > 0 else -1) for x in row)

    def honest_arcs(self, bits):
        edges, _ = five_block()
        colors = {}
        for clause, mapping in zip(self.source, self.names, strict=True):
            k, = [i for i, v in enumerate(clause) if bits[v]]
            for name, (u,v) in zip(mapping, edges, strict=True):
                arc = u[k], v[k]
                assert colors.setdefault(name, arc) == arc
        return colors

    def decode(self, bits):
        return {v: int(sum(decode_port(tuple(bits[n] for n in bank)) for bank in banks) >= 2)
                for v, banks in self.interfaces.items()}


def interface_cycle(source, width, *, arities=(3,)):
    source = tuple(tuple(row) for row in source)
    if not source or any(len(row) not in arities or len(set(row)) != len(row) for row in source):
        raise ValueError("expected nonempty proper exact-one scopes of a supported arity")
    occurrences = defaultdict(list)
    for i, row in enumerate(source):
        for j, v in enumerate(row):
            occurrences[v].append((i,j))
    if any(len(occ) != 3 for occ in occurrences.values()):
        raise ValueError("every original site must occur exactly three times")

    # A cycle of three pairwise interfaces gives the same counts at every block.
    next_site = 1
    selected = {}
    interfaces = {}
    for v, occ in sorted(occurrences.items()):
        banks = [tuple(range(next_site + width*i, next_site + width*(i+1))) for i in COLORS]
        interfaces[v] = tuple(banks)
        for i, incidence in enumerate(occ):
            selected[incidence] = (*banks[i-1], *banks[i])
        next_site += 3*width
    return source, selected, interfaces, next_site


def compile_five(source):
    source, selected, interfaces, next_site = interface_cycle(source, 5)
    edges, _ = five_block()
    private_tail = len(edges) - 138
    names = []
    for i in range(len(source)):
        core = tuple(range(next_site, next_site+108))
        outputs = tuple(p for j in COLORS for p in selected[i,j])
        clones = tuple(range(next_site+108, next_site+108+private_tail))
        names.append((*core, *outputs, *clones))
        next_site += 108 + private_tail
    return FiveUsePrint(source, tuple(names), interfaces)
