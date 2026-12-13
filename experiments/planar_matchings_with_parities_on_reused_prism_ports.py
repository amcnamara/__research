"""Acquire a planar matching and extra label equations from the actual two-name prism."""

from functools import partial

import networkx as nx

from disjoint_name_pairs_at_the_original_planar_sat_floor import saturated_component_checks
from joining_cyclic_planar_sat_piece_interfaces import NumberedCyclicSAT
from named_parities_on_observed_planar_sat_fibers import physical_checks
from perfect_matchings_in_received_exact_one_prism_ports import EmptyShore, ReceivedMatchingReference
from planar_physical_parity_joins import orient_plane
from signed_prism_ports_as_general_perfect_matchings import PortGraph, feasible, recovered_rows
from toroidal_cold_clause_partition import integer_pfaffian


def edge(a, b):
    return (a, b) if a < b else (b, a)


def plane_signs(graph):
    """One coherent order of endpoints per edge, independently in each component."""
    planar, embedding = nx.check_planarity(graph)
    if not planar:
        raise ValueError("the acquired unconditioned matching graph is nonplanar")
    signs = {}
    for component in nx.connected_components(graph):
        if len(component) == 1:
            continue
        verts = sorted(component)
        local = {x: i for i, x in enumerate(verts)}
        edges = sorted({edge(local[a], local[b]) for a, b in graph.subgraph(verts).edges})
        numbers = {pair: i for i, pair in enumerate(edges)}
        rotations = [[numbers[edge(local[a], local[b])] for b in embedding.neighbors_cw_order(a)]
                     for a in verts]
        tails, _ = orient_plane(rotations, edges)
        for (a, b), v in zip(edges, tails, strict=True):
            signs[verts[a], verts[b]] = 1 if a == v else -1
    return signs


def reduce_equations(graph, taps, constraints, *, degree_rows=True):
    """Keep independent extra checks modulo all degree-one equations over GF(2)."""
    keys = sorted(edge(a, b) for a, b in graph.edges)
    index = {pair: 1 << j for j, pair in enumerate(keys)}
    system = {}

    def insert(row, target):
        while row:
            j = row.bit_length() - 1
            if j not in system:
                system[j] = (row, target)
                return row, target
            row ^= system[j][0]
            target ^= system[j][1]
        if target:
            raise EmptyShore("opposed matching parities")
        return None

    if degree_rows:
        for v in graph:
            insert(sum(index[edge(v, w)] for w in graph[v]), 1)
    independent = []
    for variables, rhs in constraints:
        row = 0
        for r in variables:
            u, v, offset = taps[r]
            row ^= index[edge(u, v)]
            rhs ^= offset
        equation = insert(row, rhs)
        if equation is not None:
            independent.append(equation)
    target = sum(b << j for j, (_, b) in enumerate(independent))
    labels = {pair: sum(int(bool(mask & x)) << j for j, (mask, _) in enumerate(independent))
              for pair, x in index.items()}
    return labels, target, len(independent)


class SignedPlane:
    """Characters use one sign convention, including on every prefix minor."""

    def __init__(self, graph, labels, target, rank):
        self.graph = graph
        self.signs = plane_signs(graph)
        self.labels = labels
        self.target = target
        self.rank = rank

    def transforms(self, vertices):
        order = sorted(vertices)
        n = len(order)
        slot = {v: i for i, v in enumerate(order)}
        records = [(slot[u], slot[v], s, self.labels[u, v]) for (u, v), s in self.signs.items()
                   if u in slot and v in slot]
        totals = []
        for c in range(1 << self.rank):
            matrix = [[0] * n for _ in range(n)]
            for i, j, s, tag in records:
                x = -s if (tag & c).bit_count() % 2 else s
                matrix[i][j], matrix[j][i] = x, -x
            totals.append(integer_pfaffian(matrix))
        sign = -1 if totals[0] < 0 else 1
        return [sign * x for x in totals]

    def count(self, vertices, target):
        signed = self.transforms(vertices)
        total = sum(-x if (c & target).bit_count() % 2 else x for c, x in enumerate(signed))
        answer, rem = divmod(total, 1 << self.rank)
        if rem or answer < 0 or answer > signed[0]:
            raise ArithmeticError("signed Pfaffians failed the sector bounds")
        return answer

    def unrank(self, index):
        """A surviving edge extends every minor matching, giving a common Pfaffian sign."""
        if index < 0:
            raise IndexError("negative matching index")
        live = set(self.graph)
        target = self.target
        mate = {}
        while live:
            u = min(live)
            for v in sorted(live.intersection(self.graph[u])):
                new_target = target ^ self.labels[edge(u, v)]
                ways = self.count(live - {u, v}, new_target)
                if index < ways:
                    mate[u], mate[v] = v, u
                    live.difference_update((u, v))
                    target = new_target
                    break
                index -= ways
            else:
                raise IndexError("matching index exceeds the sector")
        if index or target:
            raise IndexError("invalid terminal matching index")
        return mate


def unconditioned_ports(tables, roots):
    """A bit with only unary factors gets a private two-way choice on a square."""
    ports = PortGraph()
    constant = 1
    for table in tables:
        if len(table.roots) == 0:
            constant *= len(table.words[()])
        elif len(table.roots) == 1:
            for b in (0, 1):
                ports.add_factor(table.roots[0], b, len(table.words[(b,)]))
        else:
            ports.add_row(table)
    for r in sorted(roots - ports.ends.keys()):
        u, v, a, b = [ports.vertex() for _ in range(4)]
        ports.graph.add_edges_from(((u, a), (a, b), (b, v)))
        ports.ends[r] = [(u, 0), (v, 0)]
    ports.finish()
    return ports, constant


class PlaneShore:
    def __init__(self, law, old, logical, *, limit=None):
        self.n, self.old = law.n, old
        self.tables, roots, self.constraints = recovered_rows(law, old, logical)
        self.ports, self.constant = unconditioned_ports(self.tables, roots)
        self.graph = self.ports.graph
        if not feasible(self.graph):
            raise EmptyShore("empty unconditioned matching support")
        labels, target, rank = reduce_equations(self.graph, self.ports.taps, self.constraints)
        if limit is None:
            limit = max(1, (len(self.graph) + len(self.tables)).bit_length())
        if type(limit) is not int or limit < 0 or rank > limit:
            raise ValueError("extra parity rank exceeds the requested budget")
        self.signed = SignedPlane(self.graph, labels, target, rank)
        self.count = self.signed.count(self.graph, target)
        if not self.count:
            raise EmptyShore("zero mass after projecting the matching parities")

    def mass(self, _=None):
        return self.count * self.constant

    def draw(self, _, rng):
        values = self.ports.values(self.signed.unrank(rng.randrange(self.count)))
        word = self.old
        for j, table in enumerate(self.tables):
            key = tuple(values[r] for r in table.roots)
            word |= rng.choice(table.words[key]) << (self.n + 12*j)
        return word


class PlaneMatchingReference(ReceivedMatchingReference):
    """Recover each shore from the numbered clauses, pins and literal constraints."""
    def __init__(self, reader, pins, observations, *, weight=None, limit=None):
        self.native = reader.native
        self.observations = tuple(observations)
        self.shore_type = partial(PlaneShore, limit=limit)
        super().__init__(reader, pins, self.observations, weight=weight)
        self.g = sum(s.mass() for s in self.shores)

    def logical_draw(self, rng):
        return self.choose_logical(rng, None)

    def draw_pair(self, query, rng):
        if len(query) != 2 or any(len(pair) != 2 for pair, _ in self.observations):
            raise ValueError("expected disjoint pairs and two queried names")
        saturated_component_checks(self.native, self.ref, self.observations + ((tuple(query), 1),))
        bits = physical_checks(self.native, [((name,), 0) for name in query])
        word = self.draw(rng)
        return tuple((mask & word).bit_count() % 2 ^ offset for mask, offset in bits)


def sample_planar_matching_pair(printed, pins, observations, query, rng, *, limit=None):
    model = PlaneMatchingReference(NumberedCyclicSAT(printed), pins, observations, limit=limit)
    if model.fiber.logical_count * model.law.q > model.g:
        raise ValueError("the registered two-trial bound does not hold")
    return model.draw_pair(query, rng)
