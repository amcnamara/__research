"""Acquire a planar core and simultaneous two-terminal attachments on measured numbered prisms."""

from dataclasses import dataclass
from functools import partial

import networkx as nx

from joining_cyclic_planar_sat_piece_interfaces import NumberedCyclicSAT
from joining_planar_prism_matching_regions_at_recovered_edge_cuts import JoinedShore, small_cuts
from perfect_matchings_in_received_exact_one_prism_ports import EmptyShore, ReceivedMatchingReference
from planar_matchings_with_parities_on_reused_prism_ports import (
    PlaneMatchingReference, edge, plane_signs, reduce_equations, unconditioned_ports,
)
from signed_prism_ports_as_general_perfect_matchings import feasible, recovered_rows
from signed_thermal_fibers_of_disjoint_star_dependencies import reduce_row
from toroidal_cold_clause_partition import integer_pfaffian


def sign(x, y):
    return -1 if (x & y).bit_count() % 2 else 1


def keys(graph):
    return sorted(edge(v, w) for v, w in graph.edges)


@dataclass
class Part:
    inside: frozenset
    joints: tuple
    boundary: tuple
    path: tuple


def candidate_stars(graph):
    """Group inclusion-maximal connected two-edge shores away from each possible core vertex."""
    edges = small_cuts(graph)
    vertices = frozenset(graph)
    seen = set()
    for root in sorted(graph):
        candidates = [s for s, cut in edges.items() if root not in s and len(cut) == 2 and
                      not len(s) % 2 and len({x for e in cut for x in e}) == 4 and
                      nx.is_connected(graph.subgraph(s))]
        leaves = tuple(sorted((s for s in candidates if not any(s < t for t in candidates)), key=min))
        if not leaves or leaves in seen:
            continue
        seen.add(leaves)
        outside = frozenset().union(*leaves)
        if len(outside) != sum(map(len, leaves)):
            continue
        core = graph.subgraph(vertices - outside).copy()
        if not nx.is_connected(core):
            continue
        parts = []
        for j, s in enumerate(leaves):
            cut = tuple(sorted(edges[s]))
            boundary = tuple(v if v in s else w for v, w in cut)
            ends = tuple(w if v in s else v for v, w in cut)
            if any(x in outside for x in ends) or not nx.check_planarity(graph.subgraph(s))[0]:
                break
            a = max(vertices) + 2*j+1
            path = (edge(ends[0], a), (a, a+1), edge(a+1, ends[1]))
            core.add_edges_from(path)
            parts.append(Part(s, cut, boundary, path))
        else:
            if nx.check_planarity(core)[0]:
                yield parts, core


def support_coordinates(graph, parts, labels, target, rank):
    """Pull one independent basis of equations back to leaf-supported equations modulo degrees."""
    edges = keys(graph)
    bit = {e: 1 << i for i, e in enumerate(edges)}
    parity = 1 << len(edges)
    degrees = [parity | sum(bit[edge(v, w)] for w in graph[v]) for v in graph]
    equations = [(parity if target >> i & 1 else 0) |
                 sum(bit[e] for e in edges if labels[e] >> i & 1) for i in range(rank)]
    chosen = {}
    private = []
    for part in parts:
        external = sum(bit[e] for e in edges if not part.inside.intersection(e))
        basis = {}
        selected = []
        for j, eq in enumerate(degrees + equations):
            tag = 1 << (j-len(degrees)) if j >= len(degrees) else 0
            y, expansion = reduce_row(eq & external, basis)
            packed = (tag * (parity << 1)) ^ eq ^ expansion
            if y:
                basis[y.bit_length()-1] = y, packed
                continue
            vector, local = divmod(packed, parity << 1)
            r, _ = reduce_row(vector, chosen)
            if r:
                chosen[r.bit_length()-1] = r, 0
                assert not local & external
                selected.append(local)
        private.append(selected)
    shared = []
    for i, eq in enumerate(equations):
        r, _ = reduce_row(1 << i, chosen)
        if r:
            chosen[r.bit_length()-1] = r, 0
            shared.append(eq)
    assert sum(map(len, private)) + len(shared) == rank

    def encode(rows):
        return ({e: sum(1 << j for j, eq in enumerate(rows) if eq & bit[e]) for e in edges},
                sum(1 << j for j, eq in enumerate(rows) if eq & parity), len(rows))
    return [encode(r) for r in private], encode(shared)


class PlaneSum:
    """Compute a signed matching sum for arbitrary integer entries, including zero."""
    def __init__(self, graph):
        self.n = len(graph)
        index = {v: i for i, v in enumerate(sorted(graph))}
        self.terms = [(e, index[e[0]], index[e[1]], s) for e, s in plane_signs(graph).items()]
        self.orientation = 1
        unit = self.value(dict.fromkeys(keys(graph), 1))
        self.orientation = (unit > 0) - (unit < 0)

    def value(self, entries):
        if not self.orientation:
            return 0
        matrix = [[0]*self.n for _ in range(self.n)]
        for e, i, j, s in self.terms:
            matrix[i][j] = s*entries[e]
            matrix[j][i] = -matrix[i][j]
        return self.orientation * integer_pfaffian(matrix)


class Leaf:
    def __init__(self, graph, part, local, global_rows):
        self.part = part
        self.tags, self.wanted, self.rank = local
        self.global_tags, _, self.width = global_rows
        self.inner = keys(graph.subgraph(part.inside))
        self.sums = [PlaneSum(graph.subgraph(s)) for s in
                     (part.inside, part.inside.difference(part.boundary))]
        self.cache = {}

    def transforms(self, absent):
        p = self.part
        key = frozenset(e for e in self.inner + list(p.joints) if e in absent)
        if key in self.cache:
            return self.cache[key]
        array = []
        for z in range(1 << self.width):
            pair = [0, 0]
            for u in range(1 << self.rank):
                def entry(e):
                    if e in key:
                        return 0
                    return sign(self.tags[e], u) * sign(self.global_tags[e], z)
                entries = {e: entry(e) for e in self.inner}
                coeff = sign(self.wanted, u)
                pair[0] += coeff * self.sums[0].value(entries)
                both = entry(p.joints[0])*entry(p.joints[1])
                if both:
                    pair[1] += coeff * both * self.sums[1].value(entries)
            if any(x % (1 << self.rank) for x in pair):
                raise ArithmeticError("nonintegral local character sum")
            array.append(tuple(x >> self.rank for x in pair))
        self.cache[key] = array
        return array


class Star:
    def __init__(self, graph, labels, target, rank, limit):
        self.graph = graph
        best = None
        for parts, core in candidate_stars(graph):
            private, common = support_coordinates(graph, parts, labels, target, rank)
            price = common[2] + max(k for _, _, k in private)
            bid = (price, len(core), -len(parts))
            if price <= limit and (best is None or bid < best):
                best = bid
                selected = parts, core, private, common
        if best is None:
            raise ValueError("no recovered star within the local rank budget")
        parts, core, private, common = selected
        self.price = best[0]
        self.shared, self.target, self.width = common
        self.core = PlaneSum(core)
        self.ordinary = [e for e in keys(core) if e in labels]
        self.leaves = [Leaf(graph, p, local, common) for p, local in zip(parts, private, strict=True)]
        self.count = self.restricted(frozenset())

    def restricted(self, absent):
        tables = [leaf.transforms(absent) for leaf in self.leaves]
        result = 0
        for z in range(1 << self.width):
            entries = {e: 0 if e in absent else sign(self.shared[e], z) for e in self.ordinary}
            for leaf, table in zip(self.leaves, tables, strict=True):
                a, b, c = leaf.part.path
                entries[b], entries[a] = table[z]
                entries[c] = 1
            result += sign(self.target, z) * self.core.value(entries)
        count, r = divmod(result, 1 << self.width)
        if r or count < 0:
            raise ArithmeticError("invalid global matching sum")
        return count

    def unrank(self, index):
        """Disable the other incident edges at a chosen vertex, keeping the original decomposition."""
        if not 0 <= index < self.count:
            raise IndexError("index outside the attachment total")
        live, absent, mate = set(self.graph), frozenset(), {}
        mass = self.count
        while live:
            v = min(live)
            neighbors = sorted(live.intersection(self.graph[v]))
            incident = {edge(v, w) for w in neighbors}
            for j, w in enumerate(neighbors):
                banned = absent | (incident - {edge(v, w)})
                child = mass if j+1 == len(neighbors) else self.restricted(banned)
                if not 0 <= child <= mass:
                    raise ArithmeticError("invalid conditional matching count")
                if index < child:
                    absent, mass = banned, child
                    mate[v], mate[w] = w, v
                    live.difference_update((v, w))
                    break
                index -= child
                mass -= child
            else:
                raise ArithmeticError("inconsistent conditional branches")
        if index or mass != 1:
            raise ArithmeticError("not a unique matching")
        return mate


class AttachedShore(JoinedShore):
    def __init__(self, law, old, logical, *, limit=None):
        self.n, self.old = law.n, old
        self.tables, roots, self.constraints = recovered_rows(law, old, logical)
        self.ports, self.constant = unconditioned_ports(self.tables, roots)
        self.graph = self.ports.graph
        if not feasible(self.graph):
            raise EmptyShore("no perfect matching before applying extra observations")
        labels, target, self.rank = reduce_equations(self.graph, self.ports.taps, self.constraints)
        if limit is None:
            limit = (len(self.graph)+len(self.tables)).bit_length()
        if type(limit) is not int or limit < 0:
            raise ValueError("expected a nonnegative rank limit")
        self.join = Star(self.graph, labels, target, self.rank, limit)
        if not self.join.count:
            raise EmptyShore("zero compatible matchings after contracting the attachments")


class AttachedReference(PlaneMatchingReference):
    def __init__(self, reader, pins, observations, *, weight=None, limit=None):
        self.native = reader.native
        self.observations = tuple(observations)
        self.shore_type = partial(AttachedShore, limit=limit)
        ReceivedMatchingReference.__init__(self, reader, pins, self.observations, weight=weight)
        self.g = sum(s.mass() for s in self.shores)


def attached_matching_pair(printed, pins, observations, query, rng, *, limit=None):
    model = AttachedReference(NumberedCyclicSAT(printed), pins, observations, limit=limit)
    if model.fiber.logical_count * model.law.q > model.g:
        raise ValueError("two-trial comparison failed")
    return model.draw_pair(query, rng)
