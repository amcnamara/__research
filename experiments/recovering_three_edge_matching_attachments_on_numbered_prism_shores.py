"""Recover odd three-edge attachments and evaluate their conditional signed tables."""

from collections import defaultdict
from dataclasses import dataclass
from functools import partial
from itertools import combinations
from math import prod

import networkx as nx

from joining_cyclic_planar_sat_piece_interfaces import NumberedCyclicSAT
from joining_planar_prism_matching_regions_at_recovered_edge_cuts import JoinedShore
from perfect_matchings_in_received_exact_one_prism_ports import EmptyShore, ReceivedMatchingReference
from planar_matchings_with_parities_on_reused_prism_ports import (
    PlaneMatchingReference, edge, reduce_equations, unconditioned_ports,
)
from recovering_many_planar_matching_attachments_from_prism_parity_rows import (
    PlaneSum, Star, keys, sign, support_coordinates,
)
from signed_prism_ports_as_general_perfect_matchings import feasible, recovered_rows


ODD = (1, 2, 4, 7)


def three_shores(graph):
    """Enumerate all nontrivial three-edge shores by the binary fundamental cycle columns."""
    if not graph or any(d != 3 for _, d in graph.degree):
        raise ValueError("expected a nonempty cubic graph")
    root = min(graph)
    order = [root]
    parent = {root: None}
    for v in order:
        for w in graph[v]:
            if w not in parent:
                order.append(w)
                parent[w] = v
    if len(order) != len(graph):
        raise ValueError("expected a connected service graph")
    subtrees = {v: {v} for v in graph}
    tree = {edge(v, parent[v]): v for v in order[1:]}
    parity = dict.fromkeys(graph, 0)
    edges = keys(graph)
    labels = {}
    for i, (v, w) in enumerate(edges):
        if (v, w) not in tree:
            labels[v, w] = 1 << i
            parity[v] ^= 1 << i
            parity[w] ^= 1 << i
    for v in reversed(order[1:]):
        w = parent[v]
        labels[edge(v, w)] = parity[v]
        parity[w] ^= parity[v]
        subtrees[w].update(subtrees[v])
    lookup = {value: e for e, value in labels.items()}
    if 0 in lookup or len(lookup) < len(edges):
        raise ValueError("a cut of size below three is present")
    vertices = frozenset(graph)
    for a, b in combinations(edges, 2):
        c = lookup.get(labels[a] ^ labels[b])
        if c is None or c <= b:
            continue
        cut = (a, b, c)
        if len(set().union(*cut)) != 6:
            continue
        left = frozenset()
        for e in cut:
            if e in tree:
                left ^= subtrees[tree[e]]
        yield left, cut
        yield vertices - left, cut


@dataclass
class Attachment:
    inside: frozenset
    joints: tuple
    boundary: tuple
    outside: tuple
    origin: int


def candidates(graph):
    """Try each occurring shore order, using every shore of that order."""
    layers = defaultdict(list)
    for inside, joints in three_shores(graph):
        layers[len(inside)].append((inside, joints))
    for size, layer in sorted(layers.items()):
        sites = frozenset().union(*(s for s, _ in layer))
        if len(sites) != size*len(layer) or len(sites) == len(graph):
            continue
        core = graph.subgraph(set(graph)-sites).copy()
        star = core.copy()
        parts = []
        for j, (s, joints) in enumerate(layer):
            outside = tuple(v if w in s else w for v, w in joints)
            if sites.intersection(outside) or not nx.check_planarity(graph.subgraph(s))[0]:
                break
            boundary = tuple(w if w in s else v for v, w in joints)
            start = max(graph)+1+6*j
            star.add_edges_from((start, w) for w in outside)
            parts.append(Attachment(s, joints, boundary, outside, start))
        else:
            if nx.check_planarity(star)[0]:
                yield size, parts, core


def substitute(core, weights, ends, start, table):
    """Integer realization of a signed odd table, returning the common scale and flip mask."""
    pivot = next((i for i in (7, 1, 2, 4) if table[i]), None)
    if pivot is None:
        return 0, None
    p = table[pivot]
    flip = pivot ^ 7
    for i, u in enumerate(ends):
        a = start+i
        if flip >> i & 1:
            b = a+3
            core.add_edge(u, b)
            weights[edge(u, b)] = 1
            u = b
        core.add_edge(u, a)
        weights[edge(u, a)] = p
        j, k = (start+d for d in range(3) if d != i)
        core.add_edge(j, k)
        weights[j, k] = p*table[(1 << i) ^ flip]
    return p*p, flip


class OddLeaf:
    def __init__(self, graph, part, local, common):
        self.part = part
        self.tags, self.wanted, self.rank = local
        self.shared, _, self.width = common
        self.inner = keys(graph.subgraph(part.inside))
        self.legs = {s: tuple(e for i, e in enumerate(part.joints) if s >> i & 1)
                     for s in ODD}
        self.sums = {}
        for s in ODD:
            covered = {v for i, v in enumerate(part.boundary) if s >> i & 1}
            self.sums[s] = PlaneSum(graph.subgraph(part.inside-covered))
        self.cache = {}

    def transforms(self, absent):
        key = frozenset(e for e in self.inner + list(self.part.joints) if e in absent)
        if key in self.cache:
            return self.cache[key]
        result = []
        for z in range(1 << self.width):
            table = dict.fromkeys(ODD, 0)
            for u in range(1 << self.rank):
                def value(e):
                    return 0 if e in key else sign(self.tags[e], u)*sign(self.shared[e], z)
                entries = {e: value(e) for e in self.inner}
                for s in ODD:
                    factor = sign(self.wanted, u)*prod(value(e) for e in self.legs[s])
                    if factor:
                        table[s] += factor*self.sums[s].value(entries)
            if any(y % (1 << self.rank) for y in table.values()):
                raise ArithmeticError("nonintegral local transform")
            result.append({s: y >> self.rank for s, y in table.items()})
        self.cache[key] = result
        return result


class ThreeStar(Star):
    """Reuse the original-edge disabling unranker, with every total on the fixed decomposition."""
    def __init__(self, graph, labels, target, rank, limit):
        self.graph = graph
        best = None
        for size, parts, core in candidates(graph):
            private, common = support_coordinates(graph, parts, labels, target, rank)
            price = common[2]+max(k for _, _, k in private)
            bid = price, len(core)+3*len(parts), size
            if price <= limit and (best is None or bid < best):
                best = bid
                selected = parts, core, private, common
        if best is None:
            raise ValueError("no simultaneous three-edge layer within budget")
        self.price, _, self.order = best
        parts, self.core, private, common = selected
        self.leaves = [OddLeaf(graph, p, local, common) for p, local in zip(parts, private, strict=True)]
        self.labels, self.target, self.width = common
        self.orientations = {}
        self.count = self.restricted(frozenset())

    def restricted(self, absent):
        tables = [leaf.transforms(absent) for leaf in self.leaves]
        result = 0
        for z in range(1 << self.width):
            core = self.core.copy()
            entries = {e: 0 if e in absent else sign(self.labels[e], z) for e in keys(core)}
            profile = []
            multiplier = 1
            for leaf, rows in zip(self.leaves, tables, strict=True):
                p = leaf.part
                scale, flip = substitute(core, entries, p.outside, p.origin, rows[z])
                if not scale:
                    break
                profile.append(flip)
                multiplier *= scale
            else:
                key = tuple(profile)
                if key not in self.orientations:
                    self.orientations[key] = PlaneSum(core)
                value = self.orientations[key].value(entries)
                term, r = divmod(value, multiplier)
                if r:
                    raise ArithmeticError("invalid integral triangle normalization")
                result += sign(self.target, z)*term
        count, r = divmod(result, 1 << self.width)
        if r or count < 0:
            raise ArithmeticError("invalid global matching total")
        return count


class ThreeShore(JoinedShore):
    def __init__(self, law, old, logical, *, limit=None):
        self.n, self.old = law.n, old
        self.tables, roots, self.constraints = recovered_rows(law, old, logical)
        self.ports, self.constant = unconditioned_ports(self.tables, roots)
        self.graph = self.ports.graph
        if not feasible(self.graph):
            raise EmptyShore("no unconditioned perfect matching")
        labels, target, self.rank = reduce_equations(self.graph, self.ports.taps, self.constraints)
        if limit is None:
            limit = (len(self.graph)+len(self.tables)).bit_length()
        if type(limit) is not int or limit < 0:
            raise ValueError("expected a nonnegative rank limit")
        self.join = ThreeStar(self.graph, labels, target, self.rank, limit)
        if not self.join.count:
            raise EmptyShore("no matching meets the acquired three-edge signs")


class ThreeReference(PlaneMatchingReference):
    def __init__(self, reader, pins, observations, *, weight=None, limit=None):
        self.native = reader.native
        self.observations = tuple(observations)
        self.shore_type = partial(ThreeShore, limit=limit)
        ReceivedMatchingReference.__init__(self, reader, pins, self.observations, weight=weight)
        self.g = sum(s.mass() for s in self.shores)


def three_matching_pair(printed, pins, observations, query, rng, *, limit=None):
    model = ThreeReference(NumberedCyclicSAT(printed), pins, observations, limit=limit)
    if model.fiber.logical_count * model.law.q > model.g:
        raise ValueError("registered two-trial test failed")
    return model.draw_pair(query, rng)
