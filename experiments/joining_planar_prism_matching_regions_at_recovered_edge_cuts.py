"""Find a chain of two-edge cuts and join labelled matching regions of a measured prism."""

from collections import defaultdict
from functools import partial, reduce
from itertools import combinations
from operator import xor

import networkx as nx

from joining_cyclic_planar_sat_piece_interfaces import NumberedCyclicSAT
from optimal_source_words_from_regular_leaf_pairs import fwht
from perfect_matchings_in_received_exact_one_prism_ports import EmptyShore, ReceivedMatchingReference
from planar_matchings_with_parities_on_reused_prism_ports import (
    PlaneMatchingReference, SignedPlane, edge, reduce_equations, unconditioned_ports,
)
from signed_prism_ports_as_general_perfect_matchings import feasible, recovered_rows
from signed_thermal_fibers_of_disjoint_star_dependencies import reduce_row


def small_cuts(graph):
    """All shores of cuts of size at most two in a connected, simply labelled graph."""
    if not graph:
        return {frozenset(): frozenset()}
    vertices = frozenset(graph)
    order = [min(graph)]
    parent = {order[0]: None}
    for v in order:
        for w in graph[v]:
            if w not in parent:
                parent[w] = v
                order.append(w)
    if len(order) != len(graph):
        raise ValueError("the cut search needs a connected matching graph")
    trees = {edge(v, parent[v]): v for v in order[1:]}
    subtree = {v: {v} for v in graph}
    words = dict.fromkeys(graph, 0)
    groups = defaultdict(list)
    for j, (v, w) in enumerate(graph.edges):
        e = edge(v, w)
        if e not in trees:
            words[v] ^= 1 << j
            words[w] ^= 1 << j
            groups[1 << j].append(e)
    for v in reversed(order[1:]):
        p = parent[v]
        subtree[p].update(subtree[v])
        words[p] ^= words[v]
        groups[words[v]].append(edge(v, p))
    cuts = {frozenset(): frozenset(), vertices: frozenset()}

    def emit(pairs):
        left = frozenset()
        for e in pairs:
            if e in trees:
                left ^= subtree[trees[e]]
        cuts[left] = cuts[vertices-left] = frozenset(pairs)

    for e in groups.get(0, ()):
        emit((e,))
    for group in groups.values():
        for pair in combinations(group, 2):
            emit(pair)
    return cuts


def basis_of(vectors):
    basis = {}
    for x in vectors:
        rest, _ = reduce_row(x, basis)
        if rest:
            basis[rest.bit_length()-1] = rest, 1 << len(basis)
    return basis


class Labels:
    """Normalize by tree paths within the actual induced subgraph."""
    def __init__(self, graph, labels, vertices):
        self.vertices = vertices
        self.labels = labels
        self.potential = p = {}
        for x in vertices:
            if x in p:
                continue
            p[x] = 0
            queue = [x]
            for v in queue:
                for w in graph[v]:
                    if w in vertices and w not in p:
                        p[w] = p[v] ^ labels[edge(v, w)]
                        queue.append(w)
        self.basis = basis_of(self.adjusted(v, w) for v in vertices for w in graph[v]
                              if w in vertices and v < w)
        self.rank = len(self.basis)
        self.total = reduce(xor, p.values(), 0)

    def adjusted(self, v, w):
        return self.labels[edge(v, w)] ^ self.potential[v] ^ self.potential[w]

    def small_label(self, v, w):
        rest, tag = reduce_row(self.adjusted(v, w), self.basis)
        if rest:
            raise ArithmeticError("an adjusted internal edge left the cycle image")
        return tag

    def full_label(self, tag, covered):
        answer = self.total
        for v in covered:
            if v in self.vertices:
                answer ^= self.potential[v]
        for vector, marker in self.basis.values():
            if marker & tag:
                answer ^= vector
        return answer

    def contains(self, syndrome, covered):
        return not reduce_row(syndrome ^ self.full_label(0, covered), self.basis)[0]


def overlap(left, right):
    union = basis_of(x for side in (left, right) for x, _ in side.basis.values())
    return left.rank + right.rank - len(union)


def chain(graph, labels, limit):
    """Minimize the largest interior rank or prefix overlap, preferring small regions at ties."""
    cuts = small_cuts(graph)
    full = frozenset(graph)
    info = {s: Labels(graph, labels, s) for s in cuts}
    widths = {s: overlap(info[s], info[full-s]) for s in cuts}
    order = sorted((s for s in cuts if widths[s] <= limit), key=len)
    scores = {frozenset(): (0, 0, 0)}
    before = {}
    for s in order[1:]:
        best = (limit+1, len(graph)+1, len(graph)+1)
        for p, (price, order_bound, length) in scores.items():
            size = max(order_bound, len(s) - len(p))
            if not p < s or (max(widths[s], price), size, length+1) >= best:
                continue
            region = s-p
            local = Labels(graph, labels, region)
            bid = max(widths[s], price, local.rank), size, length+1
            if bid < best and bid[0] <= limit and nx.check_planarity(graph.subgraph(region))[0]:
                before[s] = p
                best = bid
        if s in before:
            scores[s] = best
    if full not in scores:
        raise ValueError("no chain of planar regions within the rank budget")
    path = [full]
    while path[-1]:
        path.append(before[path[-1]])
    path.reverse()
    return [(s, cuts[s], info[full-s], widths[s]) for s in path]


def touched(pairs):
    return frozenset(x for e in pairs for x in e)


def masks(boundary):
    for n in range(len(boundary)+1):
        for choice in combinations(boundary, n):
            if len(touched(choice)) == 2*n:
                yield frozenset(choice)


class Region:
    """Condition the boundary first. Use a fresh orientation on each actual remainder."""
    def __init__(self, graph, labels, vertices):
        self.graph = graph
        self.vertices = vertices
        self.info = Labels(graph, labels, vertices)
        self.cache = {}

    def distribution(self, covered):
        key = self.vertices & covered
        if key in self.cache:
            return self.cache[key]
        g = self.graph.subgraph(self.vertices-key)
        if len(g) % 2:
            self.cache[key] = ()
            return ()
        labels = {edge(a, b): self.info.small_label(a, b) for a, b in g.edges}
        plane = SignedPlane(g, labels, 0, self.info.rank)
        terms = plane.transforms(g)
        answers = []
        for tag, total in enumerate(fwht(terms)):
            count, residual = divmod(total, len(terms))
            if residual or count < 0:
                raise ArithmeticError("nonintegral or negative matching count")
            if count:
                answers.append((self.info.full_label(tag, key), plane, tag, count))
        if sum(row[3] for row in answers) != terms[0]:
            raise ArithmeticError("projected counts failed to recover the original mass")
        self.cache[key] = answers
        return answers


EMPTY = frozenset(), 0


class Join:
    def __init__(self, graph, labels, target, limit):
        self.path = chain(graph, labels, limit)
        self.regions = []
        self.traces = []
        self.counts = [{EMPTY: 1}]
        self.last = frozenset(), target
        self.retained = []
        for (p, old, _, _), (s, new, remaining, width) in zip(self.path, self.path[1:]):
            region = Region(graph, labels, s-p)
            self.regions.append(region)
            trace = defaultdict(list)
            next_counts = defaultdict(int)
            for (a, h), prefix_count in self.counts[-1].items():
                for b in masks(new):
                    if a & new != b & old:
                        continue
                    cover = touched(a | b)
                    if len(cover) != 2 * len(a | b):
                        continue
                    joints = a - b
                    left = h ^ reduce(xor, (labels[e] for e in joints), 0)
                    needed = target ^ reduce(xor, (labels[e] for e in b), 0)
                    for inside, plane, tag, ways in region.distribution(cover):
                        value = left ^ inside
                        if not remaining.contains(needed ^ value, touched(b)):
                            continue
                        next_counts[b, value] += prefix_count * ways
                        trace[b, value].append(((a, h), plane, tag, ways, joints))
            if len(next_counts) > 1 << (width + len(new)):
                raise ArithmeticError("prefix labels exceeded their intersection bound")
            self.traces.append(trace)
            self.counts.append(next_counts)
            self.retained.append(len(next_counts))
        self.count = self.counts[-1].get(self.last, 0)

    def unrank(self, index):
        if not 0 <= index < self.count:
            raise IndexError("index outside the projected join")
        word = {}
        state = self.last
        for i in reversed(range(len(self.traces))):
            for past, plane, tag, ways, joints in self.traces[i][state]:
                interval = self.counts[i][past] * ways
                if index < interval:
                    index, rank = divmod(index, ways)
                    plane.target = tag
                    word.update(plane.unrank(rank))
                    for v, w in joints:
                        word[v], word[w] = w, v
                    state = past
                    break
                index -= interval
            else:
                raise ArithmeticError("lost a projected matching during unranking")
        if state != EMPTY or index:
            raise ArithmeticError("the reconstructed initial state was not empty")
        return word


class JoinedShore:
    def __init__(self, law, old, logical, *, limit=None):
        self.n, self.old = law.n, old
        self.tables, roots, self.constraints = recovered_rows(law, old, logical)
        self.ports, self.constant = unconditioned_ports(self.tables, roots)
        self.graph = self.ports.graph
        if not feasible(self.graph):
            raise EmptyShore("no perfect matching before applying extra observations")
        labels, target, self.rank = reduce_equations(self.graph, self.ports.taps, self.constraints)
        if limit is None:
            limit = max(1, (len(self.graph) + len(self.tables)).bit_length())
        if type(limit) is not int or limit < 0:
            raise ValueError("expected a nonnegative rank limit")
        self.join = Join(self.graph, labels, target, limit)
        if not self.join.count:
            raise EmptyShore("zero compatible matchings after joining the regions")

    def mass(self, _=None):
        return self.constant * self.join.count

    def draw(self, _, rng):
        mate = self.join.unrank(rng.randrange(self.join.count))
        values = self.ports.values(mate)
        word = self.old
        for i, table in enumerate(self.tables):
            key = tuple(values[r] for r in table.roots)
            word |= rng.choice(table.words[key]) << (self.n + 12*i)
        return word


class JoinedReference(PlaneMatchingReference):
    def __init__(self, reader, pins, observations, *, weight=None, limit=None):
        self.native = reader.native
        self.observations = tuple(observations)
        self.shore_type = partial(JoinedShore, limit=limit)
        ReceivedMatchingReference.__init__(self, reader, pins, self.observations, weight=weight)
        self.g = sum(s.mass() for s in self.shores)


def joined_matching_pair(printed, pins, observations, query, rng, *, limit=None):
    model = JoinedReference(NumberedCyclicSAT(printed), pins, observations, limit=limit)
    if model.fiber.logical_count * model.law.q > model.g:
        raise ValueError("the registered two-trial test failed")
    return model.draw_pair(query, rng)
