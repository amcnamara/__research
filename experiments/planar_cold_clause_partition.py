"""Compile the literal old-word loss into a planar spin graph and recover its integer histogram."""

from collections import Counter
from fractions import Fraction as F
from functools import reduce
from math import gcd
from random import SystemRandom

import networkx as nx
from networkx.algorithms.planar_drawing import triangulate_embedding

from passive_packet_perfect_sample import coin
from planar_physical_parity_joins import PlaneJoins
from residual_loss_after_xor_extraction import walsh_eighths


COLD = F(1, 1 << 256)


def characters(clauses, variables=None):
    clauses = tuple(tuple(row) for row in clauses)
    if any(len(row) != 3 or any(type(v) is not int or not v for v in row) for row in clauses):
        raise ValueError("expected triples of signed nonzero integer literals")
    used = {abs(v) for row in clauses for v in row}
    names = tuple(sorted(used if variables is None else variables))
    if len(set(names)) != len(names) or not used.issubset(names) or any(type(v) is not int or v <= 0 for v in names):
        raise ValueError("the declared positive variable names must cover all clauses")
    forms = {v: 1 << (j+1) for j, v in enumerate(names)}
    terms = {}
    for mask, weight in walsh_eighths(clauses, forms).items():
        scope = []
        while mask:
            bit = mask & -mask
            scope.append(names[bit.bit_length()-1])
            mask ^= bit
        terms[tuple(scope)] = weight
    return names, terms


def planar_augmentation(couplings):
    """Return the primal edge order, a cubic even-join instance, and a spanning-tree traversal."""
    graph = nx.Graph()
    graph.add_edges_from(sorted(couplings))
    vertices = tuple(sorted(graph))
    if len(vertices) < 3:
        edges = sorted(couplings)
        traversal = [(a, b, i) for i, (a, b) in enumerate(edges)]
        return edges, None, traversal
    ok, embedding = nx.check_planarity(graph)
    if not ok:
        raise ValueError("the pair graph including its field anchor is nonplanar")
    triangular, _ = triangulate_embedding(embedding)
    edges = sorted({tuple(sorted(pair)) for pair in triangular.edges()})
    index = {pair: i for i, pair in enumerate(edges)}
    visited, rotations = set(), []
    for a, b in triangular.edges():
        if (a, b) in visited:
            continue
        face = triangular.traverse_face(a, b, visited)
        if len(face) != 3:
            raise ValueError("a triangulated face must have three boundary sites")
        rotations.append(tuple(index[tuple(sorted((v, w)))] for v, w in zip(face, face[1:]+face[:1])))
    traversal = [(a, b, index[tuple(sorted((a, b)))]) for a, b in nx.bfs_edges(triangular, vertices[0])]
    return edges, PlaneJoins(rotations, set()), traversal


def pack_couplings(constant, couplings, edges, vertices):
    digit = max(1, vertices)
    magnitude = sum(map(abs, couplings.values()))
    unit = reduce(gcd, (2*abs(w) for w in couplings.values()), 0) or 1
    fields = []
    for edge in edges:
        weight = couplings.get(edge, 0)
        fields.append(tuple(1 << (digit*((abs(weight)-sign*weight)//unit)) for sign in (1, -1)))
    return digit, constant+magnitude, unit, 2*magnitude//unit, fields


def unpack_eighths(encoded, digit, ceiling, unit, stride, lifts):
    if encoded.denominator != 1 or encoded < 0:
        raise ArithmeticError("positive integer edge weights must give a nonnegative integer count")
    packed = encoded.numerator
    digit_mask = (1 << digit)-1
    index = 0
    counts = Counter()
    while packed:
        coefficient = packed & digit_mask
        if coefficient:
            marker_count, degree = divmod(index, stride)
            value = ceiling-unit*degree
            counts[value] += (-1)**(marker_count % 2)*coefficient*lifts
        packed >>= digit
        index += 1
    return {value: count for value, count in counts.items() if count}


def draw_tree_word(tree, free, fixed, mass_at, rng, pins=None):
    pins = dict(pins or {})
    mass = mass_at(pins)
    if not mass:
        raise ValueError("the requested old-word support is empty")
    values = dict(fixed)
    values.update((v, rng.randrange(2)) for v in free)
    if tree:
        first = tree[0][0]
        values[first] = 0 if first == 0 else rng.randrange(2)
    for a, b, edge in tree:
        if edge not in pins:
            with_one = mass_at(pins | {edge: 1})
            bit = int(coin(with_one/mass, rng))
            mass = with_one if bit else mass-with_one
            pins[edge] = bit
        values[b] = values[a] ^ pins[edge]
    values.pop(0, None)
    return values


class PlanarClauseLoss:
    """Retain all terms by default. Named omitted characters give a certified cold score interval."""

    def __init__(self, clauses, variables=None, omit=(), *, fixed=None):
        clauses = tuple(tuple(row) for row in clauses)
        self.variables, terms = characters(clauses, variables)
        self.clause_count = len(clauses)
        self.fixed = dict(fixed or {})
        if (not self.fixed.keys() <= set(self.variables)
                or any(bit not in (0, 1) for bit in self.fixed.values())):
            raise ValueError("invalid supplied old-bit values")
        restricted = Counter()
        for scope, weight in terms.items():
            sign = -1 if sum(self.fixed.get(v, 0) for v in scope) % 2 else 1
            restricted[tuple(v for v in scope if v not in self.fixed)] += sign*weight
        omit = {tuple(sorted(scope)) for scope in omit}
        if () in omit or not omit <= restricted.keys():
            raise ValueError("only actual nonconstant restricted characters can be omitted")
        self.omitted_terms = {scope: restricted[scope] for scope in omit if restricted[scope]}
        self.omitted_bound = sum(map(abs, self.omitted_terms.values()))
        self.constant = restricted.pop((), 0)
        self.terms = {scope: weight for scope, weight in restricted.items() if weight and scope not in omit}
        if any(len(scope) > 2 for scope in self.terms):
            raise ValueError("a surviving cubic character needs another method or a supplied restriction")
        couplings = {(0, scope[0]) if len(scope) == 1 else scope: w for scope, w in self.terms.items()}
        self.edges, self.joins, self.tree = planar_augmentation(couplings)
        self.vertices = {v for edge in self.edges for v in edge}
        self.free = tuple(v for v in self.variables if v not in self.fixed and v not in self.vertices)
        self.lifts = 1 << (len(self.free)+int(bool(self.vertices) and 0 not in self.vertices))
        self.digit, self.ceiling, self.unit, self.max_degree, self.fields = pack_couplings(
            self.constant, couplings, self.edges, len(self.vertices))

    def eighths(self, pins=None):
        """Count old words by the retained value of eight times loss, under edge-difference pins."""
        return self.marked_eighths((), pins)

    def marked_eighths(self, sites, pins=None):
        """At each retained eighth-cost, sum the product of the named old spins."""
        pins = dict(pins or {})
        if any(i not in range(len(self.edges)) or bit not in (0, 1) for i, bit in pins.items()):
            raise ValueError("invalid spin difference pin")
        sites = set(sites)
        if not sites <= set(self.variables):
            raise ValueError("the spin mark must only use declared sites")
        if sites.intersection(self.free):
            return {}
        fixed_sign = (-1)**(sum(self.fixed[v] for v in sites.intersection(self.fixed)) % 2)
        pending = sites.difference(self.fixed)
        marked_edges = set()
        for a, b, edge in reversed(self.tree):
            if b in pending:
                pending.symmetric_difference_update((a, b))
                marked_edges.add(edge)
        if pending.difference({0}):
            return {}
        stride = self.max_degree+1
        fields = self.fields
        if marked_edges:
            fields = [(zero, one << (self.digit*stride) if e in marked_edges else one)
                      for e, (zero, one) in enumerate(fields)]
        if self.joins is not None:
            encoded = self.joins.mass(fields, pins)
        elif fields:
            encoded = fields[0][pins[0]] if pins else sum(fields[0])
        else:
            encoded = 1
        return unpack_eighths(encoded, self.digit, self.ceiling, self.unit, stride, fixed_sign*self.lifts)

    def histogram(self, pins=None):
        if self.omitted_bound:
            raise ValueError("the literal loss histogram requires every character")
        result = self.eighths(pins)
        if any(k % 8 or k < 0 or k > 8*self.clause_count for k in result):
            raise ArithmeticError("the compiled histogram left the integer native loss range")
        return {k//8: n for k, n in result.items()}

    def partition(self, eta=COLD, *, max_loss=None, pins=None):
        eta = F(eta)
        if eta < 0:
            raise ValueError("a clause activity must be nonnegative")
        return sum((n*eta**k for k, n in self.histogram(pins).items() if max_loss is None or k <= max_loss), F(0))

    def retained_cold_mass(self, pins=None):
        return sum((n*F(2)**(-32*k) for k, n in self.eighths(pins).items()), F(0))

    def cold_bounds(self):
        """A rational center and endpoints for the original Z at the registered cold activity."""
        center = self.retained_cold_mass()
        factor = 1 << (32*self.omitted_bound)
        return center, center/factor, center*factor

    def draw(self, eta=COLD, rng=None, *, max_loss=None):
        rng = SystemRandom() if rng is None else rng
        return self._draw_tree(lambda pins: self.partition(eta, pins=pins, max_loss=max_loss), rng)

    def correction_probability(self, word):
        residual = sum(weight * (-1)**(sum(word[v] for v in scope) % 2)
                       for scope, weight in self.omitted_terms.items())
        return F(1, 1 << (32*(self.omitted_bound+residual)))

    def draw_corrected(self, rng=None):
        """Exact native cold draw with at most 2^(64 d) expected planar proposals."""
        rng = SystemRandom() if rng is None else rng
        while True:
            word = self._draw_tree(self.retained_cold_mass, rng)
            if coin(self.correction_probability(word), rng):
                return word

    def _draw_tree(self, mass_at, rng):
        return draw_tree_word(self.tree, self.free, self.fixed, mass_at, rng)


def neutral_planar_odds(instance):
    """Use the actual printed neutral sector sizes and the physical distortion envelope."""
    enabled = tuple(row for row, keep in zip(instance.clauses, instance.enabled) if keep)
    model = PlanarClauseLoss(enabled, instance.variables)
    count = model.partition()
    odds = (1+(1 << len(instance.reward_bits))*count)/(1 << len(instance.baseline_bits))
    envelope = 1 << ((instance.rounds.width+199)//200)
    return count, odds, odds/envelope, odds*envelope


def planar_cold_certificate(clauses, variables=None):
    """Keep pair and field characters by decreasing absolute coefficient while planarity permits."""
    clauses = tuple(tuple(row) for row in clauses)
    names, terms = characters(clauses, variables)
    omitted = {scope for scope in terms if len(scope) > 2}
    graph = nx.Graph()
    for scope in sorted((s for s in terms if 0 < len(s) <= 2), key=lambda s: (-abs(terms[s]), s)):
        edge = (0, scope[0]) if len(scope) == 1 else scope
        graph.add_edge(*edge)
        if not nx.is_planar(graph):
            graph.remove_edge(*edge)
            omitted.add(scope)
    return PlanarClauseLoss(clauses, names, omitted)
