"""An exact implementation when all prime quotients have logarithmic order."""

from dataclasses import dataclass
from math import prod

from joining_cyclic_planar_sat_piece_interfaces import NumberedCyclicSAT
from perfect_matchings_in_received_exact_one_prism_ports import (
    EmptyShore, ReceivedMatchingReference, rational_index,
)
from required_cliques_in_signed_measured_prism_conflicts import ConflictShore, small_modules


@dataclass
class Node:
    vertices: frozenset
    mass: object
    choices: tuple = ()
    weights: tuple = ()


def combine(graph, children, required):
    labels = sorted(graph)
    vertices = frozenset.union(*(children[v].vertices for v in labels))
    requests = [frozenset(v for v in labels if children[v].vertices & q)
                for q in required if vertices & q]
    options, weights = [], []
    for bits in range(1, 1 << len(labels)):
        S = frozenset(v for i, v in enumerate(labels) if bits >> i & 1)
        if any(not S.isdisjoint(graph[v]) for v in S):
            continue
        if any(S.isdisjoint(q) for q in requests):
            continue
        selected = tuple(children[v] for v in sorted(S))
        mass = prod(node.mass for node in selected)
        if mass:
            options.append(selected)
            weights.append(mass)
    return Node(vertices, sum(weights), tuple(options), tuple(weights))


def nest(graph, activities, required):
    """Repeated contraction on any labels, keeping the original requirements at every level."""
    children = {v: Node(frozenset((v,)), activities[v]) for v in graph}
    bound = max(8, len(graph).bit_length())
    if not children:
        return Node(frozenset(), 0)
    tasks = [set(graph)]
    while tasks:
        current = tasks.pop()
        if len(current) == 1:
            continue
        piece = graph.subgraph(current)
        if len(current) <= bound:
            children[min(current)] = combine(piece, children, required)
            continue
        parts = small_modules(piece, len(piece)-1)
        if len(parts) == len(current):
            raise ValueError("a recovered prime quotient exceeds the exact enumeration bound")
        tasks.append({min(s) for s in parts})
        tasks.extend(s for s in parts if len(s) > 1)
    return children[min(graph)]


def select(node, allow_empty, rng):
    if allow_empty and rational_index((1, node.mass), rng) == 0:
        return set()
    answer, stack = set(), [node]
    while stack:
        piece = stack.pop()
        if len(piece.vertices) == 1:
            answer.update(piece.vertices)
        else:
            stack.extend(piece.choices[rational_index(piece.weights, rng)])
    return answer


class NestedShore(ConflictShore):
    def __init__(self, law, old, logical):
        super().__init__(law, old, logical)
        self.tree = nest(self.graph, self.weights, self.required)
        if not self.tree.mass and self.required:
            raise EmptyShore("all reconstructed clique-covering words have zero mass")

    def mass(self, count):
        return self.constant*(self.tree.mass+int(not self.required))

    def draw(self, count, rng):
        return self.word(select(self.tree, not self.required, rng), rng)


class ReceivedNestedReference(ReceivedMatchingReference):
    shore_type = NestedShore


def draw_numbered_nested(printed, pins, observations, rng):
    reader = NumberedCyclicSAT(printed)
    model = ReceivedNestedReference(reader, pins, observations)
    return reader.native.complete(model.draw(rng))
