"""Encode physical five-neighbor service terms with ordinary clauses and local trees."""

from collections import defaultdict
from dataclasses import dataclass
from itertools import combinations

import networkx as nx

from matched_components_at_the_clause_cutoff import maximum_matching


def compatible(first, second):
    return all(-lit not in second for lit in first)


def residual_literals(neighbors, start):
    if (len(neighbors) == 6 and sum(map(len, neighbors.values())) == 14 and
            nx.is_bipartite(nx.Graph(neighbors))):
        # A six-vertex reduced bipartite graph with seven edges is a domino.
        # Its two squares share the edge between the two degree-three vertices.
        first, second = (v for v, adjacent in neighbors.items() if len(adjacent) == 3)
        positive, negative = start+3, start+4
        labels = {first: positive, second: negative}
        low = (v for v in neighbors if v != first and v in neighbors[second])
        for axis, left in enumerate(low, start+1):
            right, = neighbors[left] - {second}
            labels[left], labels[right] = axis, -axis
        clauses = [(-positive, start+1), (-positive, start+2),
                   (-negative, -start-1), (-negative, -start-2)]
        return labels, clauses, start+4
    labels = {v: i for i, v in enumerate(neighbors, start+1)}
    constraints = [(-labels[i], -labels[j]) for i, links in neighbors.items()
                   for j in links if labels[i] < labels[j]]
    return labels, constraints, start + len(labels)


def component_literals(graph, start, *, allow_residual):
    """Realize all stable selections, preserving a residual conflict graph when requested."""
    if not len(graph) or not nx.is_connected(graph):
        raise ValueError("a nonempty connected conflict component is required")
    neighbors = {i: set(graph[i]) for i in graph}
    archive = []
    while len(neighbors) > 1:
        twins = {}
        for i, links in neighbors.items():
            key = frozenset(links)
            if key in twins:
                other, pendant = twins[key], False
                break
            twins[key] = i
        else:
            found = next(((i, next(iter(links))) for i, links in neighbors.items() if len(links) == 1), None)
            if found is None:
                if allow_residual:
                    break
                raise ValueError("the conflict component has a residual with no pendant or false twin")
            i, other = found
            pendant = True
        archive.append((i, other, pendant))
        for j in neighbors.pop(i):
            neighbors[j].remove(i)
    labels, constraints, last = residual_literals(neighbors, start)
    for i, other, pendant in reversed(archive):
        if pendant:
            old = labels[other]
            last += 1
            constraints.append((-last, old))
            labels[other] = last
            labels[i] = -last
        else:
            labels[i] = labels[other]
    return labels, tuple(constraints), last


def tree_literals(graph, start):
    """Realize the stable sets of a connected pendant/twin graph by tree clauses."""
    return component_literals(graph, start, allow_residual=False)


def matching_deficit(incidence):
    matched, _ = maximum_matching(incidence, incidence)
    return len(incidence) - len(matched)


@dataclass
class PhysicalCNF:
    scopes: dict
    labels: dict
    terms: dict
    primary: tuple
    side: tuple
    components: tuple
    representatives: dict

    def physical_bits(self, word):
        def true(lit):
            return word[abs(lit)] ^ (lit < 0)

        if not all(any(true(lit) for lit in row) for row in self.side):
            raise ValueError("the ordinary word violates a local binary clause")
        selected = set()
        for cell, row in self.labels.items():
            owner = next((root for root, lit in row.items() if true(lit)), None)
            if owner is None:
                raise ValueError("an ordinary cell clause is false")
            selected.update(self.terms[cell][owner])
        if any(-lit in selected for lit in selected):
            raise ArithmeticError("the decoded physical service requirements conflict")
        bits = {v: 0 for v in self.representatives}
        bits.update({abs(lit): int(lit > 0) for lit in selected})
        return bits

    def deficits(self):
        encoded = {i: tuple(map(abs, row)) for i, row in enumerate(self.primary + self.side)}
        ranks = self.local_cycle_ranks()
        trees_only = {i: tuple(part for part in parts if not ranks[part]) for i, parts in self.scopes.items()}
        predicted = matching_deficit(trees_only) + sum(max(0, rank-1) for rank in ranks)
        return predicted, matching_deficit(encoded)

    def local_cycle_ranks(self):
        ranks = []
        for root, cells, constraints in self.components:
            variables = {abs(self.labels[i][root]) for i in cells}
            variables.update(abs(lit) for row in constraints for lit in row)
            ranks.append(1 + len(constraints) - len(variables))
        return tuple(ranks)


def compile_conflict_components(source, *, allow_residual=False, local_encoder=component_literals):
    system = source.aligned_system()
    if system is None:
        raise ValueError("the signed root identifications are inconsistent")
    roots, equations = system
    if len(equations) != len(source.active) or any(len(row) != 4 for row in equations.values()):
        raise ValueError("each active cell must have four different aligned roots")
    labels = {i: {} for i in equations}
    scopes = {i: [] for i in equations}
    physical = {}
    root_terms = defaultdict(dict)
    for i, (singles, double) in source.active.items():
        terms = [(v,) for v in singles] + [double]
        physical[i] = {}
        for term in terms:
            root = abs(roots[abs(term[0])])
            physical[i][root] = term
            root_terms[root][i] = term
    last = 0
    side = []
    components = []
    for root, terms in sorted(root_terms.items()):
        graph = nx.Graph()
        graph.add_nodes_from(terms)
        graph.add_edges_from((i, j) for i, j in combinations(terms, 2) if not compatible(terms[i], terms[j]))
        for part in nx.connected_components(graph):
            local, constraints, last = local_encoder(graph.subgraph(part), last, allow_residual=allow_residual)
            number = len(components)
            for i, lit in local.items():
                labels[i][root] = lit
                scopes[i].append(number)
            components.append((root, frozenset(part), constraints))
            side.extend(constraints)
    primary = tuple(tuple(row.values()) for row in labels.values())
    return PhysicalCNF(scopes, labels, physical, primary, tuple(side), tuple(components), roots)
