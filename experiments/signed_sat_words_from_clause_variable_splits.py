"""Recover physical SAT words when the coherent projection splits into small MU factors."""

from collections import Counter, defaultdict
from dataclasses import dataclass
from itertools import product

import networkx as nx

from merging_differently_trimmed_queries_on_twin_sat_sites import twin_numbered_word
from physical_sat_words_from_one_unmatched_aligned_cell import SingleDefectSource
from reading_binary_low_services_from_supported_triangles import numbered_triangle_services


def satisfy_local(rows):
    """Pick one signed term per row. Each leaf of the decomposition has bounded size."""
    for choice in product(*rows):
        selected = {lit for term in choice for lit in term}
        if all(-lit not in selected for lit in selected):
            return {abs(lit): int(lit > 0) for lit in selected}
    return None


@dataclass
class Factor:
    rows: frozenset
    root: int = 0
    children: tuple = ()
    selected: tuple = ()
    deletions: dict | None = None
    physical: dict | None = None


def split_at_a_root(equations):
    graph = nx.Graph()
    graph.add_nodes_from(~i for i in equations)
    for i, row in equations.items():
        graph.add_edges_from((~i, abs(lit)) for lit in row)
    if not nx.is_connected(graph):
        raise ValueError("expected one connected projected factor")
    for root in nx.articulation_points(graph):
        if root < 0:
            continue
        residual = nx.restricted_view(graph, [root], [])
        components = list(nx.connected_components(residual))
        if len(components) != 2:
            continue
        groups = tuple({~n for n in part if n < 0} for part in components)
        positive = {i for i, row in equations.items() if root in row}
        negative = {i for i, row in equations.items() if -root in row}
        if positive <= groups[1]:
            groups = groups[::-1]
        if positive and negative and positive <= groups[0] and negative <= groups[1]:
            children = tuple({i: tuple(lit for lit in equations[i] if abs(lit) != root)
                              for i in sorted(part)} for part in groups)
            return root, (tuple(sorted(positive)), tuple(sorted(negative))), children
    return None


def read_factors(equations, terms, leaf_cap):
    factors = [None]
    stack = [(0, equations)]
    while stack:
        index, current = stack.pop()
        factor = Factor(frozenset(current))
        factors[index] = factor
        split = split_at_a_root(current)
        if split is not None:
            factor.root, factor.selected, children = split
            first = len(factors)
            factor.children = first, first+1
            factors.extend((None, None))
            stack.extend(zip(factor.children, children, strict=True))
            continue
        if len(current) > leaf_cap:
            raise ValueError("irreducible projected factor exceeds the requested bound")
        coherent = {i: tuple((lit,) for lit in row) for i, row in current.items()}
        if satisfy_local(coherent.values()) is not None:
            raise ValueError("expected a minimally unsatisfiable coherent leaf")
        factor.deletions = {}
        for i in current:
            witness = satisfy_local([v for j, v in coherent.items() if j != i])
            if witness is None:
                raise ValueError("a coherent leaf is still unsatisfiable after one deletion")
            factor.deletions[i] = witness
        factor.physical = satisfy_local([tuple(terms[i][abs(lit)] for lit in row)
                                         for i, row in current.items()])
    return factors


def coherent_deletion(factors, index, deleted):
    values = {}
    pending = [(index, deleted)]
    while pending:
        index, deleted = pending.pop()
        node = factors[index]
        if not node.children:
            values.update(node.deletions[deleted])
            continue
        side = int(deleted not in factors[node.children[0]].rows)
        values[node.root] = side
        pending.append((node.children[side], deleted))
        pending.append((node.children[1-side], node.selected[1-side][0]))
    return values


def physical_optimum(factors, terms, roots):
    aliases = defaultdict(list)
    for v, root in roots.items():
        aliases[abs(root)].append((v, root < 0))

    def lift(values):
        return {v: bit ^ flipped for root, bit in values.items() for v, flipped in aliases[root]}

    for node in reversed(factors):
        if not node.children:
            continue
        for side, index in enumerate(node.children):
            if factors[index].physical is None:
                continue
            other = 1-side
            values = coherent_deletion(factors, node.children[other], node.selected[other][0])
            values[node.root] = side
            node.physical = factors[index].physical | lift(values)
            break
        else:
            for i, j in product(*node.selected):
                first, second = terms[i][node.root], terms[j][node.root]
                if any(-lit in second for lit in first):
                    continue
                values = coherent_deletion(factors, node.children[0], i)
                values.update(coherent_deletion(factors, node.children[1], j))
                node.physical = lift(values) | {abs(lit): int(lit > 0) for lit in first + second}
                break
    if factors[0].physical is not None:
        return factors[0].physical, 0
    i = min(factors[0].rows)
    return lift(coherent_deletion(factors, 0, i)), 1


class SplitProjectionSource(SingleDefectSource):
    def factored_optimum(self, leaf_cap=7):
        system = self.aligned_system()
        if system is None:
            raise ValueError("inconsistent signed double identifications")
        roots, equations = system
        if len(equations) != len(self.active) or any(len(row) != 4 for row in equations.values()):
            raise ValueError("four distinct aligned roots are required")
        terms = {}
        graph = nx.Graph()
        for i, (singles, double) in self.active.items():
            row = [(v,) for v in singles] + [double]
            terms[i] = {abs(roots[abs(t[0])]): t for t in row}
            graph.add_edges_from((~i, v) for v in terms[i])
        word = {v: 0 for v in self.singletons}
        optimum = 0
        sizes = Counter()
        for part in nx.connected_components(graph):
            local = {~n: equations[~n] for n in sorted(part) if n < 0}
            factors = read_factors(local, terms, leaf_cap)
            sizes.update(len(f.rows) for f in factors if not f.children)
            update, loss = physical_optimum(factors, terms, roots)
            word.update(update)
            optimum += loss
        completed, cost = self.complete(word)
        if cost != optimum:
            raise ArithmeticError("literal old score disagrees with the projected split optimum")
        return completed, cost, sizes

    def split_word(self):
        try:
            return self.factored_optimum()[0]
        except ValueError:
            return self.old_word()


def split_old_word(rows):
    return SplitProjectionSource(Counter(map(tuple, rows))).split_word()


def split_numbered_word(printed, repetitions):
    return twin_numbered_word(printed, repetitions, split_old_word)


def split_triangle_words(printed):
    return numbered_triangle_services(printed, lambda counts: SplitProjectionSource(counts).split_word(),
                                      source_type=SplitProjectionSource)
