"""Cover each whole exterior component; switch only pivot incidences inside their old slots."""

from itertools import combinations
from fractions import Fraction
from math import ceil

import networkx as nx

from whole_component_pivot_laws import distinct_contacts, model_from_rows


class WholeComponentCover:
    def __init__(self, model, layers, rng=None):
        distinct_contacts(model)
        if layers < 1:
            raise ValueError("a cover needs at least one layer")
        self.model, self.layers = model, layers
        self.slots, self.perms = [], {}
        self.graph = nx.Graph()
        for c, rows in model.by_component.items():
            for row in rows:
                p = abs(row[0])
                perm = list(range(layers))
                if rng is not None:
                    rng.shuffle(perm)
                self.slots.append((p, c, row))
                self.perms[p, c] = perm
                self.graph.add_edges_from(((p, i), (c, j)) for i, j in enumerate(perm))

    def squares(self):
        """Enumerate complete factor-incidence four-cycles by their two component copies."""
        seen = {}
        for p in self.model.pivots:
            for i in range(self.layers):
                v = p, i
                for c, d in combinations(sorted(self.graph[v]), 2):
                    previous = seen.setdefault((c, d), [])
                    for w in previous:
                        yield w, c, v, d
                    previous.append(v)

    def _swap(self, p, c, a, b):
        perm = self.perms[p, c]
        x, y = (p, a), (p, b)
        u, v = (c, perm[a]), (c, perm[b])
        self.graph.remove_edges_from(((x, u), (y, v)))
        self.graph.add_edges_from(((x, v), (y, u)))
        perm[a], perm[b] = perm[b], perm[a]

    def _creates_square(self, p1, c1, p2, c2):
        """A four-cycle using both new edges would require a removed edge."""
        excluded = {p1, p2}
        for pivot, old, new in ((p1, c1, c2), (p2, c2, c1)):
            new_neighbors = self.graph[new].keys()
            for other in self.graph[pivot]:
                if other != old and (self.graph[other].keys() & new_neighbors)-excluded:
                    return True
        return False

    def remove_squares(self):
        count = 0
        while (cycle := next(self.squares(), None)) is not None:
            pivot, component = cycle[:2]
            p, i = pivot
            c, _ = component
            perm = self.perms[p, c]
            for j, second_layer in enumerate(perm):
                if j != i and not self._creates_square(pivot, component, (p, j), (c, second_layer)):
                    self._swap(p, c, i, j)
                    count += 1
                    break
            else:
                raise ValueError("no admissible mate in this cover size")
        return count

    def connect(self):
        parts = list(nx.connected_components(self.graph))
        if len(parts) == 1:
            return 0
        if nx.is_forest(self.model.interaction):
            raise ValueError("a tree has no connected cover of degree greater than one")
        cycle = nx.find_cycle(self.model.interaction)
        a, b = cycle[0]
        p, c = (a, b) if a > 0 else (b, a)
        representatives = [next(i for v, i in part if v == p) for part in parts]
        for i in representatives[1:]:
            self._swap(p, c, representatives[0], i)
        return len(parts)-1

    def lifted_name(self, lit, layer):
        name = (abs(lit)-1)*self.layers+layer+1
        return name if lit > 0 else -name

    def print_rows(self):
        result = []
        for p, c, (first, a, b) in self.slots:
            for i, j in enumerate(self.perms[p, c]):
                result.append((self.lifted_name(first, i), self.lifted_name(a, j), self.lifted_name(b, j)))
        return result

    def optimized_loss(self, exterior):
        """Exactly minimize over every pivot copy after fixing actual exterior bits by old site and layer."""
        demands = {}
        for p, c, (first, a, b) in self.slots:
            for i, j in enumerate(self.perms[p, c]):
                if exterior[abs(a), j] != (a > 0) and exterior[abs(b), j] != (b > 0):
                    pair = demands.setdefault((p, i), [0, 0])
                    pair[int(first > 0)] += 1
        return sum(min(pair) for pair in demands.values())


def certified_layers(row_count, maximum_degree, delta):
    delta = Fraction(delta)
    if row_count < 1 or maximum_degree < 1 or not 0 < delta < 1:
        raise ValueError("expected a nonempty cover and a gap allowance strictly between zero and one")
    return max(16*(maximum_degree+1)**4, ceil(64*(row_count+1)**3/delta))


def spread_compact_input(rows, delta, rng, half=15):
    """The polynomial randomized map for the low-exterior-entropy compact gap reduction."""
    model = model_from_rows(rows, half)
    if not nx.is_connected(model.interaction):
        raise ValueError("the compact source must be connected")
    if nx.is_tree(model.interaction):
        return model.rows, 0, 0
    layers = certified_layers(len(model.rows), max(d for _, d in model.interaction.degree), delta)
    cover = WholeComponentCover(model, layers, rng)
    switches = cover.remove_squares()
    merges = cover.connect()
    return cover.print_rows(), switches, merges
