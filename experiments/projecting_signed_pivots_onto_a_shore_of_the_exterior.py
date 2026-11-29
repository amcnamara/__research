"""Construct a named word from signed comparisons between pivots and one exterior shore."""

from itertools import product

import networkx as nx

from gaussian_witnesses_on_signed_ordinary_triples import loss
from high_girth_tables_for_balanced_pivot_sources import optimal_word
from recovering_signed_five_row_paths import recover_printed_junctions
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word
from small_components_of_the_balanced_exterior import ExteriorComponents


class ShoreProjection:
    def __init__(self, model):
        if not model.rows:
            raise ValueError("a nonempty signed source is required")
        self.model = model
        self.tested = {}
        self.free = set()
        self.comparisons = nx.Graph()
        for component, rows in model.by_component.items():
            graph = nx.Graph((abs(a), abs(b)) for _, a, b in rows)
            colors = nx.bipartite.color(graph)
            left = {v for v in graph if colors[v] == 0}
            right = set(graph) - left
            if len(left) == len(right):
                raise ValueError("the smaller shore must be identifiable in each component")
            if len(left) > len(right):
                left, right = right, left
            self.tested[component] = tuple(sorted(left))
            self.free.update(right)
            for p, a, b in rows:
                chosen = a if abs(a) in left else b
                parity = 1 ^ (p < 0) ^ (chosen < 0)
                self.comparisons.add_edge(abs(p), abs(chosen), parity=parity)

    def solution(self):
        word = {}
        for root in self.comparisons:
            if root in word:
                continue
            word[root] = 0
            for u, v in nx.bfs_edges(self.comparisons, root):
                word[v] = word[u] ^ self.comparisons[u][v]["parity"]
        if any(word[u] ^ word[v] != parity for u, v, parity in self.comparisons.edges(data="parity")):
            return None
        word.update(dict.fromkeys(self.free, 0))
        if loss(self.model.rows, word):
            raise ArithmeticError("a consistent signed comparison must satisfy its ternary row")
        return word

    def covered_word(self, codebooks):
        """Choose signed-shore codewords near a solved phase, including its complement."""
        reference = self.solution()
        if reference is None:
            return None
        if codebooks.keys() != self.tested.keys():
            raise ValueError("supply one complement-closed codebook per tested shore")
        centers = {}
        for component, sites in self.tested.items():
            options = set(codebooks[component])
            full = (1 << len(sites)) - 1
            if not options or any(x < 0 or x > full or (x ^ full) not in options for x in options):
                raise ValueError("each binary codebook must be nonempty and complement closed")
            target = sum(reference[v] << j for j, v in enumerate(sites))
            centers[component] = min(options, key=lambda x: ((x ^ target).bit_count(), x))
        best = None
        for phase, free_bit in product((0, 1), repeat=2):
            exterior = dict.fromkeys(self.free, free_bit)
            for component, sites in self.tested.items():
                center = centers[component]
                exterior.update((v, ((center >> j) & 1) ^ phase) for j, v in enumerate(sites))
            word = optimal_word(self.model.rows, exterior)
            score = loss(self.model.rows, word)
            if best is None or score < best[0]:
                best = score, word
        return best


def covering_code(length, radius):
    """Greedily cover a Boolean cube, then close the centers under complementation."""
    if not 0 <= radius <= length:
        raise ValueError("the radius must lie between zero and the word length")
    size = 1 << length
    offsets = [i for i in range(size) if i.bit_count() <= radius]
    uncovered = set(range(size))
    centers = set()
    while uncovered:
        center = max(range(size), key=lambda x: sum((x ^ d) in uncovered for d in offsets))
        centers.update((center, center ^ (size - 1)))
        for x in (center, center ^ (size - 1)):
            uncovered.difference_update(x ^ d for d in offsets)
    return frozenset(centers)


def native_shore_word(printed):
    printed = tuple(map(tuple, printed))
    source, decorated, mapping = recover_printed_junctions(printed)
    word = ShoreProjection(ExteriorComponents(source)).solution()
    if word is None:
        return None
    return _physical_word(printed, source, decorated, mapping, word, 0)
