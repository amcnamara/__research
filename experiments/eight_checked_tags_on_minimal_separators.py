"""Finite minimal coordinate separators for lists of eight checked hidden tags."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations_with_replacement, product
from math import gcd

from coherent_sign_reads_for_a_hidden_witness import TagInterrogation
from heralded_parity_queries import volume
from one_hidden_witness_and_latin_source_operations import OutlierCorrection, outlier_word


def eight_hit(cells, reads):
    if cells < 3 or not 0 <= reads <= cells:
        raise ValueError("expected at least three signs and a valid query cap")
    return Fraction(volume(cells-3, reads), 1 << (cells-3))


class SixSignStar(OutlierCorrection):
    """One query, followed by center, six unit offsets and antipode in a cyclic order."""

    offsets = (0, 1, 2, 4, 8, 16, 32, 63)

    def __init__(self, base_sites, witness_count):
        super().__init__(base_sites, 6, witness_count, 1, 8)
        self.circuit = TagInterrogation(6, 1)
        self.coverage = Fraction(1, 2)

    def inspect(self, oracle, point_test, rng):
        guess = self.circuit.measure(oracle, rng)
        start = rng.randrange(8)
        for j in range(8):
            tag = guess ^ self.offsets[(start+j) % 8]
            word = outlier_word(self.base_sites, 6, tag)
            if point_test(word):
                return word
        return None


def rooted_shape(neighbors, vertex, parent):
    return tuple(sorted(rooted_shape(neighbors, child, vertex)
                        for child in neighbors[vertex] if child != parent))


def tree_shapes(maximum):
    """Unlabelled trees by leaf insertion and rooted parenthesis codes."""
    trees = {1: ((),)}
    for n in range(2, maximum+1):
        found = {}
        for previous in trees[n-1]:
            for parent in range(n-1):
                edges = (*previous, (parent, n-1))
                neighbors = [[] for _ in range(n)]
                for a, b in edges:
                    neighbors[a].append(b)
                    neighbors[b].append(a)
                key = min(rooted_shape(neighbors, v, None) for v in range(n))
                found.setdefault(key, edges)
        trees[n] = tuple(found.values())
    return trees


def tree_words(edges, first_direction):
    """Root at zero and label each tree edge by its own cube coordinate."""
    labels = [0]
    for j, (parent, child) in enumerate(edges):
        assert child == len(labels)
        labels.append(labels[parent] ^ (1 << (first_direction+j)))
    return tuple(labels)


def projected_forests(dimension, trees):
    """Every minimal-separator image is isometric to at least one emitted set."""
    count = 8-dimension
    for sizes in combinations_with_replacement(range(1, 9), count):
        if sum(sizes) != 8:
            continue
        for shapes in product(*(trees[n] for n in sizes)):
            parts = []
            used = 0
            for tree in shapes:
                parts.append(tree_words(tree, used))
                used += len(tree)
            assert used == dimension
            for shifts in product(range(1 << dimension), repeat=count-1):
                centers = (0, *shifts)
                words = tuple(x^shift for shift, part in zip(centers, parts) for x in part)
                if len(set(words)) == 8:
                    yield tuple(sorted(words))


def psd_pivots(matrix):
    """Exact Schur complement with a positive scalar normalization. Return the signed pivots."""
    pivots = []
    while matrix:
        pivot = matrix[0][0]
        pivots.append(pivot)
        if pivot < 0 or pivot == 0 and any(matrix[0][1:]):
            return False, tuple(pivots)
        if not pivot:
            matrix = [row[1:] for row in matrix[1:]]
            continue
        smaller = [[pivot*matrix[i][j]-matrix[i][0]*matrix[0][j]
                    for j in range(1, len(matrix))] for i in range(1, len(matrix))]
        common = gcd(*(x for row in smaller for x in row))
        matrix = ([[x//common for x in row] for row in smaller] if common > 1 else smaller)
    return True, tuple(pivots)


@cache
def kernels(dimension, reads):
    model = TagInterrogation(dimension, reads)
    return tuple(model.kernel(j) for j in range(dimension+1))


def shifted_projection(dimension, reads, words):
    kernel = kernels(dimension, reads)
    face_bound = 8*volume(dimension-3, reads)
    return [[(face_bound if i == j else 0)-kernel[(u^v).bit_count()]
             for j, v in enumerate(words)] for i, u in enumerate(words)]


def rectangle_blocks(cells, words):
    """Identify free coordinates repeated in three disjoint blocks, up to translation."""
    counts = Counter()
    for j in range(cells):
        pattern = tuple(((word ^ words[0]) >> j) & 1 for word in words)
        if any(pattern):
            counts[pattern] += 1
    return tuple(sorted(counts.values())) if len(counts) == 3 else ()


def maximizing_list(cells, reads, words):
    """Decide whether the fixed eight-tag list attains the universal hit bound."""
    if len(words) != 8 or len(set(words)) != 8 or not 0 <= reads <= cells:
        raise ValueError("expected eight distinct tags and a valid query cap")
    if any(word < 0 or word >= 1 << cells for word in words):
        raise ValueError("tag outside the given cube")
    if reads == 0 or reads >= cells-1:
        return True
    if reads == cells-2:
        # Gram matrix for the real affine coordinates (1, x_1, ..., x_k).
        gram = [[1+(u & v).bit_count() for v in words] for u in words]
        positive, pivots = psd_pivots(gram)
        assert positive
        return 0 in pivots
    blocks = rectangle_blocks(cells, words)
    if reads == cells-3:
        return bool(blocks)
    if blocks in ((1, 1, 1), (1, 1, cells-2)):
        return True
    return cells == 6 and reads == 1 and any(
        {word ^ center for word in words} == set(SixSignStar.offsets) for center in words)


def forest_certificate():
    trees = tree_shapes(8)
    results = {}
    for d in (5, 6, 7):
        candidates = list(projected_forests(d, trees))
        distinct = sorted(set(candidates))
        for reads in range(1, d-3):
            singular = 0
            for words in distinct:
                positive, pivots = psd_pivots(shifted_projection(d, reads, words))
                if not positive:
                    raise ArithmeticError((d, reads, words, pivots))
                singular += 0 in pivots
            results[d, reads] = len(candidates), len(distinct), singular
    return results
