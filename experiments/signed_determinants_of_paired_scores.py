"""Signed matching measurements of every numerical activity in the physical positive paired print."""

from itertools import combinations

from one_random_hash_of_a_paired_score import exterior_factor
from random_scores_on_paired_permanent_prints import doubled_host, paired_panel_layout
from symmetric_rank_one_detectors import exact_det


def permutation_sign(perm):
    return (-1)**sum(a > b for a, b in combinations(perm, 2))


def matrix_positions(vertices, edges):
    neighbors = [[] for _ in range(vertices)]
    for a, b in edges:
        neighbors[a].append(b)
        neighbors[b].append(a)
    colors = {}
    for start in range(vertices):
        if start in colors:
            continue
        colors[start] = 0
        queue = [start]
        for v in queue:
            for u in neighbors[v]:
                if u not in colors:
                    colors[u] = 1-colors[v]
                    queue.append(u)
                elif colors[u] == colors[v]:
                    raise ValueError("the measurement needs a bipartite graph")
    left, right = ({v: i for i, v in enumerate(sorted(n for n in colors if colors[n] == color))}
                   for color in (0, 1))
    if len(left) != len(right):
        raise ValueError("the two parts must have equal sizes")
    return [(left[a], right[b]) if a in left else (left[b], right[a]) for a, b in edges]


class PairedMeasurement:
    """The canonical printed site order supplies one independent representative per edge."""
    def __init__(self, vertices, edges, layout=None):
        self.edges = list(edges)
        self.core, self.sites, self.reps = layout if layout is not None else paired_panel_layout(
            vertices, self.edges)
        self.positions = matrix_positions(vertices, self.edges)
        self.order = vertices//2

    def factor(self, prime, points):
        """Keep both weights until forced edges have been processed; axes need no inversion."""
        zeros, ones = [1]*len(self.edges), [1]*len(self.edges)
        scale = 1
        for edge, (a, b) in zip(self.sites, points, strict=True):
            if edge is None:
                scale = scale*a % prime
            else:
                zeros[edge] = zeros[edge]*a % prime
                ones[edge] = ones[edge]*b % prime
        weights, occupied = [], set()
        for e, (zero, one) in enumerate(zip(zeros, ones, strict=True)):
            if zero:
                scale = scale*zero % prime
                weights.append(one*pow(zero, -1, prime) % prime)
            else:
                if not one or occupied.intersection(self.edges[e]):
                    return 0, [0]*len(self.edges)
                occupied.update(self.edges[e])
                weights.append(one)
        for e, ends in enumerate(self.edges):
            if zeros[e] and occupied.intersection(ends):
                weights[e] = 0
        return scale, weights

    def signed_value(self, prime, factored, signing):
        scale, weights = factored
        if not scale:
            return 0
        matrix = [[0]*self.order for _ in range(self.order)]
        for e, ((i, j), w) in enumerate(zip(self.positions, weights, strict=True)):
            matrix[i][j] = -w if signing >> e & 1 else w
        return scale*exact_det(matrix) % prime

    def matching_sign(self, mask):
        pairs = sorted(position for e, position in enumerate(self.positions) if mask >> e & 1)
        rows, columns = zip(*pairs)
        if rows != tuple(range(self.order)) or sorted(columns) != list(range(self.order)):
            raise ValueError("the supplied edges do not form a perfect matching")
        return permutation_sign(columns)

    def hash_predictor(self, frozen_sites, signing):
        """An actual polynomial-time bit on every mask, including all exposed erasures."""
        head_size = len(self.sites)

        def predict(prime, rows, points, h):
            outer = exterior_factor(prime, points[head_size:], frozen_sites)
            if not outer:
                return 0
            signed = self.signed_value(prime, self.factor(prime, points[:head_size]), signing)
            return (h & (outer*signed % prime)).bit_count() % 2

        return predict


def path_matching(side, vertex, port):
    """Internal edges left by selecting old port number port on one path."""
    start = side**2+vertex*(2*side-2)
    return sum(1 << (start+i) for i in (*range(0, 2*port, 2), *range(2*port+1, 2*side-2, 2)))


def lift_permutation(side, perm):
    if sorted(perm) != list(range(side)):
        raise ValueError("expected a permutation of the matrix labels")
    mask = 0
    for i, j in enumerate(perm):
        mask |= 1 << (side*i+j)
        mask |= path_matching(side, i, j) | path_matching(side, side+j, i)
    return mask


def restricted_signing(side, measurement, signing):
    """The projected signed determinant on the original row-column weights, with its global sign."""
    _, _, base_edges = doubled_host(side)
    identity = lift_permutation(side, range(side))
    mirror = identity << base_edges
    global_sign = measurement.matching_sign(identity | mirror)*(-1)**((signing & mirror).bit_count())
    signs = []
    for i in range(side):
        row = []
        for j in range(side):
            local = (1 << (i*side+j)) | path_matching(side, i, j) | path_matching(side, side+j, i)
            row.append((-1)**((local & signing).bit_count()))
        signs.append(row)
    return global_sign, signs
