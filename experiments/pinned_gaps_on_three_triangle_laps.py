"""Exact full draws and deterministic relative counts across pinned printed gaps."""

from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import prod
from random import SystemRandom

from counted_boundaries_on_a_private_clause_cycle import IDENTITY, matrix_product
from dense_lap_partition_count import gas_partition_interval
from four_phase_threshold_counts import _pins, _private_matrices, _trace
from known_parent_xor_gas import WeightedGas
from passive_packet_perfect_sample import coin, weighted_index
from perfect_fano_winding import integer_weights
from walls_on_three_frustrated_triangle_laps import PATTERNS


RATE = F(1, 88)


def _restrict_column(matrix, bit):
    if bit is None:
        return matrix
    return tuple(value if (i % 2 == bit) else 0 for i, value in enumerate(matrix))


def _split(matrix):
    """Return row and column unaries, column flip, and two diagonal excesses."""
    a, b, c, d = matrix
    flip = a*d < b*c
    if flip:
        a, b, c, d = b, a, d, c
    h = F(a*d, b*c)
    k = (1+h)/2
    excess = (k-1, h/k-1)
    if max(excess) > RATE:
        raise ValueError("printed gap exceeded its certified contraction")
    columns = (F(1), F(b, a)*k)
    return (a/k, c), columns[::-1] if flip else columns, int(flip), excess


class SeparatedFreeRecords:
    """records pin named even patterns; private pins index the printed private word h."""

    def __init__(self, law, records, private=None):
        self.law = law
        self.records = _pins(records, law.n, 4)
        self.private = _pins(private, law.length, 2)
        self.free = tuple(v for v in range(law.n) if v not in self.records)
        self.base_b = law.alternating ^ sum(law.full_labels[v][8*p][0]
                                            for v, p in self.records.items())
        self.gaps = []
        self.gas = None
        base = _private_matrices(law, self.base_b, "printed")
        self.scale = law.unit / law.integer_scale
        if not self.free:
            fixed = sum(1 << i for i in self.private)
            ones = sum(h << i for i, h in self.private.items())
            self.scale *= _trace(base, 0, law.length, fixed, ones)
            return

        roles = {s: (j, k) for j, v in enumerate(self.free)
                 for k, s in enumerate(law.positions[v])}
        slots = sorted(roles)
        arcs = list(zip(slots, slots[1:] + [slots[0]+law.length]))
        if any(end-start < 5 for start, end in arcs):
            raise ValueError("consecutive free printed slots must have cyclic step at least five")
        flipped = _private_matrices(law, self.base_b ^ sum(1 << i for i in slots), "printed")
        endpoints = {(s+d) % law.length for s in slots for d in (-1, 1)}
        factors = {s: [F(1), F(1)] for s in endpoints}
        self.touched = []
        for start, end in arcs:
            matrix = IDENTITY
            for step in range(start+2, end):
                i = step % law.length
                item = base[i]
                if step < end-1:
                    item = _restrict_column(item, self.private.get(i))
                matrix = matrix_product(matrix, item)
            row, col, flip, excess = _split(matrix)
            for s, values in (((start+1) % law.length, row), ((end-1) % law.length, col)):
                factors[s] = [a*b for a, b in zip(factors[s], values)]
            if max(excess):
                u, i = roles[start]
                v, j = roles[end % law.length]
                self.gaps.append((u, 2*i+1, v, 2*j, flip, excess))
                self.touched.append(frozenset((u, v)))

        self.weights = []
        self.boundaries = []
        for v in self.free:
            kernels = []
            for s in law.positions[v]:
                after = (s+1) % law.length
                kernels.append([matrix_product(_restrict_column(tables[s], self.private.get(s)),
                                               tables[after]) for tables in (base, flipped)])
            values = []
            for record, bits in product(range(4), range(64)):
                mass = F(1)
                for k, s in enumerate(law.positions[v]):
                    left, right = (bits >> (2*k)) & 1, (bits >> (2*k+1)) & 1
                    before, after = (s-1) % law.length, (s+1) % law.length
                    if left != self.private.get(before, left) or right != self.private.get(after, right):
                        mass = F(0)
                        break
                    matrix = kernels[k][PATTERNS[record][k]]
                    mass *= matrix[2*left+right]*factors[before][left]*factors[after][right]
                values.append(mass)
            self.scale *= sum(values)
            weights = tuple(integer_weights(values))
            boundary = tuple(sum(weights[bits::64]) for bits in range(64))
            self.weights.append(weights)
            self.boundaries.append((boundary, sum(boundary)))
        if self.gaps:
            at_vertex = defaultdict(set)
            for e, vertices in enumerate(self.touched):
                for v in vertices:
                    at_vertex[v].add(e)
            graph = [set.union(*(at_vertex[v] for v in edge)) - {i}
                     for i, edge in enumerate(self.touched)]
            self.gas = WeightedGas(graph, [RATE]*len(graph), self.activity, self._thin)

    @lru_cache(maxsize=1024)
    def _projection(self, v, mask, bits):
        weights, total = self.boundaries[v]
        return F(sum(w for x, w in enumerate(weights) if x & mask == bits), total)

    @lru_cache(maxsize=1024)
    def activity(self, component):
        """Sum the two possible diagonal endpoint assignments on each marked gap."""
        edges = [self.gaps[i] for i in sorted(component)]
        total = F(0)
        for states in product((0, 1), repeat=len(edges)):
            forced = defaultdict(int)
            masks = defaultdict(int)
            value = F(1)
            for (v, i, w, j, flip, excess), state in zip(edges, states):
                masks[v] |= 1 << i
                masks[w] |= 1 << j
                forced[v] |= state << i
                forced[w] |= (state ^ flip) << j
                value *= excess[state]
            total += value*prod(self._projection(v, mask, forced[v]) for v, mask in masks.items())
        return total

    def partition_interval(self, epsilon):
        epsilon = F(epsilon)
        if not 0 < epsilon <= 1:
            raise ValueError("relative accuracy must be in (0,1]")
        excess = prod(1+max(edge[-1]) for edge in self.gaps)
        if excess <= 1+epsilon:
            return self.scale, self.scale*excess
        lo, hi = gas_partition_interval(self.gas, self.gas.host, epsilon)
        return self.scale*lo, self.scale*hi

    def _marked(self, component, rng):
        vertices = sorted(set.union(set(), *(self.touched[i] for i in component)))
        labels = {v: weighted_index(self.weights[v], rng) for v in vertices}
        for e in sorted(component):
            v, i, w, j, flip, excess = self.gaps[e]
            x, y = (labels[v] >> i) & 1, (labels[w] >> j) & 1
            if x != y ^ flip or not coin(excess[x]/RATE, rng):
                return None
        return labels

    def _thin(self, component, rng):
        return self._marked(component, rng) is not None

    def draw(self, rng=None):
        rng = SystemRandom() if rng is None else rng
        labels = {}
        if self.gas is not None:
            for component in self.gas.sample(self.gas.host, rng):
                decoded = self._marked(component, rng)
                while decoded is None:
                    decoded = self._marked(component, rng)
                labels.update(decoded)
        b = self.base_b
        for j, v in enumerate(self.free):
            label = labels[j] if j in labels else weighted_index(self.weights[j], rng)
            b ^= self.law.full_labels[v][8*(label//64)][0]

        matrices = [_restrict_column(m, self.private.get(i)) for i, m in enumerate(
            _private_matrices(self.law, b, "printed"))]
        suffix = [IDENTITY]*(self.law.length+1)
        for i in reversed(range(self.law.length)):
            suffix[i] = matrix_product(matrices[i], suffix[i+1])
        start = weighted_index((suffix[0][0], suffix[0][3]), rng)
        last = start
        h = start << (self.law.length-1)
        for i, matrix in enumerate(matrices[:-1]):
            last = weighted_index([matrix[2*last+y]*suffix[i+1][2*y+start] for y in (0, 1)], rng)
            h |= last << i
        return self.law.complete(b, h, rng)
