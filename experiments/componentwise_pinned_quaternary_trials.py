"""Exact componentwise uniform tree trials for closed additions with pinned register digits."""

from fractions import Fraction
from math import ceil
from random import SystemRandom
from types import MappingProxyType

from reducing_all_closed_quaternary_additions import AllClosedQuaternaryLaw


class _ComponentTrials:
    def __init__(self, vertices, pivots, shifts, ends, edges):
        self.vertices = tuple(vertices)
        self.root = vertices[0]
        self.shifts = {v: shifts[v] for v in vertices}
        self.chords = tuple(sorted(edges - set(pivots.values())))
        self.chord_ends = [ends[e] for e in self.chords]
        self.tree = []
        for v in reversed(vertices[1:]):
            edge = pivots[v]
            u, left, w, right = ends[edge]
            if v == u:
                parent, own, other = w, left, right
            else:
                parent, own, other = u, right, left
            inverse = tuple(own.index(j) for j in range(4))
            self.tree.append((v, parent, edge, inverse, other))

    def tree_trial(self, digits, *, shifts=None, free_root=False):
        """Solve up to the root, which may be a free exterior vertex of an open piece."""
        result = dict(zip(self.chords, digits, strict=True))
        residual = dict(self.shifts if shifts is None else shifts)
        if shifts is not None and residual.keys() != self.shifts.keys():
            raise ValueError("replacement shifts must cover precisely the component's vertices")
        for (edge, x), (u, left, v, right) in zip(result.items(), self.chord_ends, strict=True):
            if type(x) is not int or x not in range(4):
                raise ValueError("chord seeds use digits from zero through three")
            residual[u] += left[x]
            residual[v] += right[x]
        for v, parent, edge, inverse, other in self.tree:
            x = inverse[-residual[v] % 4]
            result[edge] = x
            residual[parent] += other[x]
        return result if free_root or residual[self.root] % 4 == 0 else None

    def random_trial(self, rng):
        return self.tree_trial(rng.randrange(4) for _ in self.chords)


class PinnedQuaternaryTrials:
    """Compile a whole-register restriction of a recognized closed signed source.

    Each component has its own independent chord experiment. A draw keeps a
    successful component assignment, then fills the original unique helpers
    and samples all declared padding bits.
    """

    def __init__(self, source: AllClosedQuaternaryLaw, pins=None):
        self.source = source
        self.pins = MappingProxyType({} if pins is None else dict(pins))
        if any(type(e) is not int or e not in source.ends or type(x) is not int or x not in range(4)
               for e, x in self.pins.items()):
            raise ValueError("pins must give whole digits of received registers")
        self.nonempty = source.feasible(self.pins) if self.pins else source.nonempty
        adjacent = [[] for _ in range(source.law.n)]
        shifts = [0]*source.law.n
        for edge, (u, left, v, right) in source.ends.items():
            if edge in self.pins:
                x = self.pins[edge]
                shifts[u] += left[x]
                shifts[v] += right[x]
            else:
                adjacent[u].append((v, edge))
                adjacent[v].append((u, edge))

        visited = set()
        components = []
        for root in range(source.law.n):
            if root in visited:
                continue
            visited.add(root)
            vertices = [root]
            pivots = {}
            edges = set()
            for v in vertices:
                for w, edge in adjacent[v]:
                    edges.add(edge)
                    if w not in visited:
                        visited.add(w)
                        vertices.append(w)
                        pivots[w] = edge
            components.append(_ComponentTrials(vertices, pivots, shifts, source.ends, edges))
        self.components = tuple(components)
        self._cyclic = tuple(c for c in self.components if c.chords)
        self._seed_count = 1 << (2*sum(len(c.chords) for c in components) + len(source.law.padding))

    def draw(self, rng=None):
        if not self.nonempty:
            raise ValueError("no named witness is compatible with the pinned register digits")
        rng = SystemRandom() if rng is None else rng
        values = self.pins.copy()
        for component in self.components:
            received = component.random_trial(rng)
            while received is None:
                received = component.random_trial(rng)
            values.update(received)
        law = self.source.law
        return law.named_word(values, rng.getrandbits(len(law.padding)))

    def _count_sample(self, hits_needed, rng):
        """One unbiased product estimate, including the original independent padding."""
        result = Fraction(self._seed_count)
        for component in self._cyclic:
            hits = trials = 0
            while hits < hits_needed:
                trials += 1
                hits += component.random_trial(rng) is not None
            result *= Fraction(hits_needed-1, trials-1)
        return result

    def relative_named_count(self, epsilon, confidence_bits, *, rng=None):
        """Estimate the conditioned named count within relative epsilon at failure ≤2^-bits."""
        epsilon = Fraction(epsilon)
        if not 0 < epsilon < 1 or type(confidence_bits) is not int or confidence_bits < 1:
            raise ValueError("expected a relative error in (0,1) and positive confidence bits")
        if not self.nonempty:
            return Fraction(0)
        if not self._cyclic:
            return Fraction(self._seed_count)
        rng = SystemRandom() if rng is None else rng
        hits_needed = 2 + ceil(8*len(self._cyclic)/epsilon**2)
        batches = [self._count_sample(hits_needed, rng) for _ in range(8*confidence_bits+1)]
        return sorted(batches)[len(batches)//2]
