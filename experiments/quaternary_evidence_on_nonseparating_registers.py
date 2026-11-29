"""Sample named witnesses subject to joint digit evidence away from two chorded cycles."""

from fractions import Fraction
from math import ceil, prod
from random import SystemRandom

from componentwise_pinned_quaternary_trials import PinnedQuaternaryTrials
from two_theta_root_support import find_pair, theta_floor


class ProtectedQuaternaryEvidence:
    """Uniform tables constrain disjoint groups of registers in a recognized source."""

    def __init__(self, source, blocks, *, pair=None):
        self.source = source
        self.blocks = []
        self._allowed = []
        exposed = set()
        for register_ids, patterns in blocks:
            registers = tuple(register_ids)
            if (not registers or len(set(registers)) != len(registers)
                    or any(type(e) is not int or e not in source.ends for e in registers)
                    or exposed.intersection(registers)):
                raise ValueError("blocks must have distinct received registers and disjoint scopes")
            table = tuple(dict.fromkeys(tuple(pattern) for pattern in patterns))
            if any(len(row) != len(registers) or any(type(x) is not int or x not in range(4)
                                                      for x in row) for row in table):
                raise ValueError("each pattern must give one digit per register in its block")
            self.blocks.append((registers, table))
            self._allowed.append(frozenset(table))
            exposed.update(registers)
        self.blocks = tuple(self.blocks)
        compiled = PinnedQuaternaryTrials(source, dict.fromkeys(exposed, 0))
        if len(compiled.components) != 1:
            raise ValueError("removing the evidence registers must leave the packet graph connected")
        self._component, = compiled.components
        self.chords = self._component.chords
        matrices = dict(source.matrices)
        for e in exposed:
            u, _, v, _ = source.ends[e]
            del matrices[u, v]
        vertices = self._component.vertices
        pair = find_pair(vertices, matrices) if pair is None else pair
        if pair is None or theta_floor(vertices, matrices, pair) != Fraction(1, 8):
            raise ValueError("the remaining graph needs two disjoint chorded cycles with crossed chords")
        self.pattern_count = prod(len(table) for _, table in self.blocks)
        self.seed_count = self.pattern_count << (2*len(self.chords) + len(source.law.padding))

    def trial(self, choices, chords):
        """Try one table entry per block and one digit per residual chord."""
        values = {}
        shifts = dict.fromkeys(self._component.vertices, 0)
        for (registers, _), allowed, pattern in zip(self.blocks, self._allowed, choices, strict=True):
            pattern = tuple(pattern)
            if pattern not in allowed or any(type(x) is not int for x in pattern):
                raise ValueError("a supplied pattern is absent from its evidence table")
            for e, x in zip(registers, pattern):
                values[e] = x
                u, left, v, right = self.source.ends[e]
                shifts[u] += left[x]
                shifts[v] += right[x]
        completion = self._component.tree_trial(chords, shifts=shifts)
        return None if completion is None else values | completion

    def _random_trial(self, rng):
        choices = (rng.choice(table) for _, table in self.blocks)
        chords = (rng.randrange(4) for _ in self.chords)
        return self.trial(choices, chords)

    def draw(self, rng=None):
        if not self.pattern_count:
            raise ValueError("an empty evidence table excludes every named witness")
        rng = SystemRandom() if rng is None else rng
        while True:
            values = self._random_trial(rng)
            if values is not None:
                law = self.source.law
                return law.named_word(values, rng.getrandbits(len(law.padding)))

    def relative_named_count(self, epsilon, confidence_bits, *, rng=None):
        """Fixed-budget unbiased count, with relative error epsilon except with chance 2^-bits."""
        epsilon = Fraction(epsilon)
        if not 0 < epsilon < 1 or type(confidence_bits) is not int or confidence_bits < 1:
            raise ValueError("expected a relative error in (0,1) and positive confidence bits")
        if not self.pattern_count:
            return Fraction(0)
        rng = SystemRandom() if rng is None else rng
        attempts = ceil(24*(confidence_bits+1)/epsilon**2)
        hits = sum(self._random_trial(rng) is not None for _ in range(attempts))
        return Fraction(self.seed_count*hits, attempts)
