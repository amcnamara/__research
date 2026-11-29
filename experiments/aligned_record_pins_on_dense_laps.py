"""Exact printed draws and relative partitions with aligned geometric records on the cold laps."""

from fractions import Fraction as F
from functools import cached_property
from itertools import product
from random import SystemRandom
from types import SimpleNamespace

from dense_lap_partition_count import (
    _accuracy, _unsigned, gas_partition_interval, seam_average, seam_chart_interval,
)
from four_phase_native_triangle_laps import LABEL_RATE, SUPPORT_RATE, PhaseGas
from four_phase_threshold_counts import _pins, _private_matrices, _trace
from known_parent_xor_gas import WeightedGas, chart_selector
from passive_packet_perfect_sample import coin, weighted_index
from pinned_dense_lap_counts import pinned_partition_interval


BOOSTED_RATE = 2*SUPPORT_RATE
BOOSTED_WIDTH = (sum(36**(s-1)*62**s for s in range(1, 19))*F(1, 1 << 256)
                 + BOOSTED_RATE*(36*BOOSTED_RATE)**18/(1-36*BOOSTED_RATE))


class AlignedRecordGas(PhaseGas):
    """Keep only prescribed nonbaseline records and boost rival occupations on the pins."""

    def __init__(self, law, phase, evidence):
        super().__init__(law, phase)
        self.pinned = frozenset(evidence)
        self.rival = any(p != phase for p in evidence.values())
        self.options = tuple(tuple(a for a in options if v not in self.pinned or a//8 == evidence[v])
                             for v, options in enumerate(self.options))
        if self.rival:
            self.label_rate = 2*LABEL_RATE
            self.vacancy_width = BOOSTED_WIDTH
            WeightedGas.__init__(self, law.ports, [BOOSTED_RATE]*law.n,
                                 self.component_mass, self.thin_labels)

    def decoration_weight(self, sites, labels):
        weight = super().decoration_weight(sites, labels)
        if self.rival:
            weight *= 1 << sum(v in self.pinned for v in sites)
        return weight


class RecordEvidenceLaps:
    """Geometry enumeration and private transfer for arbitrary printed record pins."""

    def __init__(self, law, records):
        _unsigned(law)
        self.law = law
        self.records = _pins(records, law.n, 4)
        self.k = len(self.records)
        self.slot_mask = sum(1 << i for v in self.records for i in law.positions[v])
        self.pinned_z = sum(law.full_labels[v][8*p][0] for v, p in self.records.items())

    def matches(self, b):
        return not ((b ^ self.law.alternating ^ self.pinned_z) & self.slot_mask)

    def _geometry_weights(self):
        law = self.law
        free = [v for v in range(law.n) if v not in self.records]
        for choices in product(range(4), repeat=len(free)):
            z = self.pinned_z | sum(law.full_labels[v][8*p][0] for v, p in zip(free, choices))
            b = law.alternating ^ z
            matrices = _private_matrices(law, b, "printed")
            yield b, _trace(matrices, 0, law.length, 0, 0)

    def direct_partition(self):
        return self.law.unit*F(sum(w for _, w in self._geometry_weights()), self.law.integer_scale)

    def _direct_sampler(self):
        law = self.law
        geometries, weights = zip(*self._geometry_weights())

        def draw(rng):
            index = weighted_index(weights, rng)
            b = geometries[index]
            matrices = _private_matrices(law, b, "printed")
            rank = rng.randrange(weights[index])
            h = 0
            for i in range(law.length):
                zero = _trace(matrices, 0, law.length, (1 << (i+1))-1, h)
                if rank >= zero:
                    rank -= zero
                    h |= 1 << i
            return b, h

        return draw


class AlignedRecordLaps(RecordEvidenceLaps):
    def __init__(self, law, records):
        super().__init__(law, records)
        values = set(self.records.values())
        if len(values) != 1:
            raise ValueError("supply at least one geometric record, all with the same even phase")
        self.phase = values.pop()

    def prepare_retained_sampler(self):
        """Return a sampler of all geometric and private bits in the actual printed model."""
        law = self.law
        if 4**(law.n-self.k) <= max(64, law.n**2):
            return self._direct_sampler()
        return self.prepare_chart_sampler()

    def prepare_chart_sampler(self):
        law = self.law
        charts = [AlignedRecordGas(law, p, self.records) for p in range(4)]
        rival_prefactor = F(1, 1 << self.k)
        prefactors = [rival_prefactor if g.rival else F(1) for g in charts]
        envelope = law.residual_envelope
        choose = chart_selector([*charts, SimpleNamespace(host=frozenset())], [*prefactors, envelope])
        ranks = law.integer_scale*envelope
        assert ranks.denominator == 1

        def draw(rng):
            while True:
                branch = choose(rng)
                if branch == 4:
                    pair = law.residual_at(rng.randrange(ranks.numerator))
                else:
                    pair = charts[branch].majority_pair(rng)
                if pair is None or not self.matches(pair[0]):
                    continue
                b, h = pair
                for j in range(3):
                    h ^= rng.randrange(2) << (j*law.n)
                if coin(law.weight(b, h, "printed")/law.weight(b, h, "open"), rng):
                    return b, h

        return draw

    def prepare_sampler(self):
        retained = self.prepare_retained_sampler()

        def draw(rng=None):
            rng = SystemRandom() if rng is None else rng
            return self.law.complete(*retained(rng), rng)

        return draw

    @cached_property
    def rival_envelope(self):
        n, k = self.law.n, self.k
        if 2*k >= n:
            return F(0)
        bound = (8*LABEL_RATE)**k*(1+SUPPORT_RATE)**(n-k)
        if n <= (k << 77):
            bound = min(bound, F(1, 1 << (k//16)))
        return 3*bound

    def partition_interval(self, epsilon):
        """Deterministic relative bounds on absolute native mass, including all three joins."""
        law, n = self.law, self.law.n
        epsilon = _accuracy(epsilon)
        if 4**(n-self.k) <= max(64, n*n):
            exact = self.direct_partition()
            return exact, exact
        if n > (self.k << 77):
            return pinned_partition_interval(law, epsilon, self.records)
        surplus = (1 << n)*SUPPORT_RATE**(n//2)
        missed = self.rival_envelope+law.residual_envelope
        floor = seam_average(law, [8*self.phase]*n)
        if 16*(surplus+missed) > epsilon*floor:
            exact = self.direct_partition()
            return exact, exact
        gas = AlignedRecordGas(law, self.phase, self.records)
        width = epsilon/16
        partition = gas_partition_interval(gas, gas.host, width)
        cutoff = 0
        while True:
            a, b = seam_chart_interval(gas, cutoff, width, gas_interval=partition)
            lo, hi = max(floor, a-surplus), b+missed
            if hi <= (1+epsilon)*lo:
                return 8*law.unit*lo, 8*law.unit*hi
            if cutoff >= n//2:
                raise ArithmeticError("the complete join sum missed its promised error bound")
            cutoff = min(n//2, max(1, 2*cutoff))

    def atom_interval(self, word, epsilon):
        """Relative score of a complete named Boolean assignment under the conditioned printer."""
        literal = self.law.literal
        names = {abs(v) for row in literal.clauses for v in row}
        if set(word) != names or any(bit not in (0, 1) for bit in word.values()):
            raise ValueError("expected one Boolean value for every printed variable")
        b = 0
        for i, transfer in enumerate(literal.transfers):
            u, v = transfer.packet.edge
            b |= (word[u] ^ word[v]) << i
        if not self.matches(b):
            return F(0), F(0)
        energy = sum(not any(word[abs(lit)] ^ (lit < 0) for lit in row) for row in literal.clauses)
        lo, hi = self.partition_interval(epsilon)
        return self.law.t**energy/hi, self.law.t**energy/lo
