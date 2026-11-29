"""Exact interrogation of printed tag signs and optimal guide correction after a classical check."""

from fractions import Fraction
from math import comb

from one_hidden_witness_and_latin_source_operations import OutlierCorrection, outlier_word, read_tag_literal


class TagInterrogation:
    def __init__(self, cells, reads):
        if cells < 1 or not 0 <= reads <= cells:
            raise ValueError("expected a positive tag length and a hard indexed-query cap")
        self.cells = cells
        self.reads = reads
        self.suffix = [[1]*(reads+1)]
        for _ in range(cells):
            old = self.suffix[-1]
            self.suffix.append([1]+[old[j]+old[j-1] for j in range(1, reads+1)])
        self.volume = self.suffix[cells][reads]
        self.hit = Fraction(self.volume, 1 << cells)

    def unrank_mask(self, rank):
        if not 0 <= rank < self.volume:
            raise ValueError("frequency rank outside the Hamming ball")
        mask, remaining = 0, self.reads
        for bit in reversed(range(self.cells)):
            zero_count = self.suffix[bit][remaining]
            if rank >= zero_count:
                rank -= zero_count
                remaining -= 1
                mask |= 1 << bit
        return mask

    def masked_query_slots(self, mask):
        if not 0 <= mask < 1 << self.cells or mask.bit_count() > self.reads:
            raise ValueError("expected a mask of allowed frequency weight")
        indices = [i for i in range(self.cells) if mask >> i & 1]
        return tuple(indices+[-1]*(self.reads-len(indices)))

    def amplitudes(self, oracle):
        """State-vector reference. Each oracle phase call acts on all frequency labels."""
        size = 1 << self.cells
        state = [0]*size
        schedules = {}
        for rank in range(self.volume):
            mask = self.unrank_mask(rank)
            schedules[mask] = self.masked_query_slots(mask)
            state[mask] = 1
        for slot in range(self.reads):
            oracle.phase_layer(state, {mask: schedule[slot] for mask, schedule in schedules.items()})
        for i in range(self.cells):
            stride = 1 << i
            for offset in range(0, size, stride*2):
                for a in range(offset, offset+stride):
                    v, w = state[a], state[a+stride]
                    state[a], state[a+stride] = v+w, v-w
        return state

    def measure(self, oracle, rng):
        mass = self.volume << self.cells
        rank = rng.randrange(mass)
        for tag, value in enumerate(self.amplitudes(oracle)):
            if rank < value*value:
                return tag
            rank -= value*value
        raise AssertionError("the Walsh amplitudes have incorrect total mass")

    def kernel(self, distance):
        """Numerator of the Walsh projector entry at a given Hamming distance."""
        if not 0 <= distance <= self.cells:
            raise ValueError("distance outside the tag cube")
        if distance == 0:
            return self.volume
        first = max(0, self.reads-(self.cells-distance))
        last = min(self.reads, distance-1)
        return sum((-1)**j*comb(distance-1, j)*comb(self.cells-distance, self.reads-j)
                   for j in range(first, last+1))

    def posterior_cap(self, rejected_distance=None):
        if rejected_distance is None or self.hit == 1:
            return self.hit
        if rejected_distance < 1:
            raise ValueError("the reported tag must differ from the rejected tag")
        off = Fraction(self.kernel(rejected_distance), 1 << self.cells)
        return self.hit+off*off/(1-self.hit)


class PrintedTagOracle:
    """Classical reference for the addressed basis reads and coherent XOR-oracle phases."""

    def __init__(self, rows, base_rows, base_sites):
        self.rows, self.base_rows, self.base_sites = rows, base_rows, base_sites
        self.calls = 0

    def read(self, index):
        self.calls += 1
        return read_tag_literal(self.rows, self.base_rows, self.base_sites, index)

    def phase_layer(self, state, addresses):
        self.calls += 1
        signs = {i: read_tag_literal(self.rows, self.base_rows, self.base_sites, i)
                 for i in set(addresses.values()) if i >= 0}
        for mask, i in addresses.items():
            if i >= 0 and signs[i]:
                state[mask] = -state[mask]


class CoherentOutlierCorrection(OutlierCorrection):
    """Reuse the exact stopped-guide correction with its quantum identification probability."""

    def __init__(self, base_sites, cells, witness_count, reads, checks=1, infer=False):
        if checks not in (0, 1):
            raise ValueError("expected zero or one classical tag checks")
        super().__init__(base_sites, cells, witness_count, reads, checks)
        self.checks, self.infer = checks, infer
        self.circuit = TagInterrogation(cells, reads)
        self.coverage = self.circuit.hit if checks else Fraction(0)
        if infer and reads+checks >= cells:
            self.coverage = Fraction(1)

    def inspect(self, oracle, point_test, rng):
        if self.infer and self.reads+self.checks >= self.cells:
            answer = sum(oracle.read(i) << i for i in range(self.reads))
            value = outlier_word(self.base_sites, self.cells, answer)
            if self.reads == self.cells or point_test(value):
                return value
            return outlier_word(self.base_sites, self.cells, answer | (1 << self.reads))
        if not self.checks:
            return None
        guess = self.circuit.measure(oracle, rng)
        value = outlier_word(self.base_sites, self.cells, guess)
        return value if point_test(value) else None
