"""Integer-amplitude star lists for a hidden printed tag after coherent sign reads."""

from collections import defaultdict
from fractions import Fraction as F
from math import comb

from coherent_sign_reads_for_a_hidden_witness import TagInterrogation
from heralded_parity_queries import volume
from one_hidden_witness_and_latin_source_operations import OutlierCorrection, outlier_word
from passive_packet_perfect_sample import weighted_index


LEAVES = 15
STAR_MASK = (1 << LEAVES)-1


def frequency_amplitude(mask):
    return 16-2*(mask & STAR_MASK).bit_count()


class StarProjection:
    def __init__(self, cells, reads):
        if cells < LEAVES or not 0 <= reads <= cells:
            raise ValueError("the sixteen-tag star uses fifteen distinct signs and a valid read cap")
        self.cells, self.reads = cells, reads
        self.ball = volume(cells, reads)
        first = comb(cells-1, reads)
        second = first*(cells-1-2*reads)//(cells-1)
        self.center = self.ball + LEAVES*first
        self.leaf = self.ball + first + (LEAVES-1)*second
        self.norm = self.center+LEAVES*self.leaf
        self.hit = F(self.center**2+LEAVES*self.leaf**2, (1 << cells)*self.norm)
        self.preparation = F(self.norm, 256*self.ball)
        self.face_hit = F(volume(cells-4, reads), 1 << (cells-4))

    def kernels(self):
        """All cumulative Walsh kernels by distance using the exact three-term recurrence."""
        degree = self.cells-1
        result = [self.ball, comb(degree, self.reads)]
        for j in range(degree):
            numerator = (degree-2*self.reads)*result[-1]-j*result[-2]
            q, r = divmod(numerator, degree-j)
            assert r == 0
            result.append(q)
        return tuple(result)

    def orbit_amplitude(self, kernels, inside, outside):
        if not 0 <= inside <= LEAVES or not 0 <= outside <= self.cells-LEAVES:
            raise ValueError("error weights must lie in their two coordinate blocks")
        d = inside+outside
        total = kernels[d]
        if inside:
            total += inside*kernels[d-1]
        if inside < LEAVES:
            total += (LEAVES-inside)*kernels[d+1]
        return total


def floor_log2(rational):
    if rational <= 0:
        raise ValueError("a binary logarithm requires positive mass")
    x = F(rational)
    estimate = x.numerator.bit_length()-x.denominator.bit_length()
    return estimate-int(F(2)**estimate > x)


def rounded_dimension(projection):
    """Integer code dimension and the exact fractional-part test for the growing family."""
    inverse = 1/projection.face_hit
    d = floor_log2(inverse)
    mantissa = inverse/F(2)**d
    return d, mantissa**64 >= 2 and mantissa**16 <= 2


class SixteenStarChecks(OutlierCorrection):
    """Classical sparse simulation of the uniform finite-gate coherent circuit."""

    def __init__(self, base_sites, cells, witness_count, reads):
        super().__init__(base_sites, cells, witness_count, reads, 16)
        self.projection = StarProjection(cells, reads)
        self.circuit = TagInterrogation(cells, reads)
        self.coverage = self.projection.hit
        self.probes = 16
        self.identify = self.coverage == 1

    def signed_frequencies(self, oracle):
        """Integer frequency amplitudes with exactly b actual printed phase layers."""
        state, schedules = {}, {}
        for rank in range(self.circuit.volume):
            mask = self.circuit.unrank_mask(rank)
            amplitude = frequency_amplitude(mask)
            if amplitude:
                state[mask] = amplitude
                schedules[mask] = self.circuit.masked_query_slots(mask)
        for step in range(self.reads):
            oracle.phase_layer(state, {mask: slots[step] for mask, slots in schedules.items()})
        return state

    def measure(self, oracle, rng):
        """Measure the Walsh output bit by bit without allocating a full 2^k array."""
        state = self.signed_frequencies(oracle)
        measurement = 0
        for i in range(self.cells):
            zero, one = defaultdict(int), defaultdict(int)
            for mask, amplitude in state.items():
                rest = mask >> 1
                zero[rest] += amplitude
                one[rest] += -amplitude if mask & 1 else amplitude
            weights = [sum(x*x for x in row.values()) for row in (zero, one)]
            choice = weighted_index(weights, rng)
            measurement |= choice << i
            state = one if choice else zero
        return measurement

    def inspect(self, oracle, point_test, rng):
        center = self.measure(oracle, rng)
        first = rng.randrange(16)
        for j in range(16):
            offset = (first+j) % 16
            tag = center if offset == 0 else center ^ (1 << (offset-1))
            word = outlier_word(self.base_sites, self.cells, tag)
            if point_test(word):
                return word
        return None
