"""Exact raw-degree mixture and native atom scores on the positive sliding-triple cycle."""

from collections import defaultdict
from fractions import Fraction
from functools import cache, cached_property
from math import comb, gcd, prod

from check_sat_loss_at_five_row_junctions import literal_masks, loss, print_native
from interference_under_a_left_syndrome_budget import krawtchouk
from parity_scores_at_five_row_junctions import COLD, thermal_table
from passive_packet_perfect_sample import weighted_index
from perfect_fano_winding import integer_weights
from winding_at_signed_five_row_junctions import complete_source_word


@cache
def ball_size(m, degree):
    return sum(comb(m, j) for j in range(min(m, degree)+1))


@cache
def center_kernel(m, degree, distance):
    """Sum of Walsh characters of allowed degree at a given distance from the pins."""
    if distance == 0:
        return ball_size(m, degree)
    if degree >= m:
        return 0
    # The partial sum is the degree coefficient after division by (1-z).
    return krawtchouk(m-1, degree, distance-1)


def subset_coefficients(heights):
    return tuple(sum((-1)**(j-k)*comb(j, k)*heights[k] for k in range(j+1))
                 for j in range(4))


class NativeSlidingCycle:
    """Complete and score a raw source law using the common positive-cycle printer."""

    def __init__(self, n, degree, decorated=False):
        if n < 3 or not 0 <= degree <= n:
            raise ValueError("expected at least three sites and a raw degree between zero and n")
        self.n, self.degree, self.decorated = n, degree, decorated
        self.heights = thermal_table(decorated)
        self.rows = tuple(tuple(1+(i+j) % n for j in range(3)) for i in range(n))

    def draw_native(self, rng):
        raw = self.draw_raw(rng)
        source = {i+1: (raw >> i) & 1 for i in range(self.n)}
        return complete_source_word(self.rows, self.decorated, COLD, source, rng)

    @cached_property
    def native_printer(self):
        _, last, blocks = print_native(self.rows, self.decorated)
        return last, literal_masks(row for block in blocks for row in block)

    def native_atom(self, word):
        last, masks = self.native_printer
        if set(word) != set(range(1, last+1)) or any(b not in (0, 1) for b in word.values()):
            raise ValueError("expected every named native spin exactly once")
        bits = sum(bit << (i-1) for i, bit in word.items())
        raw = bits & ((1 << self.n)-1)
        source_weight = prod(self.heights[sum(word[v] for v in row)] for row in self.rows)
        conditional = COLD**loss(masks, bits)/((1 << (self.n+1))*source_weight)
        return self.raw_atom(raw)*conditional


class ProjectedSubcubeCycle(NativeSlidingCycle):
    def __init__(self, n, degree, decorated=False):
        super().__init__(n, degree, decorated)
        coefficients = integer_weights(subset_coefficients(self.heights))
        if min(coefficients) <= 0:
            raise ValueError("the positive true-subset decomposition requires positive coefficients")
        common = gcd(*coefficients)
        self.coefficients = tuple(c//common for c in coefficients)

        # A state records pending marks on the current site and its successor.
        self.steps = []
        for pending in range(4):
            outgoing = defaultdict(int)
            for local in range(8):
                covered = pending | local
                outgoing[covered >> 1, covered & 1] += self.coefficients[local.bit_count()]
            self.steps.append(tuple((state, pinned, w) for (state, pinned), w in outgoing.items()))

        # Each free finalized site contributes its two possible source values.
        self.suffix = []
        for end in range(4):
            levels = [tuple(int(s == end) for s in range(4))]
            for _ in range(n):
                levels.append(tuple(sum((2-pinned)*w*levels[-1][v] for v, pinned, w in row)
                                    for row in self.steps))
            self.suffix.append(levels)
        self.seam_weights = [levels[n][end] for end, levels in enumerate(self.suffix)]
        self.partition = sum(self.seam_weights)

    def draw_pins(self, rng):
        """Draw the exact union of positive pins with its subcube multiplicity."""
        seam = weighted_index(self.seam_weights, rng)
        state, pins = seam, 0
        for i in range(self.n):
            row = self.steps[state]
            tail = self.suffix[seam][self.n-i-1]
            weights = [(2-pinned)*w*tail[v] for v, pinned, w in row]
            state, pinned, _ = row[weighted_index(weights, rng)]
            pins |= pinned << i
        return pins

    def draw_raw(self, rng):
        pins = self.draw_pins(rng)
        sites = [i for i in range(self.n) if (pins >> i) & 1]
        m = len(sites)
        weights = [comb(m, h)*center_kernel(m, self.degree, h)**2 for h in range(m+1)]
        distance = weighted_index(weights, rng)
        word = (rng.getrandbits(self.n) & ~pins) | pins
        for i in rng.sample(sites, distance):
            word ^= 1 << i
        return word

    def pin_histogram(self, word):
        """Unnormalized coefficient totals by number of pins and disagreements."""
        if word < 0 or word.bit_length() > self.n:
            raise ValueError("word outside the cycle")
        total = defaultdict(int)
        for seam in range(4):
            table = {(seam, 0, 0): 1}
            for i in range(self.n):
                zero = 1-((word >> i) & 1)
                following = defaultdict(int)
                for (s, m, h), weight in table.items():
                    for v, pinned, w in self.steps[s]:
                        following[v, m+pinned, h+zero*pinned] += weight*w
                table = following
            for (s, m, h), weight in table.items():
                if s == seam:
                    total[m, h] += weight
        return dict(total)

    def raw_atom(self, word):
        terms = (Fraction(weight*center_kernel(m, self.degree, h)**2,
                          (1 << m)*ball_size(m, self.degree))
                 for (m, h), weight in self.pin_histogram(word).items())
        return sum(terms)/self.partition

    def finite_critical_fraction(self):
        """Half the expected density of pins in the exact subcube decomposition."""
        hist = self.pin_histogram((1 << self.n)-1)
        pin_sum = sum(m*(w << (self.n-m)) for (m, _), w in hist.items())
        return Fraction(pin_sum, 2*self.n*self.partition)
