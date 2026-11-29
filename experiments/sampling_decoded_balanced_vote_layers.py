"""Full five-row draws and deterministic count intervals on the decoded vote-layer promise."""

from collections import Counter
from fractions import Fraction as F
from math import gcd, lcm, prod
from random import Random, SystemRandom

from known_parent_xor_gas import WeightedGas, chart_factors, chart_selector
from parity_scores_at_five_row_junctions import COLD, thermal_table
from passive_packet_perfect_sample import coin
from recovering_signed_five_row_paths import recover_printed_junctions
from spectral_repair_on_unsubdivided_vote_layers import pair_kernel_candidates
from spectral_starts_on_switched_matching_sources import SignedPairStart
from winding_at_signed_five_row_junctions import complete_source_word


def nearest_centers(word, centers):
    distances = [(word ^ center).bit_count() for center in centers]
    least = min(distances)
    return tuple(g for g, distance in zip(centers, distances) if distance == least)


def integer_row_weights(decorated):
    values = tuple(2*h for h in thermal_table(decorated, COLD))
    corrected = (values[0]/COLD, *values[1:])
    if max(corrected) >= 8*min(corrected):
        raise ValueError("the native row exceeds the factor-eight bound")
    denominator = lcm(*(w.denominator for w in values))
    weights = tuple(w.numerator*(denominator//w.denominator) for w in values)
    common = gcd(*weights)
    return F(common, denominator), tuple(w//common for w in weights)


class DecodedVoteLaw:
    """Fast on the stated nearest-center loss promise; verify_gap exhausts the raw cube."""

    def __init__(self, clauses, decorated=False, *, verify_gap=False):
        self.clauses = tuple(tuple(row) for row in clauses)
        self.decorated = decorated
        self.coordinates = None
        model = SignedPairStart(self.clauses, Random(0))
        repair = model.repair
        self.names = repair.names
        self.size = len(self.names)
        self.side = len(model.shores[0])
        if any(len(group) != self.side for group in model.shores):
            raise ValueError("the three shores must have equal size")
        if any(a.bit_count() == b.bit_count() for a,b in repair.satisfied):
            raise ValueError("the decoded vote family requires strict votes")
        _, candidates = pair_kernel_candidates(model)
        witness = next((g for g in candidates if not repair.ordinary_loss(g)), None)
        if witness is None:
            raise ValueError("the oriented type kernels did not supply a perfect word")
        self.centers = tuple(sorted(witness ^ shift for shift in repair.shifts))
        if any((g^h).bit_count() != 2*self.side for g in self.centers for h in self.centers if g != h):
            raise ValueError("expected four equidistant even translates")
        self.degree = repair.degree
        if verify_gap:
            losses = {g: repair.ordinary_loss(g) for g in self.centers}
            for word in range(1 << self.size):
                loss = repair.ordinary_loss(word)
                if any(25*(loss-losses[g]) < self.degree*(word^g).bit_count()
                       for g in nearest_centers(word, self.centers)):
                    raise ValueError("the nearest-center loss bound failed")

        ports = [set() for _ in self.names]
        rows = Counter()
        for row in repair.rows:
            sites = {abs(lit)-1 for lit in row}
            for site in sites:
                ports[site].update(sites-{site})
            scope = sum(1 << i for i in sites)
            negative = sum(1 << (-lit-1) for lit in row if lit < 0)
            rows[scope, negative] += 1
        self.rows = tuple((s, a, m) for (s, a), m in rows.items())
        self.unit, self.weights = integer_row_weights(decorated)
        self.histograms = {g: self.histogram(g) for g in self.centers}
        self.common = tuple(map(min, zip(*self.histograms.values())))
        self.prefactors = [self.integer_mass(tuple(x-y for x,y in zip(self.histograms[g], self.common)))
                           for g in self.centers]
        denominator = 32*(2*self.degree+1)**2
        if (denominator-1).bit_length() > 7*self.degree:
            raise ValueError("the connected-set activity exceeds the proposal envelope")
        rate = F(1, denominator)
        self.gases = []
        for g in self.centers:
            def activity(component, center=g):
                mask = sum(1 << i for i in component)
                return self.activity(center, mask)

            def thin(component, rng, evaluate=activity):
                return coin(evaluate(component)/rate**len(component), rng)

            self.gases.append(WeightedGas(ports, [rate]*self.size, activity, thin))
        self.choose = None

    @classmethod
    def from_printed(cls, printed, *, verify_gap=False):
        clauses, decorated, coordinates = recover_printed_junctions(printed)
        law = cls(clauses, decorated, verify_gap=verify_gap)
        law.coordinates = coordinates
        return law

    def histogram(self, word):
        counts = [0]*4
        for scope, negative, multiplicity in self.rows:
            counts[((word ^ negative) & scope).bit_count()] += multiplicity
        return tuple(counts)

    def integer_mass(self, counts):
        return prod(w**k for w,k in zip(self.weights, counts))

    def activity(self, center, mask):
        for other in self.centers:
            difference = center ^ other
            if 2*(mask & difference).bit_count() > difference.bit_count():
                return F(0)
        updated = self.histogram(center ^ mask)
        delta = [x-y for x,y in zip(updated, self.histograms[center])]
        return F(self.integer_mass([max(0,k) for k in delta]),
                 self.integer_mass([max(0,-k) for k in delta]))

    def draw_sources(self, rng=None):
        rng = SystemRandom() if rng is None else rng
        if self.choose is None:
            self.choose = chart_selector(self.gases, self.prefactors)
        while True:
            index = self.choose(rng)
            gas = self.gases[index]
            center = self.centers[index]
            components = gas.sample(gas.host, rng)
            word = center ^ sum(1 << i for component in components for i in component)
            if center == nearest_centers(word, self.centers)[0]:
                return {name: (word >> i) & 1 for i,name in enumerate(self.names)}

    def sample_exact(self, rng=None):
        rng = SystemRandom() if rng is None else rng
        source = self.draw_sources(rng)
        word = complete_source_word(self.clauses, self.decorated, COLD, source, rng)
        if self.coordinates is None:
            return word
        return {abs(v): word[i] ^ (v < 0) for i,v in self.coordinates.items()}

    def partition_interval(self, epsilon):
        """Return rational lower and upper bounds on the absolute native partition."""
        epsilon = F(epsilon)
        if not 0 < epsilon <= 1:
            raise ValueError("expected relative width in (0,1]")
        overlap = F(1, 1 << ((7*self.degree-3)*self.side))
        scale = 2*self.unit**len(self.clauses)
        if epsilon < 4*overlap:
            exact = scale*sum(self.integer_mass(self.histogram(y)) for y in range(1 << self.size))
            return exact, exact
        low = high = 0
        width = epsilon/(8*self.size)
        for gas, prefactor in zip(self.gases, self.prefactors):
            lo = hi = prefactor
            for _, _, a, b in chart_factors(gas, width):
                lo *= a
                hi *= b
            low += lo
            high += hi
        scale *= self.integer_mass(self.common)
        return scale*low/(1+overlap), scale*high
