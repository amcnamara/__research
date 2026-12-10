"""Classical affine readouts of two phase tables with one first incidence per column."""
from collections import Counter
from fractions import Fraction
from functools import cache
from math import ceil

from estimating_fourier_agreement_from_paired_signed_star_queries import combine, heavy_cosets
from listing_two_phase_words_with_conditional_walsh_queries import ConditionalPhaseLists, list_scalar
from quantum_source_fingerprint import character, fwht
from forward_projected_words_after_two_sat_phase_tables import image


class ForwardPartnerReader:
    """Bounded first incidence, with certified permutation partners at incidence one."""

    def __init__(self, width, first_bit, second_bit, *, incidence=1):
        if not isinstance(incidence, int) or incidence < 1:
            raise ValueError('a positive first-column incidence is required')
        self.width = width
        self.incidence = incidence
        self.omitted = frozenset()
        self.tables = ConditionalPhaseLists(width, first_bit, second_bit)
        self.reads = Counter()
        self.first_row = cache(self._first_row)
        self.small_product = cache(self._small_product)

    def _first_row(self, y):
        phase = self.tables.sign(True, y, 0)
        slope = sum((self.tables.sign(True, y, 1 << j) != phase) << j for j in range(self.width))
        self.reads['first slopes constructed'] += 1
        return slope, phase

    def find_partner(self, y, target, product, threshold, failure, rng):
        """Proposed displacements are certified by the first table before use."""
        for name, base in [('origin', 0), ('random base', rng.getrandbits(self.width))]:
            phase = product(base)
            candidate = sum((product(base ^ (1 << j)) != phase) << j for j in range(self.width))
            self.reads[name + ' proposals'] += 1
            if self.first_row(y ^ candidate)[0] == target:
                self.reads[name + ' partners'] += 1
                return y ^ candidate
        self.reads['Walsh product lists'] += 1
        hits = list_scalar(self.width, lambda v, _: product(v), threshold, failure, rng, exact=True)
        for displacement in hits:
            if self.first_row(y ^ displacement)[0] == target:
                self.reads['listed partners'] += 1
                return y ^ displacement
        self.reads['unmatched product lists'] += 1
        return None

    def sample_character(self, first_shift, second_shift, threshold, failure, rng, inverse=None):
        if self.incidence != 1:
            if inverse is not None:
                raise ValueError('a permutation inverse applies only to incidence one')
            return self.bounded_sample(first_shift, second_shift, threshold, failure, rng)
        y = rng.getrandbits(self.width)
        return self.sample_row_character(y, first_shift, second_shift, threshold, failure, rng, inverse)

    def sample_row_character(self, y, first_shift, second_shift, threshold, failure, rng, inverse=None):
        u, phase = self.first_row(y)
        if not phase:
            return 0
        target = u ^ first_shift
        def product(v):
            return self.tables.sign(False,u,v) * self.tables.sign(False,target,v ^ second_shift)
        if not first_shift:
            partner = y
        elif inverse is None:
            partner = self.find_partner(y, target, product, threshold, failure, rng)
            if partner is None:
                return 0
        else:
            partner = inverse(target)
            self.reads['supplied inverse calls'] += 1
            if self.first_row(partner)[0] != target:
                raise ValueError('the supplied inverse disagrees with the forward slope')
        _, other_phase = self.first_row(partner)
        v = rng.getrandbits(self.width)
        return phase * other_phase * character(second_shift, partner) * character(y ^ partner,v) * product(v)

    def bounded_sample(self, w, t, threshold, failure, rng):
        """One signed term from the two forward Walsh lists, with its sampling weight."""
        cut = threshold / (2 * self.incidence**2)
        local_failure = failure / (2 * self.incidence)
        y = rng.getrandbits(self.width)
        first = lambda x: self.tables.sign(True,y,x)
        if self.width <= 9:
            columns = [u for u,g in self.tables.full_row(True,y).items() if abs(g) >= cut]
        else:
            columns = list_scalar(self.width, lambda x, _: first(x), cut, local_failure, rng, exact=True)
        if self.omitted:
            columns = [u for u in columns if u not in self.omitted and (u ^ w) not in self.omitted]
        if not columns:
            return 0
        u = rng.choice(columns)
        def product(v):
            return self.tables.sign(False,u,v) * self.tables.sign(False,u ^ w,v ^ t)
        if self.width <= 9:
            moves = [d for d,c in self.small_product(u,w,t).items() if abs(c) >= cut]
        else:
            moves = list_scalar(self.width, lambda v, _: product(v), cut, local_failure, rng, exact=True)
        if not moves:
            return 0
        d = rng.choice(moves)
        other = y ^ d
        x, xp, v = (rng.getrandbits(self.width) for _ in range(3))
        first_value = first(x) * character(u,x)
        other_value = self.tables.sign(True,other,xp) * character(u ^ w,xp)
        return len(columns) * len(moves) * first_value * other_value * product(v) * character(d,v) * character(t,other)

    def _small_product(self, u, w, t):
        n = 1 << self.width
        spectrum = fwht(self.tables.sign(False,u,v) * self.tables.sign(False,u^w,v^t) for v in range(n))
        self.reads['finite product rows'] += 1
        return {d: Fraction(s,n) for d,s in enumerate(spectrum) if s}

    def bounded_prefixes(self, rows, offset, rho, failure, bound, rng):
        cap = ceil(2/rho)
        log_bound = ceil(4 * max(1,len(rows)) * cap / failure).bit_length()
        trials = ceil(128 * log_bound * bound**2 / rho**2)
        packed = [(w << self.width) | t for w,t in rows]
        mask = (1 << self.width) - 1
        prefixes = [0]
        for j in range(len(rows)):
            children = prefixes + [z | (1 << j) for z in prefixes]
            scores = dict.fromkeys(children, 0)
            for _ in range(trials):
                coins = rng.getrandbits(j+1)
                k = combine(packed, coins)
                value = self.bounded_sample(k >> self.width,k & mask,float(rho/32),float(rho/32),rng)
                for z in children:
                    scores[z] += character(z, coins) * value
            self.reads['bounded-incidence samples'] += trials
            prefixes = [z for z in children if 4*scores[z]*rho.denominator >= 3*trials*rho.numerator]
            if not prefixes or len(prefixes) > cap:
                return set()
        return {z ^ offset for z in prefixes}

    def small_exact_labels(self, rows, offset, rho):
        n = 1 << self.width
        intermediate = fwht(self.tables.sign(True,y,x) for x in range(n) for y in range(n))
        gated = (0 if i//n in self.omitted else value * self.tables.sign(False,i//n,i%n)
                 for i,value in enumerate(intermediate))
        sums = Counter()
        first_rows = [w for w,_ in rows]
        second_rows = [t for _,t in rows]
        for i, numerator in enumerate(fwht(gated)):
            if numerator:
                label = image(i//n,first_rows) ^ image(i%n,second_rows) ^ offset
                sums[label] += numerator**2
        self.reads['finite full-gate entries'] += n*n
        return {z for z, value in sums.items() if value >= rho * n**6}

    def joint_labels(self, rows, offset, rho, rng, *, failure=Fraction(1,32), inverse=None):
        """List heavy values of the bitwise affine map with (first, second) row masks."""
        rows = tuple(rows)
        rho, failure = Fraction(rho), Fraction(failure)
        n = 1 << self.width
        if not (0 < rho <= 1 and 0 < failure < 1 and 0 <= offset < 1 << len(rows)):
            raise ValueError('invalid output, mass threshold or failure probability')
        if any(not (0 <= w < n and 0 <= t < n) for w, t in rows):
            raise ValueError('the affine row exceeds the address space')
        if self.incidence > 1:
            if inverse is not None:
                raise ValueError('a permutation inverse applies only to incidence one')
            cut = rho / (64 * self.incidence**2)
            bound = ceil(4 / cut**2)**2
            if n*n <= min(1 << 18, bound):
                return self.small_exact_labels(rows, offset, rho)
            return self.bounded_prefixes(rows, offset, rho, failure, bound, rng)
        if failure < Fraction(1, 1 << 128):
            # Independent constant-confidence runs avoid underflow in the
            # existing floating-point prefix interface. A majority is wrong
            # only if half the runs fail; this costs at most 2^{-rounds}.
            rounds = (failure.denominator.bit_length() - failure.numerator.bit_length() + 2) | 1
            seen = Counter()
            for _ in range(rounds):
                seen.update(self.joint_labels(rows, offset, rho, rng, failure=Fraction(1,16), inverse=inverse))
            return {z for z, count in seen.items() if 2 * count > rounds}
        packed = [(w << self.width) | t for w, t in rows]
        def response(k, random):
            self.reads['character samples'] += 1
            return self.sample_character(k >> self.width, k & (n-1), float(rho/32),
                                         float(rho/32), random, inverse)
        # The existing prefix test has 32 log(A/failure)/rho^2 samples. Four
        # times that logarithm yields rho/8 sampling slack alongside partner bias.
        a = 4 * max(1,len(rows)) * ceil(2/rho)
        confidence = float(failure**4 / a**3)
        return {z ^ offset for z in heavy_cosets(packed, float(rho), confidence, response, rng)}

    def conditional_labels(self, second_rows, second_offset, first_report, rho, rng,
                           *, failure=Fraction(1,32), inverse=None):
        """Let the observed second value choose the affine readout of the first register."""
        second_rows = tuple(second_rows)
        base = [(0,t) for t in second_rows]
        high = self.joint_labels(base, second_offset, rho, rng, failure=failure/2, inverse=inverse)
        mask = (1 << len(base)) - 1
        answers = set()
        for c in sorted(high):
            rows, offset = first_report(c)
            rows = tuple(rows)
            if not 0 <= offset < 1 << len(rows):
                raise ValueError('the conditional first offset exceeds its readout')
            combined = self.joint_labels(base + [(w,0) for w in rows], second_offset | (offset << len(base)),
                                         rho, rng, failure=failure/(2*len(high)), inverse=inverse)
            answers.update((z >> len(base), c) for z in combined if (z & mask) == c)
        return answers
