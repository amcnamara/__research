"""Exact uniform affine witnesses from a guide's point scores and independent draws."""

from fractions import Fraction as F
from itertools import combinations
from random import SystemRandom

from completing_balanced_physical_witnesses import balanced_full_sampler
from exact_padded_old_transfer import odds_coin
from known_parent_xor_gas import scaled_coin
from passive_packet_perfect_sample import coin
from signed_pair_summaries_on_affine_sat import clauses_for


class ScoredLatinUniform:
    """Correct a scored guide on a Latin square with supplied product and left division."""

    def __init__(self, size, combine, left_divide, guide_draw, score, *, moment_bound=None, tv_bound=None):
        if type(size) is not int or size < 1:
            raise ValueError("the witness count must be a positive integer")
        if moment_bound is not None and tv_bound is not None:
            raise ValueError("specify one certificate for the guide")
        if tv_bound is not None:
            variation = F(tv_bound)
            if not 0 <= variation < F(1, 2):
                raise ValueError("the certified total variation must be below one half")
            cap_rate = F(1)
            retained = 1-variation
        else:
            bound = F(101, 100) if moment_bound is None else F(moment_bound)
            if bound < 1:
                raise ValueError("a reverse-moment upper bound must be at least one")
            cap_rate = F(1) if bound <= F(10, 9) else F(2, 3)/bound
            retained = F(5, 6)
        self.combine = combine
        self.left_divide = left_divide
        self.guide_draw = guide_draw
        self.score = score
        self.cap = cap_rate/size
        self.coin_floor = 2-1/retained
        self.acceptance_scale = F(1, 2) if self.coin_floor >= F(4, 5) else self.coin_floor/2

    def probability(self, word):
        value = F(self.score(word))
        if not 0 <= value <= 1:
            raise ValueError("a point score must be a normalized probability")
        return value

    def capped_draw(self, rng):
        while True:
            word = self.guide_draw(rng)
            value = self.probability(word)
            if value == 0:
                raise ValueError("the guide drew a word with zero point probability")
            if value <= self.cap or coin(self.cap/value, rng):
                return word

    def missing_coin(self, candidate, rng):
        other = self.capped_draw(rng)
        translated = self.left_divide(other, candidate)
        value = self.probability(translated)
        return value < self.cap and coin(1-value/self.cap, rng)

    def accept(self, candidate, rng):
        def missing():
            return self.missing_coin(candidate, rng)

        if self.coin_floor >= F(4, 5):
            return rng.randrange(2) == 0 or odds_coin(missing, rng)
        beta = self.acceptance_scale
        gain = 1/(1-beta)
        slack = (self.coin_floor-beta)/(1-beta)
        while not coin(beta, rng):
            if not scaled_coin(gain, missing, slack, rng):
                return False
        return True

    def draw(self, rng=None):
        rng = SystemRandom() if rng is None else rng
        while True:
            first = self.capped_draw(rng)
            second = self.capped_draw(rng)
            candidate = self.combine(first, second)
            if self.accept(candidate, rng):
                return candidate


class ScoredAffineUniform(ScoredLatinUniform):
    """Use a known reverse-moment or total-variation bound on a named binary affine set."""

    def __init__(self, size, origin, guide_draw, score, *, moment_bound=None, tv_bound=None):
        if type(size) is not int or size < 1 or size & (size-1):
            raise ValueError("the witness count must be a positive power of two")
        if type(origin) is not int or origin < 0:
            raise ValueError("the affine origin must be a named Boolean word")
        self.origin = origin

        def add(x, y):
            return origin ^ x ^ y

        super().__init__(size, add, add, guide_draw, score, moment_bound=moment_bound, tv_bound=tv_bound)


def full_sampler_from_scored_guide(sites, clauses, retained, size, origin, guide_draw, score,
                                   *, moment_bound=None, tv_bound=None, tolerance=None):
    """Prepare the full balanced race directly from the named source's scored witness guide."""
    uniformizer = ScoredAffineUniform(size, origin, guide_draw, score,
                                      moment_bound=moment_bound, tv_bound=tv_bound)
    return balanced_full_sampler(sites, clauses, retained, uniformizer.draw, tolerance=tolerance)


def tagged_coset_source(sites, clauses, cells, switches):
    """Extend a connected affine source by one degree of freedom in one of 2**cells cosets."""
    if sites < 1 or cells < 3 or not 0 <= switches < 1 << cells:
        raise ValueError("expected a nonempty base and at least three binary switch cells")
    active = []
    anchors = []
    scopes = []
    for i in range(cells):
        first, second, anchor, third, fourth = range(sites+5*i+1, sites+5*i+6)
        if switches >> i & 1:
            first, second = second, first
        active.append(first)
        anchors.append(anchor)
        scopes.extend(combinations((second, anchor, third, fourth), 3))
    for i, site in enumerate(active):
        scopes.append((site, active[(i+1) % cells], anchors[i]))
    bridge = sites+5*cells+1
    scopes.append((1, active[0], bridge))
    return bridge, tuple(clauses) + tuple(clauses_for(scopes, 0))
