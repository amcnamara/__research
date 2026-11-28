"""Pointwise and exact draws from p^(2/3) on the orientations of an opposed matching."""

from fractions import Fraction as F
from functools import lru_cache
from math import ceil
from random import SystemRandom

from affine_physical_xor_path import local_interval
from disjoint_xor_parity_blocks import DisjointParityStage
from passive_packet_perfect_sample import coin
from physical_xor_parent_law import decode_gate_body
from tilting_small_orientation_bins import lower_root
from xor_output_parity_path import ParityPath, ParityStage


def ceiling_log2_ratio(value):
    """Smallest nonnegative l with 2^l >= value, for a positive rational."""
    return max(0, (ceil(value)-1).bit_length())


def horizon(free_count, precision_bits):
    if free_count < 0 or precision_bits < 0:
        raise ValueError("negative horizon parameter")
    return 0 if not free_count else 2*free_count*(2*free_count+precision_bits+(free_count-1).bit_length()+2)


def power_coin(input_coin, rng):
    """An exact x^(2/3) coin from independent x-coins, interleaving the random cap."""
    attempt = 1
    while not input_coin():
        if coin(F(2, 3*attempt), rng):
            return False
        attempt += 1
    return True


def powered_choice(one_coin, rng):
    while True:
        side = rng.randrange(2)
        if power_coin(lambda: one_coin() == side, rng):
            return side


def dyadic_weights(masses, tolerance):
    if not masses or min(masses) <= 0:
        raise ValueError("the physical orientation masses must be positive")
    common = max(masses)
    roots = [lower_root(F(value, common)**2, 3, tolerance) for value in masses]
    scale = max(v.denominator for v in roots)
    return [v.numerator*(scale//v.denominator) for v in roots]


def residual_cdf(masses, steps, rare_bits, output_bits, weight_conversion=dyadic_weights):
    """Enclose the residual CDF. Use weight_conversion=None for exact rational target weights."""
    count = len(masses)
    free = (count-1).bit_length()
    if count < 2 or count != 1 << free or min(steps, rare_bits, output_bits) < 0:
        raise ValueError("the residual needs a positive-dimensional Boolean cube and nonnegative precisions")
    errors = 1+steps*(count+6)
    precision = max(free, rare_bits+output_bits+2+(errors-1).bit_length())
    scale = 1 << precision
    if min(masses) <= 0:
        raise ValueError("the residual needs strictly positive masses")
    weights = masses if weight_conversion is None else weight_conversion(masses, F(1, scale))
    total_weight = sum(weights)
    pairs = []
    for site in range(free):
        mask = 1 << site
        for zero in range(count):
            if not zero & mask:
                one = zero | mask
                p = scale*weights[one]//(weights[zero]+weights[one])
                pairs.append((zero, one, p))
    mass = [scale//count]*count
    for _ in range(steps):
        next_mass = [0]*count
        for zero, one, probability_one in pairs:
            joint = mass[zero]+mass[one]
            next_mass[one] += joint*probability_one
            next_mass[zero] += joint*(scale-probability_one)
        mass = [entry//(free*scale) for entry in next_mass]
    target = endpoint = 0
    correction = 1 << rare_bits
    cumulative = []
    for w, probability in zip(weights, mass):
        target += w
        endpoint += probability
        cumulative.append(correction*F(target, total_weight)-(correction-1)*F(endpoint, scale))
    cumulative[-1] = F(1)
    return cumulative, F(errors*correction, scale)


def draw_residual(masses, steps, rare_bits, rng, weight_conversion=dyadic_weights):
    bits = (len(masses)-1).bit_length()+4
    position = rng.getrandbits(bits)
    while True:
        cumulative, error = residual_cdf(masses, steps, rare_bits, bits, weight_conversion)
        lower, upper = F(position, 1 << bits), F(position+1, 1 << bits)
        left = F(0)
        for i, threshold in enumerate(cumulative):
            right = threshold-error if i+1 < len(cumulative) else F(1)
            if left <= lower and upper <= right:
                return i
            left = threshold+error
        bits += 8
        position = (position << 8) | rng.getrandbits(8)


class TiltedLaw:
    """The physical adapter provides a clamped coin, a lower relative count and a rare exhaustive integer count."""
    def __init__(self, width, boolean_count, ordinary_one, score, exact_mass):
        if width < 1 or boolean_count < 0:
            raise ValueError("expected a nonempty orientation and a valid Boolean inventory")
        self.width = width
        self.rare_bits = boolean_count+2*width+10
        self.ordinary_one = ordinary_one
        self.score = score
        self.exact_mass = exact_mass

    def fiber(self, pins):
        pins = {} if pins is None else dict(pins)
        if any(i not in range(self.width) or v not in (0, 1) for i, v in pins.items()):
            raise ValueError("invalid orientation pin")
        fixed = sum(v << i for i, v in pins.items())
        free = tuple(i for i in range(self.width) if i not in pins)

        def lift(compact):
            return fixed | sum(((compact >> j) & 1) << site for j, site in enumerate(free))
        return free, lift

    def exact_update(self, word, site, rng):
        base = word & ~(1 << site)
        side = powered_choice(lambda: self.ordinary_one(base, site, rng), rng)
        return base | (side << site)

    def draw_exact(self, rng=None, pins=None):
        rng = SystemRandom() if rng is None else rng
        free, lift = self.fiber(pins)
        if not free:
            return lift(0)
        if len(free) == 1:
            return self.exact_update(lift(0), free[0], rng)
        if len(free) == 2:
            # Couple a full two-site sweep from every starting word. A constant first map
            # makes the sweep constant, with probability at least 2/9 on this law.
            images = list(range(4))
            while len(set(images)) != 1:
                first = [(self.exact_update(lift(v << 1), free[0], rng) >> free[0]) & 1 for v in (0, 1)]
                second = [(self.exact_update(lift(v), free[1], rng) >> free[1]) & 1 for v in (0, 1)]
                recent = images
                images = [recent[first[u >> 1] | (second[first[u >> 1]] << 1)] for u in range(4)]
            return lift(images[0])
        return self.corrected_draw(free, lift, rng)

    def corrected_draw(self, free, lift, rng):
        """The finite-horizon and rare-residual construction on a supplied nonempty fiber."""
        steps = horizon(len(free), self.rare_bits)
        if rng.getrandbits(self.rare_bits) == 0:
            masses = [self.exact_mass(lift(u)) for u in range(1 << len(free))]
            return lift(draw_residual(masses, steps, self.rare_bits, rng))
        word = lift(rng.getrandbits(len(free)))
        for _ in range(steps):
            word = self.exact_update(word, free[rng.randrange(len(free))], rng)
        return word

    def draw_near(self, delta, rng=None, pins=None):
        """Pointwise factor 1+delta with polynomial-precision deterministic count calls."""
        delta = F(delta)
        if not 0 < delta <= 1:
            raise ValueError("relative error must be in (0,1]")
        rng = SystemRandom() if rng is None else rng
        free, lift = self.fiber(pins)
        if not free:
            return lift(0)
        steps = 1 if len(free) == 1 else horizon(len(free), ceiling_log2_ratio(1/delta))
        tol = delta/(32*steps)
        word = lift(rng.getrandbits(len(free)))
        for _ in range(steps):
            mask = 1 << free[rng.randrange(len(free))]
            zero, one = word & ~mask, word | mask
            w0, w1 = dyadic_weights([self.score(zero, tol), self.score(one, tol)], tol)
            word = one if coin(F(w1, w0+w1), rng) else zero
        return word

    def estimate_atom(self, word, epsilon, failure, rng=None):
        """Prefix estimates with simultaneous multiplicative error 1+epsilon and confidence 1-failure."""
        epsilon, failure = F(epsilon), F(failure)
        if not 0 <= word < 1 << self.width or not 0 < epsilon <= 1 or not 0 < failure < 1:
            raise ValueError("invalid target word, precision or failure probability")
        rng = SystemRandom() if rng is None else rng
        err = epsilon/(24*self.width)
        trials = ceil(ceiling_log2_ratio(2*self.width/failure)/(2*err**2))
        estimate, pins = F(1), {}
        for i in range(self.width):
            bit = (word >> i) & 1
            hits = sum(((self.draw_near(err, rng, pins) >> i) & 1) == bit for _ in range(trials))
            estimate *= F(hits, trials)
            pins[i] = bit
        return estimate


class PhysicalTiltedMatching:
    def __init__(self, body, pairs, copies=24):
        self.body, self.copies = body, copies
        self.pairs = tuple((tuple(sorted(a)), tuple(sorted(b))) for a, b in pairs)
        self.odd = ((0, 1), (1, 0))
        self.matched = DisjointParityStage(body.stage, [(pair, self.odd) for pair in self.pairs], copies)
        if not self.pairs or len(self.matched.parity_edges) != 2*len(self.pairs):
            raise ValueError("the pairs must cover every physical edge")
        for block in self.matched.blocks:
            for group in block:
                if sum(body.stage.base.groups[g].table[0] for g in group) % 2:
                    raise ValueError("the tilted mixing proof requires unsigned aggregate parities")
        size = len(self.pairs)
        h = len(body.parent_ids)+len(body.selector_ids)+sum(len(ids) for ids in body.work_ids)
        self._local_draw = lru_cache(maxsize=2*size)(self.local_draw)
        self._score = lru_cache(maxsize=4*size)(self.score)
        self.tilt = TiltedLaw(size, h, self.ordinary_one, self._score, self.exact_mass)

    def individual(self, left, right):
        if any(v < 0 or v >= 1 << len(self.pairs) for v in (left, right)):
            raise ValueError("orientation outside the path")
        fixed = {}
        for i, (first, second) in enumerate(self.pairs):
            fixed[first] = (left >> i) & 1
            fixed[second] = 1 ^ ((right >> i) & 1)
        return ParityStage(self.body.stage, fixed, self.copies)

    def local_draw(self, base, site):
        conditions = [(self.pairs[site], self.odd)]
        for i, (a, b) in enumerate(self.pairs):
            if i != site:
                bit = (base >> i) & 1
                conditions.extend([((a,), ((bit,),)), ((b,), ((1 ^ bit,),))])
        local = DisjointParityStage(self.body.stage, conditions, self.copies)
        draw = local.prepare_joint_sampler()
        groups = local.blocks[0][0]

        def one(rng):
            _, outputs = draw(rng)
            return sum(outputs[g] for g in groups) % 2
        return one

    def ordinary_one(self, base, site, rng):
        return self._local_draw(base, site)(rng)

    def score(self, word, tolerance):
        return local_interval(self.individual(word, word), tolerance)[0]

    def exact_mass(self, word):
        return self.individual(word, word).exact_count()

    def estimate_optimal_cost(self, word, epsilon, failure, rng=None):
        epsilon = F(epsilon)
        if not 0 < epsilon <= 1:
            raise ValueError("relative error must be in (0,1]")
        q = self.tilt.estimate_atom(word, epsilon/16, failure, rng)
        if q == 0:
            return F(0)
        local_lo = self._score(word, epsilon/32)
        _, total_hi = local_interval(self.matched, epsilon/32)
        return F(local_lo, total_hi)**2/q**3

    def prepare_sampler(self, bin_of=None, relative_error=None):
        """Exact tilt by default. A supplied bin uses the first tilted word's bin mass."""
        def draw(rng=None):
            rng = SystemRandom() if rng is None else rng
            def orientation():
                if relative_error is None:
                    return self.tilt.draw_exact(rng)
                return self.tilt.draw_near(relative_error, rng)
            left = orientation()
            right = orientation()
            if bin_of is not None:
                chosen = bin_of(left)
                while bin_of(right) != chosen:
                    right = orientation()
            return ParityPath(self.body, self.individual(left, right)).prepare_sampler()(rng)
        return draw


def from_tilted_matching_clauses(clauses, spacer, demand_after, pairs, parent_pins=None, demand_step=None):
    """Each matching entry contains two pairs of named printed parent identifiers."""
    body = decode_gate_body(clauses, spacer, demand_after, parent_pins, demand_step)
    ids = {v: i for i, v in enumerate(body.parent_ids)}
    internal = [tuple(tuple(ids[v] for v in edge) for edge in pair) for pair in pairs]
    return PhysicalTiltedMatching(body, internal)
