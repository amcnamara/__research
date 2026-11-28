"""Pointwise approximate thermal draws at a supplied Fano body and exterior pins."""

from fractions import Fraction as F
from math import ceil, comb
from random import SystemRandom

from mixed_fano_port_completion import packet_profile
from shared_fano_nae_exteriors import fails, recognize


def ceil_log2(x):
    """Smallest nonnegative integer j with x <= 2**j, using only integers."""
    x = F(x)
    j = max(0, x.numerator.bit_length()-x.denominator.bit_length())
    return j+int(x.numerator > x.denominator << j)


def dyadic_choice(options, weights, width, rng):
    point = F(rng.getrandbits(width), 1 << width)*sum(weights)
    for option, weight in zip(options, weights):
        point -= weight
        if point < 0:
            return option
    raise ValueError('a positive total weight is required')


class HalfEdgeSampler:
    """Shared half-edge kernel for positive tables with the certified winding and energy bounds."""

    def defects(self, mask):
        return ((mask ^ (mask >> 1)) & self.pair_mask).bit_count()

    def coherent_mask(self, word):
        return sum(3 << (2*j) for j in range(len(self.sites)) if (word >> j) & 1)

    def decode(self, mask):
        if self.defects(mask):
            raise ValueError('only consistent half-edge states decode to physical exterior words')
        return self.pins | {v: (mask >> (2*j)) & 1 for j, v in enumerate(self.sites)}

    def step(self, mask, width, rng):
        n = 2*len(self.sites)
        i, j = ((rng.getrandbits(width)*n) >> width for _ in range(2))
        if i == j:
            return mask
        candidate = mask ^ (1 << i) ^ (1 << j)
        if self.defects(candidate) > 2:
            return mask
        ratio = self.acceptance(mask, candidate)
        return candidate if rng.getrandbits(width)*ratio.denominator < ratio.numerator << width else mask

    def schedule(self, epsilon):
        eps = F(epsilon)
        if not 0 < eps <= 1:
            raise ValueError('epsilon must lie in (0,1]')
        m = len(self.sites)
        energy = self.energy_bound()*ceil_log2(1/self.t)
        precision = m+energy+ceil_log2(1/eps)
        bound = 1+ceil(comb(m, 2)/self.t**6)
        steps = (2*m)**4*bound**2*(2*m+energy+precision+ceil_log2(bound)+5)
        trials = 2*bound*(precision+2)
        width = precision+ceil_log2(32*bound*max(steps, 1)*(4*m+1))
        return precision, steps, trials, width

    def sample(self, epsilon, rng=None):
        rng = SystemRandom() if rng is None else rng
        precision, steps, trials, width = self.schedule(epsilon)
        m = len(self.sites)
        if m <= 10:
            masks = [self.coherent_mask(word) for word in range(1 << m)]
            weights = [self.weight(mask) for mask in masks]
            return self.decode(dyadic_choice(masks, weights, precision+2, rng))
        for _ in range(trials):
            mask = 0
            for _ in range(steps):
                mask = self.step(mask, width, rng)
            if not self.defects(mask):
                return self.decode(mask)
        return self.decode(0)

    def relative_partition(self, epsilon, failure, rng=None):
        """FPRAS for the unnormalized model with its current pins."""
        eps, alpha = F(epsilon), F(failure)
        if not 0 < eps <= 1 or not 0 < alpha < 1:
            raise ValueError('need 0 < epsilon <= 1 and 0 < failure < 1')
        m = len(self.sites)
        if m <= 10:
            return sum(self.weight(self.coherent_mask(word)) for word in range(1 << m))
        rng = SystemRandom() if rng is None else rng
        lower = self.t**6/(1+self.t**6)
        accuracy = eps/(16*m)
        samples = ceil((ceil_log2(2*m/alpha)+1)/(2*(lower*accuracy)**2))
        prefix = dict(self.pins)
        zero_probability = F(1)
        for site in self.sites:
            law = self.repin(prefix)
            zeros = sum(law.sample(accuracy, rng)[site] == 0 for _ in range(samples))
            zero_probability *= max(lower/2, F(zeros, samples))
            prefix[site] = 0
        return self.weight(0)/zero_probability


class ExteriorLaw(HalfEdgeSampler):
    """Use one pair of half-edges per free exterior site, adding a free endpoint for private sites."""

    def __init__(self, packets, body, pins, penalty):
        self.t = F(penalty)
        if not 0 < self.t < 1:
            raise ValueError('penalty must lie strictly between zero and one')
        self.packets, self.body, self.pins = packets, body, dict(pins)
        all_sites = {v for packet in packets for v in packet.outside}
        if not self.pins.keys() <= all_sites or any(b not in (0, 1) for b in self.pins.values()):
            raise ValueError('pins must assign exterior sites Boolean values')
        self.sites = tuple(sorted(all_sites-self.pins.keys()))
        next_end = {v: 2*j for j, v in enumerate(self.sites)}
        self.factors = []
        for packet in packets:
            costs, reverse = packet_profile(packet, body)
            offset = 0
            ends = []
            for v in packet.outside:
                default = packet.default[v] ^ reverse
                if v in self.pins:
                    offset += self.pins[v] ^ default
                else:
                    ends.append((next_end[v], default))
                    next_end[v] += 1
            self.factors.append((costs, offset, ends))
        if any(next_end[v] not in (2*j+1, 2*j+2) for j, v in enumerate(self.sites)):
            raise ValueError('every exterior site must be private or shared by exactly two packets')
        self.pair_mask = sum(1 << (2*j) for j in range(len(self.sites)))

    def cost(self, mask):
        return sum(costs[pinned+sum(((mask >> end) & 1) ^ default for end, default in ends)]
                   for costs, pinned, ends in self.factors)

    def weight(self, mask):
        return self.t**self.cost(mask)

    def acceptance(self, current, candidate):
        return self.t**max(0, self.cost(candidate)-self.cost(current))

    def energy_bound(self):
        return 6*len(self.factors)

    def repin(self, pins):
        return ExteriorLaw(self.packets, self.body, pins, self.t)

def conditioned_model(rows, body, pins, penalty):
    """Recognize the native clauses and return the exterior model and constant body multiplier."""
    packets, body_rows = recognize(rows)
    outside = {v for packet in packets for v in packet.outside}
    expected = {abs(v) for row in rows for v in row}-outside
    if set(body) != expected or any(bit not in (0, 1) for bit in body.values()):
        raise ValueError('supply exactly the nonexterior Boolean word')
    law = ExteriorLaw(packets, body, pins, penalty)
    return law, law.t**sum(fails(row, body) for row in body_rows)
