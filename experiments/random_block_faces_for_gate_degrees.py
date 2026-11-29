"""Test all modular degree caps on a named Boolean circuit by disjoint block faces."""

from dataclasses import dataclass
from fractions import Fraction
from math import factorial, gcd
from random import SystemRandom

from composed_degree_of_shared_boolean_gates import evaluate_gates


def _check_face(blocks, base):
    used = base
    if base < 0:
        raise ValueError("expected a nonnegative raw base")
    for block in blocks:
        if block < 0 or block & used:
            raise ValueError("base and variable blocks must be disjoint nonnegative masks")
        used |= block
    return used


def _corners(blocks, base):
    words = [base]
    for block in blocks:
        words.extend([word | block for word in words])
    for i, word in enumerate(words):
        yield word, -1 if (len(blocks)-i.bit_count()) % 2 else 1


def block_difference(evaluate, blocks, base=0):
    """Evaluate one integer block difference of a callable on raw word masks."""
    blocks = tuple(blocks)
    _check_face(blocks, base)
    if 0 in blocks:
        return 0
    return sum(sign*evaluate(word) for word, sign in _corners(blocks, base))


def _rejects(value, modulus):
    return value != 0 if modulus == 0 else value % modulus != 0


@dataclass(frozen=True)
class RawFace:
    base: int
    vary: int
    difference: int


def coordinate_face(evaluate, blocks, modulus, base=0):
    """Bisect a rejecting block difference to singleton raw coordinates (0 tests integers)."""
    if modulus < 0:
        raise ValueError("expected a nonnegative modulus")
    blocks = list(blocks)
    diff = block_difference(evaluate, blocks, base)
    if not _rejects(diff, modulus):
        raise ValueError("the supplied block face does not reject this modulus")
    for j, block in enumerate(blocks):
        while block.bit_count() > 1:
            right = block
            for _ in range(block.bit_count() // 2):
                right &= right-1
            left = block ^ right
            blocks[j] = left
            first = block_difference(evaluate, blocks, base)
            if _rejects(first, modulus):
                block, diff = left, first
            else:
                # Change left first, then right. The two increments add.
                base |= left
                blocks[j] = right
                block, diff = right, diff-first
    return RawFace(base, sum(blocks), diff)


@dataclass(frozen=True)
class BlockObservation:
    gate: int
    blocks: tuple
    difference: int


@dataclass(frozen=True)
class SpectrumEstimate:
    modulus: int
    trials: int
    observations: tuple


class GateBlockFaces:
    """A zero estimate allows all moduli; a positive estimate allows its divisors.

    Every rejecting observation is exact. The estimate can temporarily admit
    extra moduli. estimate(b) returns the exact integer gcd with probability
    at least 1-2**(-b), with bounded random-bit work.
    """

    def __init__(self, raw_sites, gates, degree):
        if type(raw_sites) is not int or raw_sites < 0 or type(degree) is not int or degree < 1:
            raise ValueError("expected a nonnegative raw width and a positive degree cap")
        self.raw_sites = raw_sites
        self.gates = tuple((tuple(ports), table) for ports, table in gates)
        self.degree = degree
        self.groups = degree+1
        self.fanin = 0
        for name, (ports, table) in enumerate(self.gates, raw_sites):
            if any(type(p) is not int or not 0 <= p < name for p in ports):
                raise ValueError("a gate may read only earlier names")
            if type(table) is not int or table < 0 or table.bit_length() > 1 << len(ports):
                raise ValueError("truth table exceeds the gate's declared arity")
            self.fanin = max(self.fanin, len(set(ports)))
        self.color_bits = (2*self.groups**2-1).bit_length()

    def evaluate(self, word):
        """Evaluate all named gates at one raw input mask, including the raw names."""
        if not 0 <= word < 1 << self.raw_sites:
            raise ValueError("word outside the raw input cube")
        return evaluate_gates(((word >> i) & 1 for i in range(self.raw_sites)), self.gates)

    def differences(self, blocks, base=0):
        """Evaluate one mask of disjoint switches for every computed gate in order."""
        blocks = tuple(blocks)
        if len(blocks) != self.groups or _check_face(blocks, base).bit_length() > self.raw_sites:
            raise ValueError("the block count or a raw address is out of range")
        result = [0]*len(self.gates)
        if 0 not in blocks:
            for word, sign in _corners(blocks, base):
                values = self.evaluate(word)
                for j in range(len(result)):
                    result[j] += sign*values[self.raw_sites+j]
        return tuple(result)

    def random_blocks(self, rng):
        """Draw a fair thinning and bounded-bit independent colors on its retained sites."""
        blocks = [0]*self.groups
        active = rng.getrandbits(self.raw_sites)
        while active:
            bit = active & -active
            active ^= bit
            color = rng.getrandbits(self.color_bits) % self.groups
            blocks[color] |= bit
        return tuple(blocks)

    def hit_floor(self):
        """Lower bound for detecting a particular false characteristic or composite modulus."""
        m = self.groups
        choices = 1 << self.color_bits
        degree_bound = min(self.raw_sites, self.fanin*self.degree)
        return factorial(m)*Fraction(choices//m, choices)**m / (1 << degree_bound)

    def trial_bound(self, confidence_bits):
        if type(confidence_bits) is not int or confidence_bits < 1:
            raise ValueError("expected a positive number of confidence bits")
        if self.raw_sites <= self.degree or self.fanin <= 1:
            return 0
        p = self.hit_floor()
        # There are at most 2**d moduli to test, including 2**d+1 for a
        # nonzero true gcd. (1-p)**T <= 2**(-p*T).
        return ((self.degree+confidence_bits)*p.denominator+p.numerator-1)//p.numerator

    def estimate(self, confidence_bits, rng=None):
        bound = self.trial_bound(confidence_bits)
        rng = SystemRandom() if rng is None else rng
        modulus = trials = 0
        observations = []
        for _ in range(bound):
            trials += 1
            blocks = self.random_blocks(rng)
            for name, diff in enumerate(self.differences(blocks), self.raw_sites):
                new = gcd(modulus, diff)
                if new != modulus:
                    observations.append(BlockObservation(name, blocks, diff))
                    modulus = new
                    if modulus == 1:
                        return SpectrumEstimate(modulus, trials, tuple(observations))
        return SpectrumEstimate(modulus, trials, tuple(observations))

    def witness(self, estimate, modulus):
        """Return a named gate and an exact ordinary raw face rejecting the modulus."""
        if modulus < 0:
            raise ValueError("expected a nonnegative modulus")
        for observation in estimate.observations:
            if _rejects(observation.difference, modulus):
                gate = observation.gate
                face = coordinate_face(lambda word: self.evaluate(word)[gate],
                                       observation.blocks, modulus)
                return gate, face
        raise ValueError("the observations contain no rejection for this modulus")
