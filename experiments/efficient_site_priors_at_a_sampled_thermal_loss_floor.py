"""Polynomial-size site translations for a calibrated, gauge-tracking loss cutoff."""

from functools import lru_cache
from itertools import combinations
from math import ceil, comb, log
from fractions import Fraction

from synthesizing_pauli_clause_updates import parity


def output(rows, site_word):
    return sum(parity(row & site_word) << i for i, row in enumerate(rows))


def canonical_sign(rows, names, sign):
    """Reduce the signing modulo the column space without changing the input matrix."""
    pivots = {}
    for j in range(names):
        value = output(rows, 1 << j)
        while value:
            top = value.bit_length()-1
            if top not in pivots:
                pivots[top] = value
                break
            value ^= pivots[top]
    for i in sorted(pivots, reverse=True):
        if (sign >> i) & 1:
            sign ^= pivots[i]
    return sign


def projection_generators(forms, names, window, rng):
    """Certify the full hot projection on every window of the proposed linear observables."""
    if not 0 <= window <= len(forms) or any(v <= 0 or v.bit_length() > names for v in forms):
        raise ValueError("the prescribed windows must use nonzero linear forms on the site cube")
    if window == 0:
        return []
    count = sum(comb(len(forms),j) for j in range(1,window+1))
    width = (2*count).bit_length()
    if names <= width:
        return [1<<j for j in range(names)]
    while True:
        generators = [rng.getrandbits(names) for _ in range(width)]
        labels = [sum(parity(f & g)<<j for j,g in enumerate(generators)) for f in forms]
        passed = True
        for size in range(1,window+1):
            for subset in combinations(range(len(forms)),size):
                raw = restricted = 0
                for i in subset:
                    raw ^= forms[i]
                    restricted ^= labels[i]
                if raw and not restricted:
                    passed = False
                    break
            if not passed:
                break
        if passed:
            return generators


def visible_span(rows, generators):
    elements = {0}
    for g in generators:
        v = output(rows,g)
        if v not in elements:
            elements.update([w ^ v for w in elements])
    return tuple(sorted(elements))


def block_floor(error, block):
    return min((error ^ z).bit_count() for z in block)


def pilot_level(rows, names, sign, block, pilots, rng):
    """One cutoff for all presentations of this observed error coset, given the same coins."""
    if pilots < 1:
        raise ValueError("the cutoff needs a positive hot pilot count")
    representative = canonical_sign(rows,names,sign)
    return min(block_floor(representative ^ output(rows,rng.getrandbits(names)),block)
               for _ in range(pilots))


class StratifiedLossFloor:
    """Match deleted and doubled calibration cosets in short, independently stratified blocks."""

    def __init__(self, rows, names, sign, block, floor, minimum_size, rng):
        if minimum_size < 1 or not 0 <= floor <= len(rows) or not block or 0 not in block:
            raise ValueError("a positive block budget, an attainable range and an inner group are required")
        self.inner = tuple(block)
        self.floor = floor
        self.origin = canonical_sign(rows,names,sign)
        self.pivots = {}
        for v in self.inner:
            remainder, _ = self._reduce(v)
            if remainder:
                self.pivots[remainder.bit_length()-1] = remainder, 0
        self.directions = []
        for j in range(names):
            remainder, _ = self._reduce(output(rows,1<<j))
            if remainder:
                tag = 1 << len(self.directions)
                self.pivots[remainder.bit_length()-1] = remainder, tag
                self.directions.append(remainder)
        dimension = len(self.directions)
        self.address_bits = min(dimension, (minimum_size-1).bit_length())
        self.size = 1 << self.address_bits
        self.block_count = 1 << (dimension-self.address_bits)
        self.offsets = [rng.getrandbits(dimension-self.address_bits) for _ in range(self.size)]
        self._weights = lru_cache(maxsize=32)(self.weights_in_block)

    def _reduce(self, value):
        tag = 0
        for pivot in sorted(self.pivots,reverse=True):
            if (value>>pivot)&1:
                direction, index = self.pivots[pivot]
                value ^= direction
                tag ^= index
        return value,tag

    def representative(self, block_id, address):
        coordinate = ((block_id ^ self.offsets[address]) << self.address_bits) | address
        value = self.origin
        while coordinate:
            low = coordinate & -coordinate
            value ^= self.directions[low.bit_length()-1]
            coordinate ^= low
        return value

    def location(self, error):
        residue, coordinate = self._reduce(error^self.origin)
        if residue:
            raise ValueError("the error must belong to the prepared syndrome")
        address = coordinate & (self.size-1)
        return (coordinate >> self.address_bits) ^ self.offsets[address], address

    def weights_in_block(self, block_id):
        bad, good = [], []
        for address in range(self.size):
            value = self.representative(block_id,address)
            target = bad if block_floor(value,self.inner) < self.floor else good
            target.append(address)
        # If preprocessing misses its concentration event, this still preserves exact integer mass.
        pairs = min(len(bad),len(good))
        weights = [1]*self.size
        for a,b in zip(bad[:pairs],good[:pairs],strict=True):
            weights[a],weights[b] = 0,2
        return tuple(weights)

    def density(self, error):
        block_id,address = self.location(error)
        return self._weights(block_id)[address]


def prepare_tracked_floor(rows, names, sign, window, hot_tolerance, failure, rng):
    """Prepare the common random certificate and a lower bound on the hot floor probability."""
    if not rows or names < 1 or not 0 < hot_tolerance < 1 or not 0 < failure < 1:
        raise ValueError("positive dimensions, a hot tolerance and a failure allowance are required")
    if sign < 0 or sign.bit_length() > len(rows):
        raise ValueError("the sign word must use the supplied row addresses")
    forms = [1<<j for j in range(names)]+list(rows)
    inner = visible_span(rows,projection_generators(forms,names,window,rng))
    pilots = ceil(log(1/failure)/min(hot_tolerance,1/8))
    floor = pilot_level(rows,names,sign,inner,pilots,rng)
    minimum_size = ceil(4*(names*log(2)+log(1/failure)))
    model = StratifiedLossFloor(rows,names,sign,inner,floor,minimum_size,rng)
    floor_probability = Fraction(failure)/(pilots*(len(rows)+1)*len(inner))
    return model, floor_probability


def draw_thermal_sites(rows, names, sign, floor, density, cap, weight, rng, trials):
    """A bounded exact rejection draw on success. An uncovered pilot is reported explicitly."""
    weight = Fraction(weight)
    if not 0 < weight <= 1 or cap < 1 or trials < 1:
        raise ValueError("the rejection budget and multiplicity bound must be positive")
    for attempt in range(1,trials+1):
        word = rng.getrandbits(names)
        error = sign ^ output(rows,word)
        mass = density(error)
        if not 0 <= mass <= cap:
            raise ValueError("the supplied multiplicity bound failed")
        if not mass:
            continue
        exponent = error.bit_count()-floor
        if exponent < 0:
            raise ValueError("the chosen shifts left a supported word below the cutoff")
        if rng.randrange(cap) < mass and rng.randrange(weight.denominator**exponent) < weight.numerator**exponent:
            return word, error, attempt
    return None
