"""Compile an optimal randomized event on copies of one circuit address's data triple."""

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from math import prod


def packet_ratios(weights):
    weights = tuple(map(Fraction, weights))
    if len(weights) != 8 or any(weight <= 0 for weight in weights):
        raise ValueError("supply eight positive local packet weights")
    return tuple(weights[i ^ 1] / weight for i, weight in enumerate(weights))


@dataclass(frozen=True)
class PacketEvent:
    ratios: tuple
    copies: int
    cutoff: Fraction
    tie_probability: Fraction
    active: Fraction
    inactive: Fraction

    def acceptance_probability(self, triples):
        triples = tuple(triples)
        if len(triples) != self.copies or any(type(z) is not int or not 0 <= z < 8 for z in triples):
            raise ValueError("expected one data triple in 0..7 for each specified copy")
        score = prod(self.ratios[z] for z in triples)
        if score == self.cutoff:
            return self.tie_probability
        return Fraction(score < self.cutoff)

    def averaged_probability(self, bits, count):
        if type(bits) is not int or bits < 0 or type(count) is not int or not 0 <= count <= 1 << bits:
            raise ValueError("invalid input size or accepting input count")
        return self.inactive + Fraction(count, 1 << bits) * (self.active - self.inactive)


def compile_event(weights, copies, active_power):
    """Minimize the inactive probability at an exact rational active probability."""
    ratios = packet_ratios(weights)
    active_power = Fraction(active_power)
    if not 0 < active_power <= 1 or type(copies) is not int or copies < 0:
        raise ValueError("supply nonnegative copies and a power in (0,1]")
    atoms = Counter(ratios)
    hist = {Fraction(1): 1}
    for _ in range(copies):
        updated = Counter()
        for old, count in hist.items():
            for value, multiplicity in atoms.items():
                updated[old * value] += count * multiplicity
        hist = updated
    total = 8 ** copies
    remaining = active_power * total
    inactive = Fraction(0)
    for cutoff, count in sorted(hist.items()):
        take = min(remaining, count)
        inactive += take * cutoff
        if take == remaining:
            mean = sum(ratios) / 8
            inactive /= total * mean ** copies
            return PacketEvent(ratios, copies, cutoff, Fraction(take, count), active_power, inactive)
        remaining -= count
    raise ArithmeticError("likelihood counts did not cover the requested power")


def minimum_rare_copies(weights, bits, factor=2):
    """Least d separating closed factor intervals at zero vs one accepting input.

    Return the copy count and a triple to require in each copy, or None when the
    two laws coincide. The numerical estimate lies between p/factor and factor*p.
    """
    ratios = packet_ratios(weights)
    factor = Fraction(factor)
    if type(bits) is not int or bits < 1 or factor < 1:
        raise ValueError("expected positive input size and a multiplicative factor at least one")
    triple = min(range(8), key=ratios.__getitem__)
    base = sum(ratios) / (8 * ratios[triple])
    if base == 1:
        return None
    threshold = 1 + (factor**2 - 1) * (1 << bits)
    low, high = 0, 1
    while base ** high <= threshold:
        low, high = high, 2 * high
    while high - low > 1:
        middle = (high + low) // 2
        if base ** middle > threshold:
            high = middle
        else:
            low = middle
    return high, triple


def best_data_bit_event(weights, bit_budget, available_triples=None):
    """Return the sharp active/inactive ratio and masks for a hard classical bit budget."""
    if type(bit_budget) is not int or bit_budget < 0:
        raise ValueError("the number of data-bit reads must be a nonnegative integer")
    if available_triples is None:
        available_triples = bit_budget
    if type(available_triples) is not int or available_triples < 0:
        raise ValueError("the number of available copies must be a nonnegative integer")
    ratios = packet_ratios(weights)
    mean = sum(ratios) / 8
    best = [(Fraction(1), 0, 0)] * 4
    for mask in range(1, 8):
        size = mask.bit_count()
        for pattern in range(8):
            if pattern & ~mask:
                continue
            entries = [value for z, value in enumerate(ratios) if z & mask == pattern]
            gain = mean * len(entries) / sum(entries)
            if gain > best[size][0] or not best[size][1]:
                best[size] = gain, mask, pattern
    gain = Fraction(1)
    best_counts = (0, 0, 0)
    for threes in range(min(available_triples, bit_budget // 3) + 1):
        copies_left = available_triples - threes
        bits_left = bit_budget - 3 * threes
        for twos in range(min(copies_left, bits_left // 2) + 1):
            ones = min(copies_left - twos, bits_left - 2 * twos)
            trial = best[1][0]**ones * best[2][0]**twos * best[3][0]**threes
            if trial > gain:
                gain, best_counts = trial, (ones, twos, threes)
    masks = tuple(best[size][1:] for size, count in enumerate(best_counts, 1) for _ in range(count))
    return gain, masks
