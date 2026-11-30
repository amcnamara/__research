"""Round numerical exterior bits against both independently optimized native SAT words."""

from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache

from numbering_and_sibling_pairs_on_both_native_sat_printers import full_block_quotients, record_from_native
from ordered_connected_words_from_weighted_signed_cuts import block_lengths
from replaying_cut_orientations_on_the_numbered_folded_quotient import complete_literal_word


BANK_SIZE = 15
BANK_SCALE = 1 << (2 * BANK_SIZE)
SCALE = BANK_SCALE ** 2


@lru_cache(maxsize=None)
def bank_tails(sure, halves, quarters):
    """Upper tails of a sum of independent Bernoulli variables, in units of 2^-30."""
    if min(sure, halves, quarters) < 0 or sure + halves + quarters > BANK_SIZE:
        raise ValueError("invalid bank profile")
    mass = [1]
    for misses in (1,) * halves + (3,) * quarters:
        updated = [0] * (len(mass) + 1)
        for i, count in enumerate(mass):
            updated[i] += misses * count
            updated[i + 1] += count
        mass = updated
    mass = [0] * sure + mass
    scale = 1 << (2 * BANK_SIZE - halves - 2 * quarters)
    return tuple(sum(mass[j:]) * scale for j in range(1, BANK_SIZE + 1))


def paired_price(shape, pins):
    """Conditional sum of the two pivot-optimized losses, in units of 2^-60."""
    tails = []
    for bank in shape:
        profiles = [[0, 0, 0], [0, 0, 0]]
        for a, b in bank:
            x = pins.get(abs(a))
            y = pins.get(abs(b))
            if x is None and y is None:
                for counts in profiles:
                    counts[2] += 1
            elif x is None:
                profiles[y ^ (b < 0)][1] += 1
            elif y is None:
                profiles[x ^ (a < 0)][1] += 1
            else:
                first = x ^ (a < 0)
                if first == y ^ (b < 0):
                    profiles[first][0] += 1
        tails.append([bank_tails(*counts) for counts in profiles])
    return sum(a * b for left, right in zip(*tails) for a, b in zip(left, right))


def count_shapes(stars, coordinates):
    """Group signed stars in the displayed chart, retaining physical multiplicities."""
    shapes = Counter()
    for star in stars.values():
        banks = [[], []]
        sites = set()
        for p, a, b in star:
            pair = []
            for literal in (a, b):
                site, phase = coordinates[abs(literal)]
                if site <= 0 or phase not in (0, 1) or site in sites:
                    raise ValueError("expected distinct signed coordinates within a star")
                sites.add(site)
                pair.append(-site if phase ^ (literal < 0) else site)
            banks[p < 0].append(tuple(sorted(pair)))
        if any(len(bank) != BANK_SIZE for bank in banks):
            raise ValueError("each physical pivot requires two banks of fifteen")
        shapes[tuple(sorted(tuple(sorted(bank)) for bank in banks))] += 1
    return shapes


def signed_mates(shapes):
    mates = defaultdict(set)
    for shape in shapes:
        for bank in shape:
            for a, b in bank:
                parity = 1 ^ (a < 0) ^ (b < 0)
                mates[abs(a)].add((abs(b), parity))
                mates[abs(b)].add((abs(a), parity))
    return mates


def protected_remainder(shapes, word, order, mates):
    """Delete rows whose later endpoint always has the same signed mate."""
    position = {v:i for i,v in enumerate(order)}
    bound = 0
    costs = [0, 0]
    for shape, weight in shapes.items():
        residual = []
        for bank in shape:
            retained = []
            for a, b in bank:
                later = abs(a) if position[abs(a)] > position[abs(b)] else abs(b)
                if len(mates[later]) != 1:
                    retained.append((a,b))
            residual.append(retained)
        bound += weight * min(map(len, residual))
        for flip in (0, 1):
            def ordinary(banks):
                return min(sum(word[abs(a)] ^ (a < 0) == flip and word[abs(b)] ^ (b < 0) == flip
                               for a, b in bank) for bank in banks)
            actual = ordinary(shape)
            if actual != ordinary(residual):
                raise ArithmeticError("signed-mate deletion changed the rounded word's cost")
            costs[flip] += weight * actual
    return bound, tuple(costs)


@dataclass
class PairedRounding:
    word: dict
    initial: Fraction
    gain: Fraction
    ties: int
    remainder_bound: int
    costs: tuple


def round_exterior(shapes, *, nonleaves_first=False):
    """Use numeric order, or the separate signed non-leaf-first rule, with zero ties."""
    if not shapes or any(type(w) is not int or w < 1 for w in shapes.values()):
        raise ValueError("positive integral star multiplicities are required")
    incident = defaultdict(list)
    values = {}
    for shape, weight in shapes.items():
        values[shape] = paired_price(shape, {}) * weight
        for bank in shape:
            for edge in bank:
                for literal in edge:
                    incident[abs(literal)].append(shape)
    initial = sum(values.values())
    gaps = 0
    ties = 0
    word = {}
    mates = signed_mates(shapes)
    order = sorted(incident, key=lambda v: (nonleaves_first and len(mates[v]) == 1, v))
    for site in order:
        touched = incident[site]
        alternatives = []
        for bit in (0, 1):
            word[site] = bit
            alternatives.append([shapes[s] * paired_price(s, word) for s in touched])
        zero, one = map(sum, alternatives)
        if zero + one != 2 * sum(values[s] for s in touched):
            raise ArithmeticError("branch means do not average to the current price")
        bit = int(one < zero)
        word[site] = bit
        values.update(zip(touched, alternatives[bit]))
        gaps += abs(one - zero)
        ties += one == zero
    bound, costs = protected_remainder(shapes, word, order, mates)
    total = sum(costs)
    if sum(values.values()) != SCALE * total or 2 * initial - gaps != 2 * SCALE * total:
        raise ArithmeticError("the accumulated branch gains disagree with the two native costs")
    return PairedRounding(word, Fraction(initial, SCALE), Fraction(gaps, 2 * SCALE), ties, bound, costs)


@dataclass
class NumberedRounding:
    length: int | None
    rounding: PairedRounding
    words: tuple
    costs: tuple


def numbered_exterior_roundings(printed, *, nonleaves_first=False):
    """Yield the raw-site result and every validated numbered full-block result."""
    printed = tuple(tuple(row) for row in printed)
    source, decorated = record_from_native(printed)
    stars = {s.pivot: source.rows[30*i:30*i+30] for i, s in enumerate(source.stars)}
    physical = {abs(lit): abs(lit) for row in printed for lit in row}
    sites = {abs(lit) for row in source.rows for lit in row[1:]}

    def trial(length, coordinates):
        fit = round_exterior(count_shapes(stars, coordinates), nonleaves_first=nonleaves_first)
        outputs = []
        for flip in (0, 1):
            exterior = {v: fit.word[t] ^ phase ^ flip for v, (t, phase) in coordinates.items()}
            outputs.append(complete_literal_word(printed, source.rows, decorated, physical, stars, exterior))
        words, costs = zip(*outputs)
        if costs != fit.costs:
            raise ArithmeticError("the exterior predictions disagree with the physical literal scores")
        return NumberedRounding(length, fit, words, costs)

    yield trial(None, {v: (v, 0) for v in sites})
    for length, q in full_block_quotients(source, block_lengths(len(stars))):
        yield trial(length, {v: q.coordinates[v] for v in sites})


def paired_conditional_numbered(printed, *, nonleaves_first=False):
    """Select by maximum actual native loss, then by their sum."""
    trials = numbered_exterior_roundings(printed, nonleaves_first=nonleaves_first)
    return min(trials, key=lambda pair: (max(pair.costs), sum(pair.costs)))
