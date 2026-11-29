"""Deterministic raw evidence intervals and exact one-chart conditional draws."""

from fractions import Fraction
from itertools import combinations
from random import SystemRandom

from known_parent_xor_gas import chart_factors


def _sites(law, pins):
    positions = {name: i for i, name in enumerate(law.names)}
    if any(name not in positions or bit not in (0, 1) for name, bit in pins.items()):
        raise ValueError("expected binary pins on original source names")
    return {positions[name]: int(bit) for name, bit in pins.items()}


def _covered(law, index, host):
    """Every possible connected defect on this host satisfies the nearest test."""
    center = law.centers[index]
    differences = [center ^ other for other in law.centers if center != other]
    ports = law.gases[index].ports
    unseen = set(host)
    while unseen:
        stack = [unseen.pop()]
        mask = 0
        while stack:
            v = stack.pop()
            mask |= 1 << v
            neighbors = unseen & ports[v]
            unseen.difference_update(neighbors)
            stack.extend(neighbors)
        if any(2*(mask & diff).bit_count() > diff.bit_count() for diff in differences):
            return False
    return True


def _baselines(law, sites):
    choices = []
    for index, center in enumerate(law.centers):
        agree = frozenset(v for v, bit in sites.items() if center >> v & 1 == bit)
        choices.append((index, law.gases[index].host - agree, agree))
    return sorted(choices, key=lambda choice: -len(choice[2]))


def covered_baseline(law, pins):
    """Return the eligible chart matching most pins, its host and its matched names."""
    sites = _sites(law, pins)
    for index, host, agree in _baselines(law, sites):
        if _covered(law, index, host):
            return index, host, {law.names[v]: sites[v] for v in agree}
    return None


def restricted_chart(law, pins):
    """Return an exact chart for all the pins, or None if none covers the induced host."""
    baseline = covered_baseline(law, pins)
    if baseline is not None and len(baseline[2]) == len(pins):
        return baseline[:2]
    return None


def restricted_draw(law, pins, rng=None):
    """Draw an exact source dictionary when restricted_chart gives a certificate."""
    chart = restricted_chart(law, pins)
    if chart is None:
        return None
    index, host = chart
    components = law.gases[index].sample(host, SystemRandom() if rng is None else rng)
    word = law.centers[index] ^ sum(1 << v for component in components for v in component)
    return {name: word >> i & 1 for i, name in enumerate(law.names)}


def _direct(law, sites):
    """Enumerate only the unpinned bits; the global anchor contributes twice."""
    fixed = sum(bit << v for v, bit in sites.items())
    free = ((1 << law.size) - 1) ^ sum(1 << v for v in sites)
    mask = free
    total = 0
    while True:
        total += law.integer_mass(law.histogram(fixed | mask))
        if not mask:
            break
        mask = (mask - 1) & free
    value = 2*law.unit**len(law.clauses)*total
    return value, value


def _pin_floor(law, count):
    """Any specified sequence of count bits has conditional probability at least this."""
    largest = max((max(a, b) + min(a, b) - 1)//min(a, b)
                  for a, b in zip(law.weights, law.weights[1:]))
    # One bit changes at most degree adjacent row entries. 1+2**k <= 2**(k+1).
    exponent = 1 + law.degree*(largest - 1).bit_length()
    return Fraction(1, 1 << (exponent*count))


def _chart_interval(law, index, host, forced, width):
    """Forbid vacancies at the forced vertices by signed inclusion-exclusion."""
    gas = law.gases[index]
    low = high = 0
    for count in range(len(forced) + 1):
        for vacant in combinations(forced, count):
            graph = host.difference(vacant)
            a = b = law.prefactors[index]
            for _, _, left, right in chart_factors(gas, width, graph):
                a *= left
                b *= right
            if count % 2:
                low -= b
                high -= a
            else:
                low += a
                high += b
    return low, high


def raw_interval(law, pins, epsilon):
    """Enclose the absolute native mass of raw pins with upper/lower <= 1+epsilon.

    A covered aligned baseline costs inclusion-exclusion over its remaining mismatches.
    Otherwise all four charts contribute. Their combined extra mass is at most
    2**(-(7D-3)n) times the sum of the four center masses. If that allowance would
    exceed epsilon/4 of the pinned lower bound, direct enumeration costs
    2**O_D(number of pins) times a polynomial in 1/epsilon.
    """
    epsilon = Fraction(epsilon)
    if not 0 < epsilon <= 1:
        raise ValueError("expected relative width in (0,1]")
    sites = _sites(law, pins)
    overlap_denominator = 1 << ((7*law.degree - 3)*law.side)
    # In this precision regime even the complete cube has polynomial size in 1/epsilon.
    if len(sites) == law.size or epsilon*overlap_denominator < 4:
        return _direct(law, sites)

    choices = _baselines(law, sites)
    baseline = next((row for row in choices if _covered(law, row[0], row[1])), None)
    extra = 0
    if baseline is not None:
        choices = [baseline]
        index, _, agree = baseline
        floor = law.prefactors[index]*_pin_floor(law, len(sites) - len(agree))
    else:
        centers_mass = sum(law.prefactors)
        floor = centers_mass*_pin_floor(law, len(sites))
        extra = Fraction(centers_mass, overlap_denominator)

    # Projecting distinct centers onto the pins gives a second exact lower bound.
    # It often avoids a precision fallback even when the uniform bit floor is tiny.
    pin_mask = sum(1 << v for v in sites)
    pattern = sum(bit << v for v, bit in sites.items())
    projected = {(center & ~pin_mask) | pattern for center in law.centers}
    common = law.integer_mass(law.common)
    floor = max(floor, Fraction(sum(law.integer_mass(law.histogram(y)) for y in projected), common))
    if 4*extra > epsilon*floor:
        return _direct(law, sites)

    scale = 2*law.unit**len(law.clauses)*common
    accuracy = epsilon/4
    terms = [(i, host, tuple(sorted(sites.keys() - agree))) for i, host, agree in choices]
    while True:
        # Width per insertion gives chart relative width <= exp(accuracy/2)-1 <= accuracy.
        width = accuracy/(2*law.size)
        low = high = 0
        for index, host, forced in terms:
            a, b = _chart_interval(law, index, host, forced, width)
            low += a
            high += b
        low = max(floor, low - extra)
        if high <= (1 + epsilon)*low:
            return scale*low, scale*high
        # Double the precision in bits. For r charged pins the sum of unsigned
        # terms is <= 2**r times the baseline cover partition, and its ratio to
        # the pinned mass is <= (1+delta)*2**r / _pin_floor(law,r).
        accuracy *= accuracy
