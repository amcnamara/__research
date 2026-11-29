"""Deterministic raw evidence intervals and exact one-chart conditional draws."""

from fractions import Fraction
from itertools import combinations, product
from random import SystemRandom

from known_parent_xor_gas import chart_factors
from passive_packet_perfect_sample import weighted_index


def _sites(law, pins):
    positions = {name: i for i, name in enumerate(law.names)}
    if any(name not in positions or bit not in (0, 1) for name, bit in pins.items()):
        raise ValueError("expected binary pins on original source names")
    return {positions[name]: int(bit) for name, bit in pins.items()}


def _components(ports, host):
    unseen = set(host)
    while unseen:
        stack = [unseen.pop()]
        part = set(stack)
        while stack:
            v = stack.pop()
            neighbors = unseen & ports[v]
            unseen.difference_update(neighbors)
            part.update(neighbors)
            stack.extend(neighbors)
        yield frozenset(part)


def assignments(names):
    for bits in product((0,1), repeat=len(names)):
        yield dict(zip(names,bits))


def free_components(law, raw):
    host = {i for i,v in enumerate(law.names) if v not in raw}
    return [tuple(law.names[i] for i in sorted(part))
            for part in _components(law.gases[0].ports,host)]


def _covered(law, index, parts):
    """Every possible connected defect on this host satisfies the nearest test."""
    center = law.centers[index]
    differences = [center ^ other for other in law.centers if center != other]
    masks = (sum(1 << v for v in part) for part in parts)
    return all(2*(mask & diff).bit_count() <= diff.bit_count() for mask in masks for diff in differences)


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
        if _covered(law, index, _components(law.gases[index].ports, host)):
            return index, host, {law.names[v]: sites[v] for v in agree}
    return None


def best_component_baseline(law, pins, *, extra_sites=()):
    """Minimize the worst local count of mismatches and extra unpinned source names."""
    sites = _sites(law, pins)
    extra = _sites(law, dict.fromkeys(extra_sites, 0))
    if sites.keys() & extra.keys():
        raise ValueError("extra sites must be unpinned")
    charged = sites.keys() | extra.keys()
    best, cost = None, len(charged)
    for index, host, agree in _baselines(law, sites):
        parts = tuple(_components(law.gases[index].ports, host))
        largest = max((len(part & charged) for part in parts), default=0)
        if (best is None or largest < cost) and _covered(law, index, parts):
            best = index, host, {law.names[v]: sites[v] for v in agree}
            cost = largest
            if not cost:
                break
    return best, cost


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


def _local_atoms(law, center, part, forced):
    """All compatible raw weights with the exterior fixed at the chart center."""
    fixed = sum(1 << v for v in forced)
    free = sum(1 << v for v in part - forced)
    sub = free
    while True:
        mask = fixed | sub
        yield mask, law.integer_mass(law.histogram(center ^ mask))
        if not sub:
            break
        sub = (sub - 1) & free


def _short_table(part, forced):
    # A small free part can be cheaper than repeatedly requesting rare defects.
    return bool(forced) and len(part) - len(forced) <= max(8, len(forced))


def draw_from_baseline(law, pins, baseline, rng=None):
    """Draw given raw pins using a certificate for them or for a subset of them."""
    rng = SystemRandom() if rng is None else rng
    sites = _sites(law, pins)
    index, host, _ = baseline
    gas = law.gases[index]
    center = word = law.centers[index]
    agree = {v for v, bit in sites.items() if center >> v & 1 == bit}
    if not gas.host - host <= agree:
        raise ValueError("the pins must extend the matching pins of the baseline")
    for part in _components(gas.ports, host - agree):
        forced = part & sites.keys()
        if _short_table(part, forced):
            masks, weights = zip(*_local_atoms(law, center, part, forced))
            word ^= masks[weighted_index(weights, rng)]
        else:
            while True:
                groups = gas.sample(part, rng)
                support = frozenset().union(*groups)
                if forced <= support:
                    word ^= sum(1 << v for v in support)
                    break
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


def _chart_interval(gas, host, forced, width):
    """Forbid vacancies at the forced vertices by signed inclusion-exclusion."""
    low = high = 0
    for count in range(len(forced) + 1):
        for vacant in combinations(forced, count):
            graph = host.difference(vacant)
            a = b = 1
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


def _component_interval(law, index, part, forced, center_mass, epsilon):
    center = law.centers[index]
    if _short_table(part, forced) or epsilon*(1 << (len(part)-len(forced))) <= 1:
        total = sum(weight for _, weight in _local_atoms(law, center, part, forced))
        exact = Fraction(total, center_mass)
        return exact, exact
    # The unforced partition is >= 1. This floor stays valid at fixed baseline
    # pins and fixed exterior, so it is independent of mismatches elsewhere.
    floor = _pin_floor(law, len(forced))
    accuracy = epsilon/4
    while True:
        a, b = _chart_interval(law.gases[index], part, forced, accuracy/(2*len(part)))
        a = max(a, floor)
        if b <= (1 + epsilon)*a:
            return a, b
        accuracy *= accuracy


def _component_product(law, index, parts, sites, center_mass, epsilon):
    lo = hi = Fraction(1)
    # The product of the local width factors is <= exp(epsilon/2) <= 1+epsilon.
    for part in parts:
        a, b = _component_interval(law, index, part, part & sites.keys(),
                                   center_mass, epsilon/(2*len(parts)))
        lo *= a
        hi *= b
    return lo, hi


def component_interval(law, index, component, pins, epsilon):
    """Pinned partition of a covered component, with no center or anchor prefactor.

    Component vertices are positional indices. Pins use original source names.
    Pins outside the component are ignored; matching pins delete their sites.
    """
    epsilon = Fraction(epsilon)
    if not 0 < epsilon <= 1:
        raise ValueError("expected relative width in (0,1]")
    sites = _sites(law, pins)
    gas = law.gases[index]
    center = law.centers[index]
    component = frozenset(component)
    if not component <= gas.host:
        raise ValueError("unknown site in chart component")
    agree = {v for v, bit in sites.items() if center >> v & 1 == bit}
    parts = tuple(_components(gas.ports, component - agree))
    if not _covered(law, index, parts):
        raise ValueError("the chart does not cover this component")
    center_mass = law.integer_mass(law.histograms[center])
    return _component_product(law, index, parts, sites, center_mass, epsilon)


def raw_interval(law, pins, epsilon):
    """Enclose the absolute native mass of raw pins with upper/lower <= 1+epsilon.

    A covered baseline costs inclusion-exclusion separately on each induced component.
    Its exponential parameter is the largest number of mismatches on one component.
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

    baseline, _ = best_component_baseline(law, pins)
    if baseline is not None:
        index, host, _ = baseline
        parts = tuple(_components(law.gases[index].ports, host))
        center_mass = law.integer_mass(law.histograms[law.centers[index]])
        a,b = _component_product(law, index, parts, sites, center_mass, epsilon)
        scale = 2*law.unit**len(law.clauses)*center_mass
        return scale*a, scale*b

    choices = _baselines(law, sites)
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
            a, b = _chart_interval(law.gases[index], host, forced, width)
            low += law.prefactors[index]*a
            high += law.prefactors[index]*b
        low = max(floor, low - extra)
        if high <= (1 + epsilon)*low:
            return scale*low, scale*high
        # Double the precision in bits. For r charged pins the sum of unsigned
        # terms is <= 2**r times the baseline cover partition, and its ratio to
        # the pinned mass is <= (1+delta)*2**r / _pin_floor(law,r).
        accuracy *= accuracy
