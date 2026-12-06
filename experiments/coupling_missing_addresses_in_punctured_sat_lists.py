"""Size-unrestricted shared negations for unique witnesses on ordinary dense SAT lists."""

from collections import Counter
from itertools import combinations, combinations_with_replacement
from math import comb, prod

from circuit_degrees_on_a_linear_sketch_syndrome import Circuit
from fair_coin_circuits_for_named_matching_witnesses import invert_all
from hamming_weight_census_on_distinct_signed_sat_rows import name_histogram, saturated_rows
from optimal_positive_address_cuts_on_dense_sat_lists import address_classes


def address_census(n):
    """Every assignment supplies exactly seven signed choices for each unsigned scope."""
    if n < 3:
        raise ValueError("proper triples need at least three names")
    histogram = name_histogram(n)
    census = Counter()
    for triple in combinations_with_replacement(range(1, len(histogram)), 3):
        multiplicities = Counter(triple)
        scopes = prod(comb(histogram[w], num) for w, num in multiplicities.items())
        census[sum(triple)] += 7 * scopes
    return census


def omission_weight_range(census, r):
    if not 0 <= r <= sum(census.values()):
        raise ValueError("invalid omission count")
    def price(reverse):
        remaining = r
        mass = 0
        for weight in sorted(census, reverse=reverse):
            used = min(remaining, census[weight])
            mass += used * weight
            remaining -= used
            if remaining == 0:
                break
        return mass
    return price(True) - price(False)


def rise_bound(n, r, census=None):
    b = comb(n - 1, 2)
    if not 0 <= r < b:
        raise ValueError("the unique range ends at the first ambiguity")
    if census is None:
        census = address_census(n)
    weight = omission_weight_range(census, r)
    return (6 * r + 3 * weight) // b


def downward_transport(before, after):
    """Produce an integral inclusion matching between two counted sets of absent addresses."""
    import networkx as nx

    if sum(before.values()) != sum(after.values()):
        raise ValueError("each time must have the same omitted mass")
    total = sum(before.values())
    if total == 0:
        return {}
    net = nx.DiGraph()
    net.add_nodes_from(("start", "end"))
    for a, mass in before.items():
        if mass:
            net.add_edge("start", (0, a), capacity=mass)
    for b, mass in after.items():
        if mass:
            net.add_edge((1, b), "end", capacity=mass)
    for a, a_mass in before.items():
        for b, b_mass in after.items():
            if a_mass and b_mass and a & b == b:
                net.add_edge((0, a), (1, b), capacity=min(a_mass, b_mass))
    value, flow = nx.maximum_flow(net, "start", "end")
    if value != total:
        raise ValueError("the proposed omission transport does not exist")
    return {(a, b): value for a in before for (side, b), value in flow.get((0, a), {}).items()
            if value}


def two_rises(n, site, r):
    """One common catalogue plus disjoint four-position exceptional clause paths."""
    low, high, _ = address_classes(n, site)
    bit = 1 << (site - 1)
    x = sum(1 << (v - 1) for v in high)
    allowed = set(saturated_rows(n, x | bit))
    common = [row for row in saturated_rows(n, x) if row in allowed]
    extra = comb(n - 1, 2) - r
    width = min(len(low), len(high))
    if not 1 <= extra <= comb(width, 2):
        raise ValueError("insufficient pairs of distinct lower and upper names")
    columns = [list(common) for _ in range(4)]
    for (a, b), (u, v) in zip(combinations(low[:width], 2), combinations(high[:width], 2)):
        path = ((-site, a, b), (-u, site, b), (-u, -site, b), (-u, -v, site))
        for column, row in zip(columns, path):
            column.append(row)
        extra -= 1
        if not extra:
            break
    return tuple(zip((x, x | bit, x, x | bit), map(tuple, columns)))


def finite_partial_inverter(data, inputs, outputs):
    """Construct the promised vector map by positive upsets at each decrease level."""
    words = dict(data)
    if not words:
        raise ValueError("expected a nonempty finite promise")
    order = sorted(words, key=lambda x: (x.bit_count(), x))
    ranks = {}
    for j, x in enumerate(order):
        ranks[x] = max((ranks[y] + bool(words[y] & ~words[x])
                        for y in order[:j] if y & x == y), default=0)
    height = max(ranks.values())
    circuit = Circuit(inputs)
    one = circuit.gate(1, ())
    cones = {}
    for x in order:
        required = []
        mask = x
        while mask:
            bit = mask & -mask
            required.append(bit.bit_length() - 1)
            mask ^= bit
        cones[x] = circuit.fold(8, required, 1)
    high = [circuit.fold(14, (cones[x] for x in order if ranks[x] >= j), 0)
            for j in range(1, height + 1)]
    low = invert_all(circuit, high)
    levels = [circuit.gate(8, (a, b)) for a, b in zip([one, *high], [*low, one])]
    result = []
    for i in range(outputs):
        active = []
        for j, level in enumerate(levels):
            yes = circuit.fold(14, (cones[x] for x in order if ranks[x] == j and words[x] >> i & 1), 0)
            active.append(circuit.gate(8, (level, yes)))
        result.append(circuit.fold(14, active, 0))
    return circuit, result, height
