"""Exact characteristic-two form of a skew Boolean gate on a raw/native section."""

from composed_degree_of_shared_boolean_gates import add, gate_image, multiply, value
from hard_restrictions_on_native_conjunction_chains import signal_support, signed_value


def gate_table_value(table, state, side):
    return table >> (state+2*side) & 1


def selector_and_bias(table, side_image):
    selectors, biases = [], []
    for side in (0, 1):
        zero = gate_table_value(table, 0, side)
        one = gate_table_value(table, 1, side)
        selectors.append(zero ^ one)
        biases.append(zero)
    a = gate_image([side_image], selectors[0]+2*selectors[1], 2)
    b = gate_image([side_image], biases[0]+2*biases[1], 2)
    return a, b


def compiled_states(signals, gates, prime):
    names = list(signals)
    for parent, entry, table in gates:
        side = signed_value(signals, entry, prime)
        names.append(gate_image([names[parent], side], table, prime))
    return names


def suffix_groups(signals, centers, gates, output):
    current = output
    suffix = {0: 1}
    buckets = {}
    used_centers = set()
    raw_mask = 0
    while suffix and current >= len(signals):
        parent, literal, table = gates[current-len(signals)]
        side = signed_value(signals, literal, 2)
        selector, bias = selector_and_bias(table, side)
        key = tuple(sorted(suffix.items()))
        buckets[key] = add(buckets.get(key, {}), bias, 2)
        if signal_support(selector):
            used_centers.add(centers[abs(literal)-1])
            raw_mask |= signal_support(selector)
        suffix = multiply(suffix, selector, 2)
        current = parent
    if suffix:
        key = tuple(sorted(suffix.items()))
        buckets[key] = add(buckets.get(key, {}), signals[current], 2)
    assert len(buckets) <= 8*len(used_centers)+1
    groups = [(dict(key), bias) for key, bias in buckets.items() if bias]
    expanded = {}
    for key, bias in groups:
        assert signal_support(key) & ~raw_mask == 0
        assert all(m.bit_count() <= 2 for m in bias)
        expanded = add(expanded, multiply(key, bias, 2), 2)
    assert all(m.bit_count() <= 3*len(used_centers)+2 for m in expanded)
    return groups, expanded, raw_mask, len(used_centers)


def full_input_table(lit, table):
    if lit > 0:
        return table
    return sum(gate_table_value(table, state, 1-side) << (state+2*side)
               for side in (0, 1) for state in (0, 1))


def evaluate_groups(groups, raw_address_word, bias_bits):
    return sum(value(poly, raw_address_word, 2)*b for (poly, _), b in zip(groups, bias_bits)) % 2
