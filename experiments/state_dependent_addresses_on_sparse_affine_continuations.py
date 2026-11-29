"""Actual affine side circuits and gated parity sums for a two-state branching program."""

from composed_degree_of_shared_boolean_gates import add, multiply, value
from hard_restrictions_on_native_conjunction_chains import restrict_poly, signal_support
from satisfying_forest_pins_for_sparse_native_parities import included_indices, independent_indices, native_parity


def xor_forms(a, b):
    return a[0] ^ b[0], a[1] ^ b[1]


def normalize_form(form, names):
    mask, offset = 0, form[1]
    for i in included_indices(form[0]):
        mask, offset = xor_forms((mask, offset), names[i])
    return mask, offset


def compile_addressed_states(old_count, instructions, start=0):
    gates = [((0,), 0), ((0,), 3)]
    forms = {(0, 0): old_count, (0, 1): old_count+1}
    forms.update(((1 << v, 0), v) for v in range(old_count))
    states = []
    mux = sum((pattern >> (1+(pattern & 1)) & 1) << pattern for pattern in range(8))

    def address(form):
        if form in forms:
            return forms[form]
        mask, offset = form
        prefix = 0
        for v in included_indices(mask):
            next_prefix = prefix | (1 << v)
            if (next_prefix, 0) not in forms:
                forms[next_prefix, 0] = old_count+len(gates)
                gates.append(((forms[prefix, 0], v), 6))
            prefix = next_prefix
        if offset:
            forms[form] = old_count+len(gates)
            gates.append(((forms[mask, 0],), 1))
        return forms[form]

    for parent, zero, one in instructions:
        incoming = old_count+start if parent is None else states[parent]
        a, c = address(zero), address(one)
        states.append(old_count+len(gates))
        gates.append(((incoming, a, c), mux))
    return gates, states, forms


def grouped_state(instructions, output, names, atoms, pins, start=0):
    suffix = {0: 1}
    buckets = {}
    equations = []
    rank_trace = []
    while output is not None and suffix:
        parent, zero, one = instructions[output]
        selector, offset = normalize_form(xor_forms(zero, one), names)
        bias = normalize_form(zero, names)
        bias_poly = restrict_poly(native_parity(bias[0], bias[1], atoms), pins, 2)
        key = tuple(sorted(suffix.items()))
        buckets[key] = add(buckets.get(key, {}), bias_poly, 2)
        a = restrict_poly(native_parity(selector, offset, atoms), pins, 2)
        suffix = multiply(suffix, a, 2)
        if suffix:
            equations.append(selector)
            rank_trace.append(len(independent_indices(equations)))
        output = parent
    if suffix and start:
        key = tuple(sorted(suffix.items()))
        buckets[key] = add(buckets.get(key, {}), {0: 1}, 2)
    basis = [equations[i] for i in independent_indices(equations)]
    footprint = 0
    for mask in basis:
        for v in included_indices(mask):
            footprint |= signal_support(restrict_poly(atoms[v], pins, 2))
    groups = [(dict(key), bias) for key, bias in buckets.items() if bias]
    return groups, len(basis), footprint, rank_trace


def decode(groups, raw_bits, biases):
    return sum(value(region, raw_bits, 2)*b for (region, _), b in zip(groups, biases)) & 1
