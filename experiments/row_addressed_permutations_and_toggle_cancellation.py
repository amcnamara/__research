"""Recognition of promised row-addressed layers and exact characteristic-free state cells."""

from collections import defaultdict

from composed_degree_of_shared_boolean_gates import add, multiply
from finite_state_action_degrees import compose_maps, inverse
from hard_restrictions_on_native_conjunction_chains import restrict_poly, signal_support
from satisfying_forest_pins_for_sparse_native_parities import included_indices, native_parity
from state_dependent_addresses_on_sparse_affine_continuations import normalize_form, xor_forms


def apply_layer(layer, word):
    return tuple(one if word >> address & 1 else zero for address, zero, one in layer)


def transition_kind(transform):
    distinct = len(set(transform))
    if distinct == len(transform):
        return "permutation"
    return "reset" if distinct == 1 else "partial"


def recognize_layer(layer):
    """For width at least three, return a valid factorization or a bad word of weight at most one."""
    width = len(layer)
    assert width >= 3
    identity = tuple(range(width))
    baseline = apply_layer(layer, 0)
    if transition_kind(baseline) == "partial":
        return "invalid", 0
    blocks = defaultdict(list)
    for i, (address, zero, one) in enumerate(layer):
        if zero != one:
            blocks[address].append(i)
    if len(blocks) <= 1:
        address = next(iter(blocks), 0)
        one = apply_layer(layer, 1 << address)
        return ("invalid", 1 << address) if transition_kind(one) == "partial" else (
            "one address", (address, baseline, one))
    discrepancies = {}
    if transition_kind(baseline) == "permutation":
        back = inverse(baseline)
        for address, positions in blocks.items():
            if {layer[i][2] for i in positions} == {baseline[i] for i in positions}:
                h = list(identity)
                for i in positions:
                    h[i] = back[layer[i][2]]
                discrepancies[address] = tuple(h)
                continue
            single = apply_layer(layer, 1 << address)
            if transition_kind(single) == "partial":
                return "invalid", 1 << address
            # A change from a permutation to a reset occupies at least w-1 rows.
            other = next(a for a in blocks if a != address)
            assert transition_kind(apply_layer(layer, 1 << other)) == "partial"
            return "invalid", 1 << other
        return "permutations", (baseline, discrepancies)
    smallest = min(blocks, key=lambda a: len(blocks[a]))
    assert transition_kind(apply_layer(layer, 1 << smallest)) == "partial"
    return "invalid", 1 << smallest


def factorized_value(result, word):
    kind, data = result
    if kind == "one address":
        address, zero, one = data
        return one if word >> address & 1 else zero
    assert kind == "permutations"
    baseline, discrepancies = data
    current = tuple(range(len(baseline)))
    for address, h in discrepancies.items():
        if word >> address & 1:
            current = compose_maps(h, current)
    return compose_maps(baseline, current)


def row_implications(old_count, width, instructions, start):
    """Use a positive unit at the initial state and negative units at every other root bit."""
    root = tuple(old_count+j for j in range(width))
    rows = [(v+1 if j == start else -(v+1),) for j, v in enumerate(root)]
    states = []
    for i, (parent, layer) in enumerate(instructions):
        incoming = root if parent is None else states[parent]
        current = tuple(old_count+(i+1)*width+j for j in range(width))
        for s, (address, zero, one) in enumerate(layer):
            for bit, target in enumerate((zero, one)):
                for j, v in enumerate(current):
                    rows.append((-(incoming[s]+1), -(address+1) if bit else address+1,
                                 v+1 if j == target else -(v+1)))
        states.append(current)
    return rows, states


def addressed_cells(instructions, output, names, atoms, pins, start):
    """Cells as F2 indicators, reporting each region's possibly uncancelled toggle support."""
    suffix = {0: 1}
    pure_mask = bias_mask = 0
    pure_offset = bias_offset = 0
    regions = []
    while suffix and output is not None:
        parent, zero, one = instructions[output]
        selector = normalize_form(xor_forms(zero, one), names)
        bias = normalize_form(zero, names)
        assert bias[0].bit_count() <= 1 and selector[0].bit_count() <= 2
        if selector == (0, 1):
            pure_mask, pure_offset = xor_forms((pure_mask, pure_offset), bias)
        else:
            bias_mask, bias_offset = xor_forms((bias_mask, bias_offset), bias)
            a = restrict_poly(native_parity(*selector, atoms), pins, 2)
            next_suffix = multiply(suffix, a, 2)
            cell = add(suffix, next_suffix, 2)
            if cell:
                regions.append((cell, bias_mask ^ pure_mask, bias_offset ^ pure_offset, pure_mask))
            suffix = next_suffix
        output = parent
    if suffix:
        regions.append((suffix, bias_mask ^ pure_mask, bias_offset ^ pure_offset ^ start, pure_mask))
    return regions


def max_pure_support(instructions, output, names):
    mask, maximum = 0, 0
    while output is not None:
        parent, zero, one = instructions[output]
        if normalize_form(xor_forms(zero, one), names) == (0, 1):
            mask ^= normalize_form(zero, names)[0]
        maximum = max(maximum, mask.bit_count())
        output = parent
    return maximum


def region_support(region, mask, atoms, pins):
    sites = signal_support(region)
    for v in included_indices(mask):
        sites |= signal_support(restrict_poly(atoms[v], pins, 2))
    return sites
