"""Build a sparse reference using only noisy prefix masses and actual sparse membership reads."""

from fractions import Fraction
from math import ceil

from sparse_oracle_state_and_probability_proxies import apply_oracle, rotation_layer


def lower_leaf_weights(bits, delta, estimate):
    pending = [(0, 0)]
    kept = {}
    measurements = 0
    while pending:
        prefix, length = pending.pop()
        value = estimate(prefix, length)
        measurements += 1
        if value <= 2*delta:
            continue
        if length == bits:
            kept[prefix] = value-delta
        else:
            pending.append((2*prefix+1, length+1))
            pending.append((2*prefix, length+1))
    return kept, measurements


def discover_from_prefixes(bits, queries, sparsity, epsilon, observable, prefix_measure, membership):
    if queries == 0 or sparsity == 0:
        return frozenset(), 0, 0
    if queries < 0 or not 0 < sparsity <= 1 << bits or not 0 < epsilon <= 1:
        raise ValueError("Invalid approximation or sparsity parameters")
    budget = epsilon / (2+8*queries) if observable else epsilon**2 / (4*queries)
    norm_bound = queries * (2 if observable else 1)
    delta = budget / (8*sparsity)
    multiplier = ceil(2*norm_bound / budget)
    positives, inspected = set(), set()
    measurements = 0
    while len(positives) < sparsity:
        reference = frozenset(positives)
        weights, calls = lower_leaf_weights(bits, delta, lambda p, length: prefix_measure(reference, p, length, delta))
        measurements += calls
        ranked = sorted(weights.keys()-inspected, key=lambda i: (-weights[i], i))
        found = set()
        for k, address in enumerate(ranked[:multiplier*(sparsity-len(positives))], 1):
            inspected.add(address)
            if membership(address):
                found.add(address)
            if k <= multiplier*len(found):
                positives.update(found)
                break
        else:
            break
    return frozenset(positives), len(inspected), measurements


def measured_prefix(circuit, known, prefix, length, observable):
    """Direct measurement law, keeping the unnormalized postmeasurement branches."""
    before, final = circuit.forward(known)
    bits = (circuit.addresses-1).bit_length()
    low, high = prefix << (bits-length), (prefix+1) << (bits-length)
    def address_event(state):
        return sum(v*v for v in state[2*low:2*high])
    mass = sum(address_event(state) for state in before)
    if observable:
        for tag in set(circuit.outcomes):
            post = [value if output == tag else Fraction() for value, output in zip(final, circuit.outcomes)]
            for j in range(circuit.queries-1, -1, -1):
                post = rotation_layer(post, circuit.layers[j+1], inverse=True)
                mass += address_event(post)
                post = apply_oracle(post, known, circuit.phase)
    denominator = (1 << (circuit.queries-1).bit_length()) * (2 if observable else 1)
    return mass / denominator, denominator
