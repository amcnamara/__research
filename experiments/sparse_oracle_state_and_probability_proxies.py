"""Exact finite query evolutions and deterministic reference-oracle discovery."""

from fractions import Fraction
from math import ceil


def rotation_layer(state, rotations, inverse=False):
    result = list(state)
    for i, j, cosine, sine in rotations:
        if inverse:
            sine = -sine
        result[i] = cosine*state[i] - sine*state[j]
        result[j] = sine*state[i] + cosine*state[j]
    return result


def apply_oracle(state, marked, phase):
    result = list(state)
    for x in marked:
        i = 2*x
        if phase:
            result[i], result[i+1] = -state[i], -state[i+1]
        else:
            result[i], result[i+1] = state[i+1], state[i]
    return result


def mass_at_addresses(state):
    return [state[i]**2 + state[i+1]**2 for i in range(0, len(state), 2)]


class FiniteCircuit:
    def __init__(self, addresses, layers, outcomes, phase):
        self.addresses = addresses
        self.layers = layers
        self.queries = len(layers)-1
        self.outcomes = outcomes
        self.phase = phase

    def forward(self, marked):
        state = [Fraction(i == 0) for i in range(2*self.addresses)]
        before = []
        for layer in self.layers[:-1]:
            state = rotation_layer(state, layer)
            before.append(state)
            state = apply_oracle(state, marked, self.phase)
        return before, rotation_layer(state, self.layers[-1])

    def distribution(self, state):
        return [sum(state[i]**2 for i, tag in enumerate(self.outcomes) if tag == outcome)
                for outcome in sorted(set(self.outcomes))]

    def reference_weights(self, marked, observable):
        before, state = self.forward(marked)
        forward = [sum(weights) for weights in zip(*(mass_at_addresses(x) for x in before))]
        adjoint = [Fraction()] * self.addresses
        if observable:
            for outcome in sorted(set(self.outcomes)):
                back = [v if tag == outcome else Fraction() for v, tag in zip(state, self.outcomes)]
                for j in range(self.queries-1, -1, -1):
                    back = rotation_layer(back, self.layers[j+1], inverse=True)
                    adjoint = [old+extra for old, extra in zip(adjoint, mass_at_addresses(back))]
                    back = apply_oracle(back, marked, self.phase)
        return forward, adjoint


def sparse_proxy(addresses, queries, sparsity, epsilon, observable, weights, read):
    """Return the discovered positive set, genuine bit-query count and restart prefix lengths."""
    if not 0 < epsilon <= 1 or not 0 <= sparsity <= addresses or queries < 0:
        raise ValueError("Invalid approximation or oracle parameters")
    multiplier = ceil((20*queries**2 / epsilon) if observable else (4*queries**2 / epsilon**2))
    known = set()
    seen = set()
    restarts = []
    while len(known) < sparsity and queries:
        weighted = weights(frozenset(known))
        ordered = sorted((x for x in range(addresses) if x not in seen), key=lambda x: (-weighted[x], x))
        found = set()
        cap = multiplier*(sparsity-len(known))
        for prefix, x in enumerate(ordered[:cap], 1):
            seen.add(x)
            if read(x):
                found.add(x)
            if multiplier*len(found) >= prefix:
                known.update(found)
                restarts.append((prefix, len(found)))
                break
        else:
            break
    return frozenset(known), len(seen), restarts


def grover_overlap(mark_count, size, queries):
    """Exact inner product between the blank and marked final Grover states."""
    cosine = 1 - 2*Fraction(mark_count, size)
    earlier, current = Fraction(1), cosine
    if queries == 0:
        return earlier
    for _ in range(1, queries):
        earlier, current = current, 2*cosine*current-earlier
    return current
