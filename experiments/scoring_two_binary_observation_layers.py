"""Exact reference mass of two disjoint layers of binary syndrome tables.

score(k, layers, charts, pins=None) accepts two lists of (scope, mask) tables.
Sites are zero-based. For scope (i,j), bit 2*x[i]+x[j] of the mask indicates
acceptance. A unary uses bit x[i]. Each chart is (weight, odd probability).
Optional additional pins map sites to their specified bits. For example, the
two joint probabilities needed for conditional odds use pins={0:0}, {0:1}.
"""

from fractions import Fraction
from itertools import product
from random import Random


def compile_layers(k, layers, pins):
    if k < 0 or len(layers) != 2:
        raise ValueError("Supply a nonnegative site count and exactly two layers")
    unary = [3] * k
    adjacency = [{} for _ in range(k)]
    for layer in layers:
        used = set()
        for scope, mask in layer:
            if len(scope) not in (1, 2) or len(set(scope)) != len(scope):
                raise ValueError("A table requires one or two distinct sites")
            if any(i not in range(k) or i in used for i in scope):
                raise ValueError("Sites must be present and disjoint within a layer")
            if not isinstance(mask, int) or not 0 <= mask < 1 << (1 << len(scope)):
                raise ValueError("Truth table mask exceeds its scope")
            used.update(scope)
            if len(scope) == 1:
                unary[scope[0]] &= mask
                continue
            i, j = scope
            transposed = (mask & 9) | ((mask & 2) << 1) | ((mask & 4) >> 1)
            adjacency[i][j] = adjacency[i].get(j, 15) & mask
            adjacency[j][i] = adjacency[j].get(i, 15) & transposed
    for i, bit in pins.items():
        if i not in range(k) or bit not in (0, 1):
            raise ValueError("Pin outside the Boolean site range")
        unary[i] &= 1 << bit

    # Visit endpoints before cycle vertices so each component takes one walk.
    roots = [i for i in range(k) if len(adjacency[i]) < 2] + list(range(k))
    seen = set()
    components = []
    for root in roots:
        if root in seen:
            continue
        order = []
        current = root
        while current not in seen:
            order.append(current)
            seen.add(current)
            following = next((j for j in adjacency[current] if j not in seen), None)
            if following is None:
                break
            current = following
        close = adjacency[current].get(root, 15) if len(order) > 2 else 15
        steps = [adjacency[i][j] for i, j in zip(order, order[1:])]
        components.append(([unary[i] for i in order], steps, close))
    return components


def component_mass(allowed, steps, close, odd):
    fields = (1 - odd, odd)
    total = Fraction(0)
    for first in (0, 1):
        if not (allowed[0] >> first) & 1:
            continue
        state = [0, 0]
        state[first] = fields[first]
        for table, unary in zip(steps, allowed[1:]):
            state = [
                fields[b] * sum(state[a] for a in (0, 1) if (table >> (2*a+b)) & 1)
                if (unary >> b) & 1 else 0
                for b in (0, 1)
            ]
        total += sum(state[b] for b in (0, 1) if (close >> (2*b+first)) & 1)
    return total


def score(k, layers, charts, pins=None):
    """Return the normalized reference probability of the two layers and pins."""
    components = compile_layers(k, layers, pins or {})
    total_weight = Fraction(0)
    mass = Fraction(0)
    for weight, odd in charts:
        weight, odd = Fraction(weight), Fraction(odd)
        if weight <= 0 or not 0 <= odd <= 1:
            raise ValueError("Charts require positive weights and probabilities in [0,1]")
        piece = weight
        for allowed, steps, close in components:
            piece *= component_mass(allowed, steps, close, odd)
        mass += piece
        total_weight += weight
    if not total_weight:
        raise ValueError("Supply at least one chart")
    return mass / total_weight


def controls():
    charts = [(7, Fraction(1, 8)), (11, Fraction(2, 19))]
    rng = Random(9725)
    cases = [(0, ([], [])), (5, ([], []))]
    for n in range(2, 9, 2):
        for _ in range(40):
            layers = ([], [])
            for i in range(n):
                layers[i % 2].append(((i, (i+1) % n), rng.randrange(1, 16)))
            cases.append((n, layers))
    for n in range(1, 10):
        for _ in range(18):
            layers = ([], [])
            for layer in layers:
                sites = list(range(n))
                rng.shuffle(sites)
                while sites:
                    size = min(rng.choice((1, 2)), len(sites))
                    scope = tuple(sites.pop() for _ in range(size))
                    if rng.randrange(5):
                        layer.append((scope, rng.randrange(1 << (1 << size))))
            cases.append((n, layers))

    words = 0
    scores = 0
    for n, layers in cases:
        pins_list = [{}, {0: 0}, {0: 1}, {n-1: 1}] if n else [{}]
        expected = [Fraction(0)] * len(pins_list)
        for bits in product((0, 1), repeat=n):
            words += 1
            admissible = True
            for layer in layers:
                for scope, mask in layer:
                    row = 0
                    for i in scope:
                        row = 2*row + bits[i]
                    admissible &= bool(mask & (1 << row))
            if not admissible:
                continue
            s = sum(bits)
            atom = sum(w * p**s * (1-p)**(n-s) for w, p in charts) / 18
            for i, pins in enumerate(pins_list):
                if all(bits[j] == x for j, x in pins.items()):
                    expected[i] += atom
        assert [score(n, layers, charts, pins) for pins in pins_list] == expected
        scores += len(expected)
    print(f"{scores:,} exact reference scores on {len(cases)} pairs of layers and {words:,} assignments.")


if __name__ == "__main__":
    controls()
