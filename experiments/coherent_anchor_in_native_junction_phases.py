"""Integer amplitudes for literal junction phases and fixed retained-anchor paths."""

from fractions import Fraction
from itertools import product

import numpy as np

from check_sat_loss_at_five_row_junctions import literal_masks, print_native


def uniform_state(size, dtype=np.int64):
    return np.ones(size, dtype=dtype), np.zeros(size, dtype=dtype)


def quarter_phase(state, turns):
    real, imag = state
    phase = np.asarray(turns) % 4
    cos = np.array([1, 0, -1, 0], dtype=np.int64)[phase]
    sin = np.array([0, 1, 0, -1], dtype=np.int64)[phase]
    return cos*real - sin*imag, sin*real + cos*imag


def x_mix(state, sites):
    """Apply I-iX at the specified sites, leaving the common normalization implicit."""
    real, imag = state
    for site in sites:
        r = real.reshape(-1, 2, 1 << site)
        i = imag.reshape(-1, 2, 1 << site)
        a, b = r[:, 0].copy(), i[:, 0].copy()
        c, d = r[:, 1].copy(), i[:, 1].copy()
        r[:, 0], i[:, 0] = a+d, b-c
        r[:, 1], i[:, 1] = c+b, d-a
    return real, imag


def source_histogram(state, source_bits):
    real, imag = state
    weights = (real*real + imag*imag).reshape(-1, 1 << source_bits)
    return tuple(map(int, weights.sum(axis=0)))


def normalized(hist):
    return tuple(Fraction(value, sum(hist)) for value in hist)


def literal_loss_table(clause, decorated):
    if sorted(map(abs, clause)) != [1, 2, 3]:
        raise ValueError("the single-clause control uses source sites 1, 2, 3")
    anchor, last, blocks = print_native([clause], decorated)
    words = np.arange(1 << last, dtype=np.int64)
    costs = np.zeros_like(words)
    for pos, neg in literal_masks(blocks[0]):
        costs += ((words & pos) == 0) & ((words & neg) == neg)
    return costs, anchor-1, last


def conditional_loss_table(clause, decorated, anchor_bit):
    """Independent contraction of the loss, with the anchor omitted from the word."""
    if sorted(map(abs, clause)) != [1, 2, 3] or anchor_bit not in (0, 1):
        raise ValueError("expected a bit and a signed permutation of source sites 1, 2, 3")
    n = 16 if decorated else 13
    words = np.arange(1 << n, dtype=np.int64)

    def bit(i):
        return (words >> i) & 1

    cursor = 3
    previous = anchor_bit
    costs = np.zeros_like(words)
    for v in clause:
        truth = bit(abs(v)-1) ^ (v < 0)
        vertex, right, helper = bit(cursor), bit(cursor+1), bit(cursor+2)
        difference = vertex ^ previous
        costs += difference * (2-truth-right) + ((truth | right | helper) == 0)
        cursor += 3
        if decorated:
            costs += (previous == vertex) & (vertex == bit(cursor))
            cursor += 1
        previous = vertex
    assert cursor+1 == n  # The last bit is the free closing pad.
    return costs + (previous == anchor_bit)


def full_clause_circuit(costs, names, angles):
    if not angles:
        raise ValueError("at least one phase layer is required")
    dtype = np.int64 if names*(len(angles)+1) < 63 else object
    state = uniform_state(1 << names, dtype)
    for angle in angles:
        state = x_mix(quarter_phase(state, angle*costs), range(names))
    hist = source_histogram(state, 3)
    assert sum(hist) == 1 << (names*(len(angles)+1))
    return normalized(hist)


def path_circuit(tables, angles):
    """Coherent, dephased and fixed-history source laws of the same literal circuit."""
    if not angles:
        raise ValueError("at least one phase layer is required")
    count = len(tables[0])
    sites = range(count.bit_length()-1)
    dtype = np.int64 if (len(sites)+1)*(len(angles)+1) < 63 else object
    accum = [(np.zeros(count, dtype=dtype), np.zeros(count, dtype=dtype)) for _ in range(2)]
    dephased = [0] * 8
    fixed = []
    for path in product(range(2), repeat=len(angles)):
        state = uniform_state(count, dtype)
        for layer, (anchor, angle) in enumerate(zip(path, angles)):
            state = x_mix(quarter_phase(state, angle*tables[anchor]), sites)
            if layer and anchor != path[layer-1]:
                state = quarter_phase(state, -1)
        group = accum[path[-1]]
        group[0][:] += state[0]
        group[1][:] += state[1]
        hist = source_histogram(state, 3)
        fixed.append(normalized(hist))
        dephased = [u+v for u, v in zip(dephased, hist)]
    totals = [sum(entry) for entry in zip(*(source_histogram(s, 3) for s in accum))]
    assert sum(totals) == sum(dephased)
    return normalized(totals), normalized(dephased), fixed
