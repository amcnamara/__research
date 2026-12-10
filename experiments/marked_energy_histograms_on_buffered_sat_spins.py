"""Enumerate all energy levels by marked integer evaluations at a carry-free radix."""

from collections import Counter
from functools import cache
from itertools import product

import networkx as nx

from check_original_vertices_after_uniform_planar_sat_buffer_sampling import local_prices
from contracting_clean_phases_in_buffered_planar_sat import fill_order
from synthesizing_pauli_clause_updates import parity


@cache
def packed_edge(field, a, b, mark, bits):
    # Shift each factor locally, so all radix exponents are nonnegative.
    degree_shift = 12 + 4*field.bit_count()
    counts = Counter()
    for x, energy in enumerate(local_prices(field,a,b)):
        counts[degree_shift + energy] += -1 if parity(x & mark) else 1
    return sum(c << (bits*degree) for degree, c in counts.items())


def sum_factors(factors, order):
    for v in order:
        touched = [(s,t) for s,t in factors if v in s]
        factors = [(s,t) for s,t in factors if v not in s]
        rest = tuple(sorted({u for scope,_ in touched for u in scope if u != v}))
        bag = (v, *rest)
        tables = [(tuple(bag.index(u) for u in scope), t) for scope,t in touched]
        reduced = {}
        for values in product((0,1),repeat=len(rest)):
            result = 0
            for bit in (0,1):
                state = (bit, *values)
                term = 1
                for positions, t in tables:
                    term *= t[tuple(state[i] for i in positions)]
                result += term
            reduced[values] = result
        factors.append((rest,reduced))
    total = 1
    for scope, t in factors:
        if scope:
            raise ArithmeticError("incomplete exact energy elimination")
        total *= t[()]
    return total


def sector_histograms(law, columns, rank):
    """Return a complete logical energy histogram at every attainable syndrome."""
    graph = nx.Graph()
    graph.add_nodes_from(range(law.n))
    graph.add_edges_from(law.ends)
    order, width = fill_order(graph)
    if len(columns) != law.N or any(c < 0 or c.bit_length() > rank for c in columns):
        raise ValueError("bad logical character columns")
    bits = law.N+1
    evaluations = []
    for dual in range(1 << rank):
        marked = sum(parity(dual & col) << i for i,col in enumerate(columns))
        factors = []
        for i in range(law.n):
            shift = 1+4*((law.field >> i)&1)
            factors.append(((i,), {(0,): 1 << (bits*shift), (1,): -1 if (marked >> i)&1 else 1}))
        for j, ends in enumerate(law.ends):
            start = law.n+12*j
            field = (law.field >> start) & 4095
            mark = (marked >> start) & 4095
            factors.append((ends, {state: packed_edge(field, *state, mark, bits)
                                   for state in product((0,1),repeat=2)}))
        evaluations.append(sum_factors(factors, order))
    for j in range(rank):
        step = 1 << j
        for i in range(1 << rank):
            if not i & step:
                a, b = evaluations[i], evaluations[i+step]
                evaluations[i], evaluations[i+step] = a+b, a-b
    mask = (1 << bits)-1
    shift = law.N + 4*law.field.bit_count()
    histograms = []
    for value in evaluations:
        if value < 0 or value % (1 << rank):
            raise ArithmeticError("nonintegral marked parity mass")
        value >>= rank
        history = {}
        energy = -shift
        while value:
            ways = value & mask
            if ways:
                history[energy] = ways
            value >>= bits
            energy += 1
        histograms.append(history)
    if sum(sum(hist.values()) for hist in histograms) != (1 << law.N):
        raise ArithmeticError("marked histograms lost logical words")
    return histograms, width
