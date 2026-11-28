"""Certified cold masses from ordered windows of a supplied literal private cycle."""

from fractions import Fraction
from itertools import product

import networkx as nx

from counted_boundaries_on_a_private_clause_cycle import BITS, IDENTITY, matrix_product
from planar_cold_clause_partition import COLD


def split_cycle(law, stride=22):
    """Drop a cheapest residue class, charging rows with multiplicity."""
    if type(stride) is not int or stride < 1:
        raise ValueError("use a positive integer stride")
    n = len(law.transfers)
    if n < stride:
        return (), [tuple(range(n))], 0
    costs = [len(f.packet.rows) for f in law.transfers]
    offset = min(range(stride), key=lambda j: sum(costs[j::stride]))
    cuts = tuple(range(offset, n, stride))
    windows = []
    for start, end in zip(cuts, (*cuts[1:], cuts[0] + n)):
        windows.append(tuple(i % n for i in range(start + 1, end)))
    return cuts, windows, sum(costs[i] for i in cuts)


def native_tables(law):
    """Sum the literal helper fillings at fixed boundary difference and state bits."""
    return [tuple(tuple(sum(COLD ** v for v in f.costs[0, b, left, right])
                        for left, right in product(BITS, repeat=2))
                  for b in BITS)
            for f in law.transfers]


def window_mass(tables, sites, bits, closed=False):
    m = IDENTITY
    for i, b in zip(sites, bits, strict=True):
        m = matrix_product(m, tables[i][b])
    return m[0] + m[3] if closed else sum(m)


def cut_helper_factor(law, cuts):
    return 1 << sum(len(law.transfers[i].packet.helpers) for i in cuts)


def conditional_interval(law, boundary, stride=22):
    if len(boundary) != len(law.transfers) or any(b not in BITS for b in boundary):
        raise ValueError("expected one difference bit per packet in cycle order")
    cuts, windows, deleted = split_cycle(law, stride)
    tables = native_tables(law)
    upper = cut_helper_factor(law, cuts)
    for sites in windows:
        upper *= window_mass(tables, sites, [boundary[i] for i in sites], not cuts)
    return COLD ** deleted * upper, upper


def block_partition_interval(law, stride=22):
    """Combine window marginals only after certifying independence on the actual core."""
    cuts, windows, deleted = split_cycle(law, stride)
    tables = native_tables(law)
    graph = nx.Graph()
    for scope in law.core.terms:
        graph.add_edge(*((0, scope[0]) if len(scope) == 1 else scope))
    blocks = {tuple(sorted(edge)): j for j, block in
              enumerate(nx.biconnected_component_edges(graph)) for edge in block}
    edge_index = {edge: i for i, edge in enumerate(law.core.edges)}
    marks = [tuple(sorted(f.packet.edge)) for f in law.transfers]
    used = {}
    for j, sites in enumerate(windows):
        for i in sites:
            if used.setdefault(blocks[marks[i]], j) != j:
                raise ValueError("two windows touch the same core cycle block")
    core_z = law.core.partition(COLD)
    upper = core_z * cut_helper_factor(law, cuts)
    for sites in windows:
        if len({blocks[marks[i]] for i in sites}) == len(sites):
            # Independent marked differences can be integrated before multiplication.
            m = IDENTITY
            for i in sites:
                one = law.core.partition(COLD, pins={edge_index[marks[i]]: 1}) / core_z
                avg = tuple((1 - one) * a + one * b
                            for a, b in zip(*tables[i]))
                m = matrix_product(m, avg)
            upper *= m[0] + m[3] if not cuts else sum(m)
            continue
        weighted = Fraction(0)
        for bits in product(BITS, repeat=len(sites)):
            pins = {edge_index[marks[i]]: b for i, b in zip(sites, bits)}
            weighted += law.core.partition(COLD, pins=pins) * window_mass(
                tables, sites, bits, not cuts)
        upper *= weighted / core_z
    return COLD ** deleted * upper, upper
