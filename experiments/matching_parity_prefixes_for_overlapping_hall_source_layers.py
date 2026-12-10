"""Acquire clock prefix parities from two partitions into at-most-ternary Boolean factors."""

from functools import lru_cache
from itertools import product

from prefix_parities_from_overlapping_terms_and_decomposable_circuits import named_word, prefix_cylinders


def edge(rows, a, b):
    rows[a] |= 1 << b
    rows[b] |= 1 << a


def determinant(rows, removed=0):
    """Parity of perfect matchings after deleting the marked graph vertices."""
    alive = ((1 << len(rows))-1) ^ removed
    if alive.bit_count() % 2:
        return 0
    basis = {}
    remaining = alive
    while remaining:
        bit = remaining & -remaining
        remaining ^= bit
        vector = rows[bit.bit_length()-1] & alive
        while vector:
            pivot = vector.bit_length()-1
            if pivot not in basis:
                basis[pivot] = vector
                break
            vector ^= basis[pivot]
        if not vector:
            return 0
    return 1


def parity_parts(arity, table):
    if not 0 <= arity <= 3 or not 0 <= table < 1 << (1 << arity):
        raise ValueError("A local relation needs a truth table on at most three ports")
    even = sum(1 << x for x in range(1 << arity) if x.bit_count() % 2 == 0)
    return tuple(v for v in (table & even, table & ~even) if v)


@lru_cache(maxsize=512)
def local_gadget(arity, table):
    parts = parity_parts(arity, table)
    ports = list(range(arity))
    if not parts:
        return tuple([0]*(arity+1)), tuple(ports)  # An isolated internal vertex kills every entry.
    if len(parts) != 1:
        raise ValueError("The local signature has both parities")
    y = (table & -table).bit_length()-1
    rows = [0]*arity
    for i in range(arity):
        for j in range(i):
            if table >> (y ^ (1 << i) ^ (1 << j)) & 1:
                edge(rows, i, j)
    for i in range(arity):
        if not y >> i & 1:
            ports[i] = len(rows)
            rows.append(0)
            edge(rows, i, ports[i])
    return tuple(rows), tuple(ports)


class MatchingChart:
    def __init__(self, width, factors, pieces):
        rows = []
        at = [[] for _ in range(width)]
        for (sites, _), piece in zip(factors, pieces, strict=True):
            local, ports = local_gadget(len(sites), piece)
            offset = len(rows)
            rows.extend(value << offset for value in local)
            for site, term in zip(sites, ports, strict=True):
                at[site].append(offset+term)
        self.internal = tuple(rows)
        self.bridges = tuple((a, b) for a, b in at)

    def pinned(self, fixed, values):
        rows = list(self.internal)
        removed = 0
        for i, (a, b) in enumerate(self.bridges):
            if fixed >> i & 1:
                if values >> i & 1:
                    removed |= (1 << a) | (1 << b)
            else:
                edge(rows, a, b)
        return determinant(rows, removed)


class TypedLayerSelector:
    """Each variable has one port per layer; local input bit zero is the first listed port."""

    def __init__(self, width, left, right, *, mixed_cap=0):
        if width < 0 or mixed_cap < 0:
            raise ValueError("Invalid dimensions or mixed-factor budget")
        self.width = width
        layers = tuple(tuple((tuple(sites), table) for sites, table in layer) for layer in (left, right))
        for layer in layers:
            used = sorted(site for sites, _ in layer for site in sites)
            if used != list(range(width)):
                raise ValueError("Every clock bit must have exactly one port in each layer")
        self.factors = layers[0]+layers[1]
        alternatives = [parity_parts(len(sites), table) for sites, table in self.factors]
        self.mixed = sum(len(parts) == 2 for parts in alternatives)
        self.patterns = []
        for sites, table in self.factors:
            scope = sum(1 << s for s in sites)
            valid = tuple(sum(((x >> i) & 1) << s for i, s in enumerate(sites))
                          for x in range(1 << len(sites)) if table >> x & 1)
            self.patterns.append((scope, valid))
        if not all(alternatives):
            self.charts = ()
            return
        if self.mixed > mixed_cap:
            raise ValueError("The source exceeds its mixed-parity budget")
        self.charts = tuple(MatchingChart(width, self.factors, choices)
                            for choices in product(*alternatives))

    def value(self, address):
        if not 0 <= address < 1 << self.width:
            raise ValueError("Clock address outside the source")
        for sites, table in self.factors:
            local = sum(((address >> site) & 1) << j for j, site in enumerate(sites))
            if not table >> local & 1:
                return 0
        return 1

    def cylinder(self, fixed, values):
        if not 0 <= fixed < 1 << self.width or values < 0 or values & ~fixed:
            raise ValueError("Invalid partial clock assignment")
        for scope, patterns in self.patterns:
            local = scope & fixed
            if not any((p ^ values) & local == 0 for p in patterns):
                return 0
        result = 0
        for chart in self.charts:
            result ^= chart.pinned(fixed, values)
        return result

    def prefix(self, stop):
        result = 0
        for fixed, values in prefix_cylinders(self.width, stop):
            result ^= self.cylinder(fixed, values)
        return result

    def physical_word(self, *, extra=None):
        return named_word(self.width, self.value, self.prefix, extra=extra)
