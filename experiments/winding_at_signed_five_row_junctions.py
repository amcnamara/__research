"""Exact full native sampling on certified signed five-row triples of incidence at most two."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import gcd, prod
from random import SystemRandom

from check_sat_loss_at_five_row_junctions import local_weight
from parity_scores_at_five_row_junctions import COLD, thermal_table
from perfect_fano_winding import exact_boundary, exact_choice, integer_weights
from thermal_fano_exterior_sampling import ceil_log2
from thermal_fano_released_ports import TableLaw, ternary_products


BITS = (0, 1)
TRIPLES = tuple(product(BITS, repeat=3))


def signed_groups(clauses):
    groups = defaultdict(Counter)
    for row in clauses:
        scope = tuple(sorted(map(abs, row)))
        if len(scope) != 3 or len(set(scope)) != 3 or not scope[0]:
            raise ValueError("expected proper source triples")
        corner = tuple(int(-v in row) for v in scope)
        groups[scope][corner] += 1
    return groups


def corner_table(counts, hs):
    return {x: prod(hs[sum(a != b for a, b in zip(x, c))]**k for c, k in counts.items())
            for x in TRIPLES}


def complement_counts(counts):
    return tuple(counts.get(x, 0)+counts.get(tuple(1-b for b in x), 0)
                 for x in TRIPLES if x[0] == 0)


def floor_log2(q):
    k = q.numerator.bit_length()-q.denominator.bit_length()
    return k-int(q < F(2)**k)


def odds_interval(table, pos):
    odds = []
    for x, w in table.items():
        if not x[pos]:
            other = x[:pos]+(1,)+x[pos+1:]
            odds.append(F(table[other])/w)
    return min(odds), max(odds)


def balanced_tables(tables):
    """Move opposite dyadic unary fields across each shared spin without changing coherent weights."""
    endpoints = defaultdict(list)
    exponents = [dict() for _ in tables]
    for i, (scope, table) in enumerate(tables):
        for j, variable in enumerate(scope):
            endpoints[variable].append((i, j, odds_interval(table, j)))
    bound = 0
    for sites in endpoints.values():
        if len(sites) == 1:
            _, _, (low, high) = sites[0]
        elif len(sites) == 2:
            (i, j, (lo, hi)), (k, l, (lo2, hi2)) = sites
            low, high = min(lo, 1/hi2), max(hi, 1/lo2)
            d = -(floor_log2(low*high)//2)
            exponents[i][j], exponents[k][l] = d, -d
            low, high = low*F(2)**d, high*F(2)**d
        else:
            raise ValueError("a free source spin may meet at most two distinct triples")
        bound = max(bound, ceil_log2(max(high, 1/low)))
    primitive, scale = [], F(1)
    for (scope, table), shifts in zip(tables, exponents):
        keys = list(table)
        values = [table[x]*F(2)**sum(d*x[j] for j, d in shifts.items()) for x in keys]
        ints = integer_weights(values)
        common = gcd(*ints)
        normalized = [F(v//common) for v in ints]
        scale *= values[0]/normalized[0]
        primitive.append((scope, dict(zip(keys, normalized))))
    return primitive, scale, bound


@cache
def difference_weights(truth, t, decorated):
    return tuple(t**(sum(b) % 2 == 0)*prod(local_weight(a, d, t, decorated)
                                            for a, d in zip(truth, b)) for b in TRIPLES)


@cache
def helper_weights(a, d, t):
    return tuple(t**(d*(1-a)+d*(1-r)+int(a == r == z == 0)) for r, z in product(BITS, repeat=2))


class WindingJunctions:
    def __init__(self, clauses, decorated=False, pins=None, t=COLD):
        self.clauses = tuple(tuple(row) for row in clauses)
        self.decorated, self.t = decorated, F(t)
        if not self.clauses or not 0 < self.t < 1:
            raise ValueError("expected nonempty source and activity strictly between zero and one")
        groups = signed_groups(self.clauses)
        self.names = {v for scope in groups for v in scope}
        self.pins = {} if pins is None else dict(pins)
        if not self.pins.keys() <= self.names or any(b not in BITS for b in self.pins.values()):
            raise ValueError("expected Boolean pins on named source variables")
        hs = thermal_table(decorated, self.t)
        tables = []
        for scope, counts in sorted(groups.items()):
            table = corner_table(counts, hs)
            free = tuple(i for i, v in enumerate(scope) if v not in self.pins)
            if len(free) == 3:
                products = ternary_products(table)
                if 2*max(products) > sum(products):
                    raise ValueError(f"complementary product exceeds the other three on {scope}")
            entries = {tuple(x[i] for i in free): w for x, w in table.items()
                       if all(x[i] == self.pins[v] for i, v in enumerate(scope) if v in self.pins)}
            tables.append((tuple(scope[i] for i in free), entries))
        primitive, self.scale, self.flip_bits = balanced_tables(tables)
        n = len(self.names)-len(self.pins)
        g = max(1, (self.flip_bits+2)//3)
        energy = (2*n*self.flip_bits+g-1)//g
        self.boundary = TableLaw(primitive, {}, F(1, 1 << g), energy)

    def relative_partition(self, epsilon, failure, rng=None):
        boundary = self.boundary.relative_partition(epsilon, failure, rng)
        return (1 << (len(self.clauses)+1))*self.scale*boundary

    def sample_exact(self, rng=None):
        rng = SystemRandom() if rng is None else rng
        sources = self.pins | exact_boundary(self.boundary, rng)
        return self.complete(sources, rng)

    def complete(self, sources, rng):
        if any(sources.get(v) != b for v, b in self.pins.items()):
            raise ValueError("the source assignment violates a supplied pin")
        return complete_source_word(self.clauses, self.decorated, self.t, sources, rng)


def complete_source_word(clauses, decorated, t, sources, rng, *, anchor=None):
    """Draw every native path, private helper, retained decoration and pad given the named sources."""
    names = {abs(v) for row in clauses for v in row}
    if set(sources) != names or any(b not in BITS for b in sources.values()):
        raise ValueError("expected a Boolean value for each source junction")
    word = dict(sources)
    cursor = max(sources)+1
    if anchor is not None and anchor not in BITS:
        raise ValueError("expected a Boolean shared anchor")
    root = word[cursor] = rng.randrange(2) if anchor is None else anchor
    for row in clauses:
        truth = tuple(sources[abs(lit)] ^ (lit < 0) for lit in row)
        diffs = exact_choice(TRIPLES, difference_weights(truth, t, decorated), rng)
        v = root
        for a, d in zip(truth, diffs):
            nxt = v ^ d
            pair = exact_choice(tuple(product(BITS, repeat=2)), helper_weights(a, d, t), rng)
            word[cursor+1], word[cursor+2], word[cursor+3] = nxt, pair[0], pair[1]
            cursor += 3
            if decorated:
                cursor += 1
                word[cursor] = exact_choice(BITS, [t**(v == nxt == y) for y in BITS], rng)
            v = nxt
        cursor += 1
        word[cursor] = rng.randrange(2)
    return word
