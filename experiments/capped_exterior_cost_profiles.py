"""Exact distributions of minimum binary-clause costs, with literal witness backtraces."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import prod

from minimizing_planar_fano_bands import Factor, eliminate


def elimination_scopes(sites, pairs, width, order):
    neighbors = {v: set() for v in sites}
    pending = defaultdict(set)
    scopes = []
    for i, pair in enumerate(pairs):
        a, b = sorted(map(abs, pair))
        neighbors[a].add(b)
        neighbors[b].add(a)
        pending[a].add(i)
        pending[b].add(i)
        scopes.append((a, b))
    order = None if order is None else tuple(order)
    if order is not None and (len(order) != len(sites) or set(order) != set(sites)):
        raise ValueError("the elimination order must contain every exterior site once")
    steps = []
    for j in range(len(sites)):
        v = min(neighbors, key=lambda u: (len(neighbors[u]), u)) if order is None else order[j]
        adjacent = sorted(neighbors.pop(v))
        if len(adjacent) > width:
            raise ValueError("exterior elimination exceeds the specified width")
        bag = tuple(sorted([v, *adjacent]))
        children = sorted(pending.pop(v))
        inputs = [(i, tuple(bag.index(u) for u in scopes[i])) for i in children]
        steps.append((v, len(bag), inputs, tuple(bag.index(u) for u in adjacent)))
        for u in adjacent:
            pending[u].difference_update(children)
            pending[u].add(len(scopes))
            neighbors[u].remove(v)
        for a, b in combinations(adjacent, 2):
            neighbors[a].add(b)
            neighbors[b].add(a)
        scopes.append(tuple(adjacent))
    if not steps or any(not out for _, _, _, out in steps[:-1]):
        raise ValueError("the elimination law takes one connected exterior component")
    return steps


def interpolate(values, active):
    for q in active:
        if q == 0 or q == 1:
            values = values[int(q)::2]
        else:
            a, b = q.numerator, q.denominator
            values = [(b-a)*u+a*v for u, v in zip(values[::2], values[1::2])]
    return Fraction(values[0], prod(q.denominator for q in active))


class EnumeratedCosts:
    def __init__(self, sites, pairs, ceiling):
        self.sites = tuple(sites)
        positions = {v: i for i, v in enumerate(sites)}
        demands = {}
        for bits in product((0, 1), repeat=len(sites)):
            mask = sum(1 << i for i, pair in enumerate(pairs)
                       if all(bits[positions[abs(v)]] == (v < 0) for v in pair))
            demands.setdefault(mask, bits)
        self.demands = demands
        self.costs = [min((z & d).bit_count() for d in demands) for z in range(1 << len(pairs))]
        self.bad = bytes(v > ceiling for v in self.costs)

    def probability(self, active):
        return interpolate(self.bad, active)

    def minimum(self, active):
        mask = sum(int(b) << i for i, b in enumerate(active))
        d = min(self.demands, key=lambda row: (row & mask).bit_count())
        return self.costs[mask], dict(zip(self.sites, self.demands[d]))


def restrictions(size, positions):
    return tuple(sum(((z >> p) & 1) << i for i, p in enumerate(positions)) for z in range(1 << size))


class EliminatedCosts:
    def __init__(self, sites, pairs, width, order, ceiling):
        self.cap = ceiling+1
        self.pairs = tuple(tuple(sorted(pair, key=abs)) for pair in pairs)
        self.leaves = []
        self.factors = []
        for a, b in self.pairs:
            false = int(a < 0) + 2*int(b < 0)
            self.leaves.append(tuple(int(z == false) for z in range(4)))
            self.factors.append(Factor((abs(a), abs(b)), {
                (x, y): int(x == (a < 0) and y == (b < 0)) for x, y in product((0, 1), repeat=2)}))
        layout = elimination_scopes(sites, pairs, width, order)
        self.order = [v for v, _, _, _ in layout]
        self.steps = []
        for _, size, inputs, remaining in layout:
            incoming = [(i, restrictions(size, positions)) for i, positions in inputs]
            groups = [[] for _ in range(1 << len(remaining))]
            for z, sub in enumerate(restrictions(size, remaining)):
                groups[sub].append(z)
            self.steps.append((size, incoming, groups))

    def probability(self, active):
        laws = []
        for leaf, q in zip(self.leaves, active, strict=True):
            law = {}
            if q != 1:
                law[(0, 0, 0, 0)] = q.denominator-q.numerator
            if q:
                law[leaf] = q.numerator
            laws.append(law)
        for size, incoming, groups in self.steps:
            joint = {(0,)*(1 << size): 1}
            for i, expand in incoming:
                combined = Counter()
                for left, u in joint.items():
                    for right, v in laws[i].items():
                        value = tuple(min(self.cap, cost+right[j]) for cost, j in zip(left, expand))
                        combined[value] += u*v
                joint = combined
            projected = Counter()
            for values, weight in joint.items():
                profile = tuple(min(values[z] for z in group) for group in groups)
                projected[profile] += weight
            laws.append(projected)
        return Fraction(laws[-1].get((self.cap,), 0), prod(q.denominator for q in active))

    def minimum(self, active):
        selected = [factor for bit, factor in zip(active, self.factors, strict=True) if bit]
        value, word, _ = eliminate(selected, self.order)
        return value, word
