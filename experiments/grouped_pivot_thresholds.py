"""Prefix couplings of actual joint minimum-loss events on named pivot bits."""

from fractions import Fraction

from capped_exterior_cost_profiles import EnumeratedCosts
from resampling_whole_exterior_failures import coin


class GroupedThreshold:
    def __init__(self, components, ceiling, prior, order):
        self.order = tuple(order)
        self.ceiling = ceiling
        if type(ceiling) is not int or ceiling < 0:
            raise ValueError("a block ceiling must be a nonnegative integer")
        components = [tuple(rows) for rows in components]
        sites_seen = set()
        names = {abs(p) for rows in components for p, _, _ in rows}
        if set(self.order) != names or len(self.order) != len(names):
            raise ValueError("the prefix order must contain every named block pivot once")
        self.q = tuple(Fraction(prior[p]) for p in self.order)
        if any(not 0 < q < 1 for q in self.q):
            raise ValueError("the block prior must have full support")
        indices = {p: i for i, p in enumerate(self.order)}
        self.locals = []
        costs = [0] * (1 << len(names))
        for rows in components:
            contacts = tuple(p for p, _, _ in rows)
            sites = sorted({abs(v) for _, a, b in rows for v in (a, b)})
            if not sites or sites_seen.intersection(sites) or names.intersection(sites):
                raise ValueError("use disjoint exterior components and distinct pivot and exterior sites")
            sites_seen.update(sites)
            law = EnumeratedCosts(sites, [(a, b) for _, a, b in rows], ceiling)
            locations = [(indices[abs(p)], p < 0) for p in contacts]
            for z in range(len(costs)):
                mask = sum(1 << j for j, (i, bit) in enumerate(locations) if (z >> i & 1) == bit)
                costs[z] += law.costs[mask]
            self.locals.append((contacts, law))
        self.costs = tuple(costs)
        self.levels = [None] * (len(names)+1)
        self.levels[-1] = tuple(int(cost > ceiling) for cost in costs)
        self.increases = set()
        self.flips_into = set()
        for i in reversed(range(len(names))):
            p, stride, q = self.order[i], 1 << i, self.q[i]
            below = self.levels[i+1]
            self.levels[i] = tuple((1-q)*a+q*b for a, b in zip(below[:stride], below[stride:]))
            for a, b in zip(below[:stride], below[stride:]):
                if a != b:
                    self.flips_into.add((p, int(a > b)))
            for z, a in enumerate(self.levels[-1]):
                if not z & stride:
                    b = self.levels[-1][z | stride]
                    if a != b:
                        self.increases.add((p, int(b > a)))
        self.mass = self.levels[0][0]

    def adjacent(self, other):
        return bool(self.flips_into & other.increases or other.flips_into & self.increases)

    def retentions(self, word):
        z = sum(word[p] << i for i, p in enumerate(self.order))
        if not self.levels[-1][z]:
            raise ValueError("the supplied named boundary must fail")
        prefix = 0
        for i, p in enumerate(self.order):
            before = self.levels[i][prefix]
            prefix |= z & (1 << i)
            yield p, min(Fraction(1), Fraction(before, self.levels[i+1][prefix]))

    def resample(self, word, rng):
        for p, keep in self.retentions(word):
            if not coin(keep, rng):
                word[p] ^= 1

    def complete(self, pivots):
        word, loss = dict(pivots), 0
        for contacts, law in self.locals:
            score, exterior = law.minimum([pivots[abs(p)] == (p < 0) for p in contacts])
            loss += score
            word.update(exterior)
        return loss, word
