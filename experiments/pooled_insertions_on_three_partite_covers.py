"""Exact new-triple budgets for reusable parents and direct fair-mask donors."""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb

from bounded_parent_exchanges_on_three_partite_covers import supported


def gap(active, donors, scale):
    return int(active not in donors)+scale*max(0, min(donors)-active, active-max(donors))


def missing_triples(target, parents):
    union = 0
    for p in parents:
        union |= p
    return (target & ~union).bit_count()


class PooledCoverAssembly:
    """Price first columns and synthesize exact outputs at the full closure threshold."""

    def __init__(self, family, arity):
        r, s = family.r, family.marks
        if not 2 <= arity < r:
            raise ValueError("expected a parent cap between two and r-1")
        self.family, self.arity = family, arity
        self.positions = Counter()
        self.bank = family.bank()
        self.unmarked = {}
        self.zero_marked = None
        endpoints = set()
        balance = Counter()
        for scope in family.checks:
            row = tuple(v//r for v in scope)
            col = tuple(v % r for v in scope)
            endpoints.update((row[0], row[-1]))
            at = tuple(row.index(i) for i in range(r))+tuple(col.index(i) for i in range(r))
            self.positions[at] += 1
            for i, j in enumerate(col):
                balance[row, j, i] += 1
        row_orders = {row for row, _, _ in balance}
        if any(len({balance[row, col, i] for i in range(r)}) != 1
               for row in row_orders for col in range(r)):
            raise ValueError("expected column shifts balanced within each row order")
        if len(endpoints) <= arity:
            parents = tuple(sorted(endpoints))+tuple(i for i in range(r) if i not in endpoints)[:arity-len(endpoints)]
            self.first_pool = self.mark_pool = parents
            self.first_cost = len(family.checks)*(r-arity)//r
            self.mark_cost = self.first_cost+(r-arity)*(2+2*s)
        else:
            self.first_cost, self.first_pool = min(
                (self.grid_cost(r, pool), pool) for pool in combinations(range(r), arity))
            self.mark_cost, self.mark_pool = min(
                (self.grid_cost(2*r-1, pool)+(r-sum(v < r for v in pool))*(2+2*s), pool)
                for pool in combinations(range(2*r-1), arity))
        self.threshold = max(self.first_cost, self.mark_cost)

    def grid_cost(self, target, parents):
        return sum(n*gap(at[target], tuple(at[p] for p in parents), 5)
                   for at, n in self.positions.items())

    def unmarked_column(self, j):
        if not 0 <= j < self.family.r-1:
            raise ValueError("expected an unmarked column")
        if j not in self.unmarked:
            word = self.family.unrank(self.family.first_column+j)
            if missing_triples(word, [self.bank[2*i] for i in self.first_pool]) != self.first_cost:
                raise ValueError("the unmarked assembly disagrees with its insertion certificate")
            self.unmarked[j] = word
        return self.unmarked[j]

    def first_marked(self):
        if self.zero_marked is None:
            r = self.family.r
            pool = [self.bank[2*j] if j < r else self.unmarked_column(j-r) for j in self.mark_pool]
            word = self.family.unrank(self.family.first_column+r-1)
            if missing_triples(word, pool) != self.mark_cost:
                raise ValueError("the marked assembly disagrees with its insertion certificate")
            self.zero_marked = word
        return self.zero_marked

    def realize(self, index):
        family = self.family
        kind, j, flags = family.address(index)
        if kind == "row":
            return family.from_bank(index, self.bank)
        if j < family.r-1:
            return self.unmarked_column(j)
        current = self.first_marked()
        prefix = 0
        for i in range(family.r):
            shift = i*family.marks
            digits = (flags >> shift) % family.bank_size
            if digits:
                parent = family.from_bank(i*family.bank_size+digits, self.bank)
                prefix |= digits << shift
                child = family.unrank(family.first_column+j+prefix)
                if not supported(child, (current, parent)):
                    raise ValueError("zero-insertion import of the fixed row marks failed")
                current = child
        return current

    def uniform(self, rng):
        return self.realize(rng.randrange(self.family.count))


def fair_arrival_bound(checks, rows, arity, samples, insertions=0, targets=1):
    """Union bound for a first target sector from stored fair masks and legal parents."""
    if checks % rows or not 1 <= arity < rows or min(samples, insertions) < 0:
        raise ValueError("expected balanced checks, subthreshold arity and nonnegative budgets")
    if insertions >= (rows-arity)*checks//rows:
        return Fraction(1)
    total = Fraction(0)
    for d in range(1, min(samples, arity)+1):
        n = (rows-arity+d)*checks//rows
        covered = (1 << d)-1
        numerator = sum(comb(n, j)*covered**(n-j) for j in range(min(insertions, n)+1))
        tail = Fraction(numerator, 1 << (d*n))
        total += comb(samples, d)*comb(rows, arity-d)*tail
    return min(Fraction(1), targets*total)


def uniform_from_fair(family, arity, rng):
    """Draw independent arbitrary raw donors and retain the target only inside their union."""
    if arity < 1:
        raise ValueError("at least one donor is required")
    target = family.unrank(rng.randrange(family.count))
    calls = 0
    while True:
        union = 0
        for _ in range(arity):
            union |= rng.getrandbits(family.source.names)
            calls += 1
        if target & ~union == 0:
            return target, calls
