"""Propose one parity from a sequence of partial assignments.

Each accepted reset makes every clause it touches true. Unit propagation
from at most k pins must derive all of its values. The choice of pins is
unrestricted. In particular, a schedule may delete a large part of the
formula before finding the reset that matters.
"""
from collections import Counter, defaultdict, deque
from itertools import combinations, product

from adding_binary_indicators_before_choosing_the_public_bit import shorten


class Indexed:
    def __init__(self, clauses):
        self.clauses = clauses
        self.at = defaultdict(list)
        for c in clauses:
            for v in c:
                self.at[v].append(c)

    def closure(self, pins):
        """Try signed pins. Return unit closure or None on conflict."""
        todo = deque(pins)
        fixed = set()
        while todo:
            u = todo.popleft()
            if -u in fixed:
                return
            if u in fixed:
                continue
            fixed.add(u)
            for c in self.at[-u]:
                if not fixed.isdisjoint(c):
                    continue
                unassigned = [v for v in c if -v not in fixed]
                if not unassigned:
                    return
                if len(unassigned) == 1:
                    todo.append(unassigned[0])
        return frozenset(fixed)

    def reset(self, pins):
        """Try the unit closure as an autarky."""
        fixed = self.closure(pins)
        if fixed and all(not fixed.isdisjoint(c)
                         for u in fixed for c in self.at[-u]):
            return fixed

    def frequent(self, threshold):
        counts = Counter(pair for c in self.clauses if len(c) == 3
                         for pair in combinations(c, 2))
        for (u,v),hits in counts.most_common():
            if hits < threshold:
                return
            yield (-u,-v)


def trials(live, k):
    for j in range(1, min(len(live), k) + 1):
        for names in combinations(sorted(live), j):
            for signs in product((1,-1), repeat=j):
                yield tuple(v*b for v,b in zip(names, signs))


class Plan:
    def __init__(self, n, live, clauses, k):
        assert k > 0 and all(2 <= len(c) <= 3 for c in clauses)
        self.k = k
        self.n = n
        self.live = set(live)
        self.clauses = set(clauses)
        self.removed = set()
        self.groups = [set() for _ in range(k)]
        self.steps = []

    def batch(self, index, attempts, first=False):
        """Check disjoint resets on one formula, then delete the union."""
        gone = set()
        for pins in attempts:
            assert 1 <= len(pins) <= self.k
            forced = index.reset(pins)
            if not forced:
                continue
            domain = set(map(abs, forced))
            if not gone.isdisjoint(domain):
                continue
            assert domain <= self.live
            gone.update(domain)
            self.steps.append((pins, forced))
            for part,v in zip(self.groups, pins):
                part.add(abs(v))
            if first:
                break
        if gone:
            self.clauses = {c for c in self.clauses if gone.isdisjoint(map(abs,c))}
            self.live -= gone
            self.removed |= gone
        return len(gone)

    def finish(self):
        while self.live:
            index = Indexed(self.clauses)
            if not self.batch(index, trials(self.live,self.k), first=True):
                break
        return self

    def choose(self, bits, remaining=None):
        """Return an ordinary subset of raw positions, including on failure.

        remaining(live,clauses) can supply a parity on the residual.
        bits(k) returns k fair bits. The call count is bounded.
        """
        def fair(sites):
            value = bits(len(sites))
            # Avoid a full-width shift per bit on large layouts.
            data = value.to_bytes((len(sites) + 7)//8, 'little')
            return {v for j,v in enumerate(sorted(sites)) if data[j//8]>>(j%8)&1}

        lane = 1 if self.k == 1 else bits(self.k)
        result = fair(self.live) if remaining is None else remaining(self.live, self.clauses)
        assert result <= self.live
        if not lane:
            return result | fair(self.removed)
        return result.union(*(s for j,s in enumerate(self.groups) if lane>>j&1))


def prepare(n, rows, k=2):
    binary, triples = shorten(rows)
    return Plan(n, range(1,n+1), binary|triples, k)


def choose(n, rows, bits, k=2):
    plan = prepare(n, rows, k)
    if k >= 2:
        index = Indexed(plan.clauses)
        plan.batch(index, index.frequent(32))
    return plan.finish().choose(bits)
