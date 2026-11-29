"""Read forced sites and optimize ordinary clause loss on a supplied feasible parity fiber."""

from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import comb


def parity(mask):
    return mask.bit_count() & 1


@lru_cache(maxsize=32768)
def expected_minority(size, required_ones, undecided):
    total = sum(comb(undecided, k) * min(required_ones + k, size - required_ones - k)
                for k in range(undecided + 1))
    return Fraction(total, 1 << undecided)


def fair_parity_word(clauses, pivots):
    """Derandomize fair exterior bits, minimizing parity discrepancies at each star."""
    groups = {}
    touching = {}
    for row in clauses:
        selected = [abs(v) for v in row if abs(v) in pivots]
        if len(row) != 3 or len(selected) != 1:
            raise ValueError("expected a ternary row with one designated pivot")
        pivot, = selected
        a, b = [abs(v) for v in row if abs(v) != pivot]
        rhs = 1 ^ (sum(v < 0 for v in row) & 1)
        groups.setdefault(pivot, []).append((a, b, rhs))
        for name in (a, b):
            local = touching.setdefault(name, set())
            if pivot in local:
                raise ValueError("exterior positions must have distinct names within each star")
            local.add(pivot)
    values = {}

    def state(pivot):
        ones = unknown = 0
        for a, b, rhs in groups[pivot]:
            if a not in values or b not in values:
                unknown += 1
            else:
                ones += rhs ^ values[a] ^ values[b]
        return len(groups[pivot]), ones, unknown

    guarantee = sum(expected_minority(len(rows), 0, len(rows)) for rows in groups.values())
    for name, affected in touching.items():
        costs = []
        for bit in (0, 1):
            values[name] = bit
            costs.append(sum(expected_minority(*state(pivot)) for pivot in affected))
        values[name] = int(costs[1] < costs[0])
    loss = 0
    for pivot in groups:
        size, ones, _ = state(pivot)
        values[pivot] = int(2 * ones > size)
        loss += min(ones, size - ones)
    assert loss <= guarantee
    return values, loss, guarantee


class PivotParityFiber:
    def __init__(self, clauses):
        self.clauses = [tuple(row) for row in clauses]
        if any(len(row) != 3 or 0 in row or len({abs(v) for v in row}) != 3
               for row in self.clauses):
            raise ValueError("each signed clause must have three distinct nonzero variable names")
        self.names = sorted({abs(v) for row in self.clauses for v in row})
        self.position = {name: i for i, name in enumerate(self.names)}
        self.rows = [sum(1 << self.position[abs(v)] for v in row) for row in self.clauses]
        self.basis = {}
        self.checks = []
        for i, row in enumerate(self.rows):
            mask, combination = self._reduce(row, 1 << i)
            if mask:
                self.basis[mask.bit_length() - 1] = (mask, combination)
            else:
                self.checks.append(combination)
        self.fixed = {name for name in self.names
                      if self._reduce(1 << self.position[name], 0)[0] == 0}
        self.components = []
        self.component_of = {}
        self._pairs = None

        adjacent = {name: set() for name in self.names if name not in self.fixed}
        for row in self.clauses:
            free = [abs(v) for v in row if abs(v) not in self.fixed]
            if len(free) != 2:
                raise ValueError("each row must have one syndrome-determined site")
            u, v = free
            adjacent[u].add(v)
            adjacent[v].add(u)
        for start in adjacent:
            if start in self.component_of:
                continue
            index = len(self.components)
            component = []
            todo = [start]
            self.component_of[start] = index
            while todo:
                name = todo.pop()
                component.append(name)
                for other in adjacent[name]:
                    if other not in self.component_of:
                        self.component_of[other] = index
                        todo.append(other)
            self.components.append(tuple(component))
        self.row_components = [self.component_of[next(abs(v) for v in row if abs(v) not in self.fixed)]
                               for row in self.clauses]

    def _reduce(self, mask, combination):
        while mask:
            lead = mask.bit_length() - 1
            if lead not in self.basis:
                break
            row, other = self.basis[lead]
            mask ^= row
            combination ^= other
        return mask, combination

    def certificate(self, name):
        """Find an odd certificate of size at most five, using no printer metadata."""
        if name not in self.fixed:
            raise ValueError("the supplied site varies in a parity fiber")
        target = 1 << self.position[name]
        if self._pairs is None:
            self._pairs = {}
            for i, j in combinations(range(len(self.rows)), 2):
                self._pairs.setdefault(self.rows[i] ^ self.rows[j], (i, j))
        for i, row in enumerate(self.rows):
            if row == target:
                return (i,)
            pair = self._pairs.get(target ^ row)
            if pair is not None:
                return tuple(sorted(set(pair) ^ {i}))
        for i, j, k in combinations(range(len(self.rows)), 3):
            pair = self._pairs.get(target ^ self.rows[i] ^ self.rows[j] ^ self.rows[k])
            if pair is not None:
                return tuple(sorted(set(pair) ^ {i, j, k}))
        raise ValueError("this site has no certificate of at most five rows")

    def complete(self, syndrome):
        """Return a minimum-loss named word, its loss, and the number of minimizers."""
        if len(syndrome) != len(self.rows) or any(b not in (0, 1) for b in syndrome):
            raise ValueError("supply one Boolean parity per received row")
        y = sum(b << i for i, b in enumerate(syndrome))
        if any(parity(y & check) for check in self.checks):
            raise ValueError("the supplied parity word is inconsistent")
        assignment = 0
        for i, (row, combination) in sorted(self.basis.items()):
            if parity(y & combination) != parity(row & assignment):
                assignment |= 1 << i
        counts = [[0, 0] for _ in self.components]
        values = {name: (assignment >> i) & 1 for i, name in enumerate(self.names)}
        for row, component in zip(self.clauses, self.row_components):
            for flip in range(2):
                if not any(values[abs(v)] ^ (v < 0) ^ (flip and abs(v) not in self.fixed) for v in row):
                    counts[component][flip] += 1
        for component, (unchanged, flipped) in zip(self.components, counts):
            if flipped < unchanged:
                for name in component:
                    values[name] ^= 1
        loss = sum(min(pair) for pair in counts)
        ties = sum(a == b for a, b in counts)
        return values, loss, 1 << ties
