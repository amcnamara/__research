"""Exact counts on the simple graph of aligned components of closed additions."""

from itertools import product
from operator import index as integer_index
from random import SystemRandom

from recovering_quaternary_addition_from_signed_packets import DIGITS


def _elimination_order(neighbors, supplied):
    """Simulate fill; a minimum-degree choice recognizes width at most two."""
    graph = {v: set(adjacent) for v, adjacent in enumerate(neighbors)}
    if supplied is not None:
        supplied = tuple(supplied)
        if len(supplied) != len(graph) or set(supplied) != set(graph):
            raise ValueError("order must list each aligned component once")
    order = []
    width = 0
    while graph:
        v = (min(graph, key=lambda u: (len(graph[u]), u))
             if supplied is None else supplied[len(order)])
        adjacent = graph.pop(v)
        width = max(width, len(adjacent))
        for u in adjacent:
            graph[u].remove(v)
            graph[u].update(adjacent - {u})
        order.append(v)
    return tuple(order), width


class QuotientElimination:
    """Eliminate one four-valued frequency per component in the supplied order.

    Counts and ranks refer to register words. draw() adds the unique helpers
    and independent fair unused names. pins maps free (nonforest) registers
    to their received digits.
    """

    def __init__(self, law, order=None):
        self.law = law
        self.free = set(law.free)
        h = len(law.roots)
        neighbors = [set() for _ in range(h)]
        scopes = {}
        for edge in law.free:
            scope = {law.owner[v] for v, slot in law.graph.uses[edge]}
            scopes[edge] = scope
            for v in scope:
                neighbors[v].update(scope - {v})
        self.order, self.width = _elimination_order(neighbors, order)
        self.position = {v: i for i, v in enumerate(self.order)}

        # Map i to T modulo T^2+1. The final count is at most 4^len(free),
        # strictly less than the modulus, including when every word passes.
        t = 1 << max(1, len(law.free))
        self.modulus = t*t + 1
        self.roots = (1, t, self.modulus-1, self.modulus-t)
        self.normalizer = pow(4, -h, self.modulus)
        self.local = {}
        for edge, values in zip(law.free, law.contributions, strict=True):
            scope = tuple(sorted(scopes[edge], key=self.position.__getitem__))
            terms = {}
            for frequency in product(DIGITS, repeat=len(scope)):
                phases = (sum(k * delta[v] for k, v in zip(frequency, scope))
                          for delta in values)
                terms[frequency] = tuple(self.roots[phase % 4] for phase in phases)
            self.local[edge] = scope, terms
        self.total = None

    def count(self, pins=None):
        pins = {} if pins is None else pins
        if not self.free.issuperset(pins) or any(d not in DIGITS for d in pins.values()):
            raise ValueError("only digits of registers outside the aligned forest can be pinned here")
        if not pins and self.total is not None:
            return self.total

        mod = self.modulus
        factors = {(v,): {(k,): self.roots[-k*self.law.target[v] % 4] for k in DIGITS}
                   for v in self.order}
        for edge, (scope, terms) in self.local.items():
            table = factors.setdefault(scope, {})
            for frequency, choices in terms.items():
                value = choices[pins[edge]] if edge in pins else sum(choices)
                table[frequency] = table.get(frequency, 1)*value % mod

        buckets = {v: [] for v in self.order}
        for scope, table in factors.items():
            buckets[scope[0]].append((scope, table))
        scalar = self.normalizer
        for v in self.order:
            bucket = buckets.pop(v)
            union = set().union(*(scope for scope, _ in bucket))
            scope = tuple(sorted(union, key=self.position.__getitem__))
            # v is first; each position in scope[1:] belongs to a later neighbor.
            indexed = [(tuple(scope.index(u) for u in sub), tab) for sub, tab in bucket]
            output = {}
            for rest in product(DIGITS, repeat=len(scope)-1):
                value = 0
                for k in DIGITS:
                    assignment = (k,) + rest
                    term = 1
                    for indices, tab in indexed:
                        term = term * tab[tuple(assignment[j] for j in indices)] % mod
                    value += term
                output[rest] = value % mod
            if len(scope) == 1:
                scalar = scalar * output[()] % mod
            else:
                buckets[scope[1]].append((scope[1:], output))
        if not pins:
            self.total = scalar
        return scalar

    def unrank(self, index, pins=None):
        index = integer_index(index)
        fixed = {} if pins is None else dict(pins)
        if not 0 <= index < self.count(fixed):
            raise IndexError("index outside the satisfying register words")
        for edge in self.law.free:
            if edge in fixed:
                continue
            for digit in DIGITS:
                fixed[edge] = digit
                count = self.count(fixed)
                if index < count:
                    break
                index -= count
        return self.law._finish(fixed.items(), self.law.order, self.law.pivot)

    def draw(self, rng=None):
        rng = SystemRandom() if rng is None else rng
        count = self.count()
        if not count:
            raise ValueError("no satisfying register word")
        values = self.unrank(rng.randrange(count))
        return self.law.named_word(values, rng.getrandbits(len(self.law.padding)))
