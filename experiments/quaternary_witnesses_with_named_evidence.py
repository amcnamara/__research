"""Count and uniformly sample complete source witnesses with named bit evidence."""

from bisect import bisect_right
from copy import copy
from itertools import product
from operator import index as integer_index
from random import SystemRandom

from eliminating_closed_quaternary_components import QuotientElimination


class NamedWitnessEvidence:
    """Condition a closed quaternary network on original register, helper or padding bits.

    The order, if supplied, refers to the original aligned components. Revealing
    the three digits of a helper's packet suffices to read its private fill.
    Branching on these digits gives disjoint events and leaves every completion
    in exactly one branch.
    """

    def __init__(self, law, evidence=None, order=None):
        evidence = {} if evidence is None else dict(evidence)
        if any(type(name) is not int or not 1 <= name <= law.names or bit not in (0, 1)
               for name, bit in evidence.items()):
            raise ValueError("evidence must specify binary values on declared bit names")
        self.law = law

        domains = {}
        for edge, pair in enumerate(law.registers):
            fixed = [(j, evidence[name]) for j, name in enumerate(pair) if name in evidence]
            if fixed:
                domains[edge] = tuple(digit for digit in range(4)
                                      if all((digit >> j) & 1 == bit for j, bit in fixed))

        helper_tests = []
        for table in law.tables:
            mask = sum(1 << j for j, name in enumerate(table.helpers) if name in evidence)
            if mask:
                wanted = sum(int(evidence[name]) << j for j, name in enumerate(table.helpers)
                             if name in evidence)
                helper_tests.append((table, mask, wanted))
                for edge in table.ports:
                    domains.setdefault(edge, range(4))

        baseline = QuotientElimination(law, order)
        self.original_width = baseline.width
        self.exposed = tuple(sorted(domains))
        self.elimination = baseline
        if set(self.exposed).intersection(law.pivot.values()):
            # Taking a subforest also preserves any exclusions on the input law.
            split = copy(law)
            split._forest(excluded=set(law.free).union(self.exposed))
            children = [[] for _ in law.roots]
            for new, root in enumerate(split.roots):
                children[law.owner[root]].append(new)
            lifted = [new for old in baseline.order for new in children[old]]
            self.elimination = QuotientElimination(split, lifted)
        self.width = self.elimination.width

        self.branches = []
        self.ends = []
        digit_count = 0
        for choices in product(*(domains[edge] for edge in self.exposed)):
            pins = dict(zip(self.exposed, choices))
            for table, mask, wanted in helper_tests:
                key = sum(pins[edge] << (2*j) for j, edge in enumerate(table.ports))
                fill = table.fills.get(key)
                if fill is None or fill & mask != wanted:
                    break
            else:
                count = self.elimination.count(pins)
                if count:
                    digit_count += count
                    self.branches.append(pins)
                    self.ends.append(digit_count)

        self.free_padding = tuple(j for j, name in enumerate(law.padding) if name not in evidence)
        self.fixed_padding = sum(int(evidence[name]) << j for j, name in enumerate(law.padding)
                                 if name in evidence)
        self._count = digit_count << len(self.free_padding)

    def count(self):
        """Return the exact number of complete named witnesses respecting the evidence."""
        return self._count

    def unrank(self, index):
        index = integer_index(index)
        if not 0 <= index < self._count:
            raise IndexError("index outside the named witness fiber")
        digit_index, pad_index = divmod(index, 1 << len(self.free_padding))
        branch = bisect_right(self.ends, digit_index)
        start = self.ends[branch-1] if branch else 0
        digits = self.elimination.unrank(digit_index-start, self.branches[branch])
        padding = self.fixed_padding | sum(((pad_index >> j) & 1) << slot
                                           for j, slot in enumerate(self.free_padding))
        return self.law.named_word(digits, padding)

    def draw(self, rng=None):
        if not self._count:
            raise ValueError("no named witness satisfies the evidence")
        rng = SystemRandom() if rng is None else rng
        return self.unrank(rng.randrange(self._count))
