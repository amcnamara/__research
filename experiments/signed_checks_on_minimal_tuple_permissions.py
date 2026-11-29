"""Bounded-width checks and their linear witnesses on canonical tuple tables."""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations


class SingletonChecks:
    """Accept exactly one mutually consistent choice in each public scope."""

    def __init__(self, tables):
        self.tables = tables
        self.choices = [[] for _ in tables.scopes]
        for address, (scope, assignment) in enumerate(tables.entries):
            self.choices[scope].append((address, assignment))

        self.clauses = []
        for options in self.choices:
            self.clauses.append(tuple((address, 1) for address, _ in options))
            for (first, _), (second, _) in combinations(options, 2):
                self.clauses.append(((first, 0), (second, 0)))

        uses = defaultdict(list)
        for scope, sites in enumerate(tables.scopes):
            for position, site in enumerate(sites):
                uses[site].append((scope, position))
        for occurrences in uses.values():
            first, position = occurrences[0]
            for other, offset in occurrences[1:]:
                for a, left in self.choices[first]:
                    for b, right in self.choices[other]:
                        if left[position] != right[offset]:
                            self.clauses.append(((a, 0), (b, 0)))

    def live(self, word):
        return [tuple(i for i, (address, value) in enumerate(clause)
                      if (word >> address & 1) == value) for clause in self.clauses]

    def named_choices(self, word):
        """Decode the singleton choices and return None on every other table."""
        indices = []
        assignment = {}
        for sites, options in zip(self.tables.scopes, self.choices, strict=True):
            chosen = [(j, values) for j, (address, values) in enumerate(options)
                      if word >> address & 1]
            if len(chosen) != 1:
                return None
            index, values = chosen[0]
            for site, value in zip(sites, values, strict=True):
                if assignment.setdefault(site, value) != value:
                    return None
            indices.append(index)
        return tuple(indices), assignment

    def matrix(self):
        """Dense form of the sparse signed path, for independent field checks."""
        size = len(self.clauses)
        target = [1] + [0] * (size - 1) + [-1]
        rows = []
        for j, clause in enumerate(self.clauses):
            edge = [0] * (size + 1)
            edge[j:j + 2] = [1, -1]
            rows.extend((label, edge) for label in clause)
        return target, rows

    def minimum_flow(self, word):
        """An exact least-norm accepting row vector in matrix order."""
        flow = []
        for clause, live in zip(self.clauses, self.live(word), strict=True):
            if not live:
                return None
            share = Fraction(1, len(live))
            flow.extend(share if i in live else 0 for i in range(len(clause)))
        return flow

    def minimum_potential(self, word):
        """An exact rejecting potential minimizing the norm of all row scores."""
        live = self.live(word)
        drop = [Fraction(0) if allowed else Fraction(1, len(clause))
                for clause, allowed in zip(self.clauses, live, strict=True)]
        total = sum(drop)
        if not total:
            return None
        potential = [Fraction(1)]
        for step in drop:
            potential.append(potential[-1] - step / total)
        return potential
