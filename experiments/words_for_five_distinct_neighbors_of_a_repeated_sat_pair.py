"""Fit signed proper-five SAT cells whose two repeated variables have five different neighbors."""

from collections import Counter, defaultdict
from dataclasses import dataclass
from math import prod

from networkx.utils import UnionFind

from matched_components_at_the_clause_cutoff import maximum_matching
from merging_differently_trimmed_queries_on_twin_sat_sites import twin_numbered_word
from ordered_connected_words_from_weighted_signed_cuts import block_lengths
from reading_binary_low_services_from_supported_triangles import numbered_triangle_services


def true_at(literal, word):
    return word[abs(literal)] ^ (literal < 0)


@dataclass(frozen=True)
class Cell:
    pair: tuple
    arms: tuple

    def requests(self):
        """Return the three single requests and the two requests at the last corner."""
        if not all(self.arms):
            return None
        singles = tuple(arm[0] for arm in self.arms if len(arm) == 1)
        double = next(arm for arm in self.arms if len(arm) == 2)
        return singles, double

    def best_corner(self, word):
        losses = [sum(not true_at(lit, word) for lit in arm) for arm in self.arms]
        best = min(losses)
        return losses.index(best), best


@dataclass
class PairFit:
    word: dict
    loss: int
    aligned: bool
    matched: int
    constraints: int
    maximum_degree: int


class FiveNeighborSource:
    def __init__(self, counts):
        if any(count != 1 for count in counts.values()):
            raise ValueError("five distinct neighbors give one occurrence per signed clause")
        self.rows = tuple(sorted(tuple(sorted(row, key=abs)) for row in counts.elements()))
        uses = defaultdict(list)
        for i, row in enumerate(self.rows):
            if len(row) != 3 or 0 in row or len(set(map(abs, row))) != 3:
                raise ValueError("expected three distinct variables per old clause")
            for lit in row:
                uses[abs(lit)].append(i)
        if not uses or any(len(parents) != 5 for parents in uses.values()):
            raise ValueError("expected five occurrences at each old variable")
        classes = defaultdict(list)
        for v, parents in uses.items():
            classes[tuple(parents)].append(v)
        if any(len(vs) > 2 for vs in classes.values()):
            raise ValueError("each occurrence class must be a pair or a singleton")
        owner = {v: tuple(sorted(vs)) for vs in classes.values() for v in vs}
        arms = defaultdict(lambda: [[], [], [], []])
        for row in self.rows:
            inner = sorted((lit for lit in row if len(owner[abs(lit)]) == 2), key=abs)
            outside = [lit for lit in row if len(owner[abs(lit)]) == 1]
            if len(inner) != 2 or len(outside) != 1 or owner[abs(inner[0])] != owner[abs(inner[1])]:
                raise ValueError("one repeated pair and one singleton are required per clause")
            corner = int(inner[0] < 0) + 2*int(inner[1] < 0)
            arms[owner[abs(inner[0])]][corner].append(outside[0])
        self.cells = []
        for pair, chart in sorted(arms.items()):
            if len({abs(lit) for group in chart for lit in group}) != 5:
                raise ValueError("the five third sites must be distinct")
            self.cells.append(Cell(pair, tuple(tuple(sorted(group, key=abs)) for group in chart)))
        self.singletons = tuple(sorted(v for v, group in owner.items() if len(group) == 1))
        self.active = {i: request for i, cell in enumerate(self.cells)
                       if (request := cell.requests()) is not None}

    def cost(self, word):
        return sum(not any(true_at(lit, word) for lit in row) for row in self.rows)

    def complete(self, singleton_bits):
        word = dict(singleton_bits)
        price = 0
        for cell in self.cells:
            corner, loss = cell.best_corner(singleton_bits)
            for j, v in enumerate(cell.pair):
                word[v] = (corner >> j) & 1
            price += loss
        if price != self.cost(word):
            raise ArithmeticError("four-corner prices disagree with literal row loss")
        return word, price

    def conditional_word(self):
        """Fix each singleton at the smaller conditional mean of the optimized old loss."""
        incident = defaultdict(list)
        for request in self.active.values():
            for group in request:
                for lit in group:
                    incident[abs(lit)].append(request)
        bits = {}

        def twice_true(lit):
            return 1 if abs(lit) not in bits else 2*true_at(lit, bits)

        def price(singles, double):
            return prod(2-twice_true(lit) for lit in singles) * (4-prod(twice_true(lit) for lit in double))

        for v in self.singletons:
            totals = []
            for value in (0, 1):
                bits[v] = value
                totals.append(sum(price(*request) for request in incident[v]))
            bits[v] = int(totals[1] < totals[0])
        word, cost = self.complete(bits)
        if 32*cost > 3*len(self.active):
            raise ArithmeticError("conditional expectation exceeded the fair five-site price")
        return word, cost

    def aligned_system(self):
        classes = UnionFind()
        for _, (left, right) in self.active.values():
            classes.union(left, right)
            classes.union(-left, -right)
        spelling = {}
        roots = {}
        for v in self.singletons:
            plus, minus = classes[v], classes[-v]
            if plus == minus:
                return None
            if plus not in spelling:
                spelling[plus], spelling[minus] = v, -v
            roots[v] = spelling[plus]
        equations = {}
        for index, (singles, double) in self.active.items():
            literals = {roots[abs(lit)] * (1 if lit > 0 else -1) for lit in (*singles, double[0])}
            if not any(-lit in literals for lit in literals):
                equations[index] = tuple(sorted(literals, key=abs))
        return roots, equations

    def fit(self):
        baseline, baseline_loss = self.conditional_word()
        system = self.aligned_system()
        if system is None:
            return PairFit(baseline, baseline_loss, False, 0, len(self.active), 0)
        roots, equations = system
        incidence = {j: tuple(map(abs, row)) for j, row in equations.items()}
        matching, _ = maximum_matching(equations, incidence)
        values = {abs(v): 0 for v in roots.values()}
        for j, v in matching.items():
            values[v] = int(v in equations[j])
        chosen, cost = self.complete({v: true_at(root, values) for v, root in roots.items()})
        if cost > len(equations)-len(matching):
            raise ArithmeticError("literal losses exceeded the unmatched constraints")
        if baseline_loss < cost:
            chosen, cost = baseline, baseline_loss
        degrees = Counter(v for row in incidence.values() for v in row)
        return PairFit(chosen, cost, True, len(matching), len(equations), max(degrees.values(), default=0))


def repeated_pair_old_word(rows):
    return FiveNeighborSource(Counter(map(tuple, rows))).fit().word


def repeated_pair_numbered_word(printed, repetitions):
    """Complete-inventory old-word section, including oriented independent trims at twin sites."""
    return twin_numbered_word(printed, repetitions, repeated_pair_old_word)


def conditional_pair_cell_numbered_word(printed, repetitions):
    """Use the conditional-mean center with a separate loss bound on every old copy."""
    def center(rows):
        source = FiveNeighborSource(Counter(map(tuple, rows)))
        return source.conditional_word()[0]

    return twin_numbered_word(printed, repetitions, center)


def repeated_pair_triangle_words(printed):
    """Return both rescored words from a received occurrence-triangle input."""
    def candidates(record):
        all_lengths = block_lengths(len(record.stars))
        degrees = Counter(abs(v) for _, a, b in record.rows for v in (a, b))
        measurements = set(degrees.values())
        if len(measurements) == 1:
            half, remainder = divmod(measurements.pop(), 2)
            if not remainder and half in all_lengths:
                return [half] + [length for length in all_lengths if length != half]
        return all_lengths

    return numbered_triangle_services(printed, lengths=candidates, source_type=FiveNeighborSource)
