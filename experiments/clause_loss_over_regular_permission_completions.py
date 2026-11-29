"""Balance the odd cycles of each signed clause and retain its exact loss polynomial."""

from fractions import Fraction
from itertools import product
from math import comb

from regular_completions_on_half_clique_permissions import factor_cycles, normalized
from two_unresolved_edges_in_regular_half_clique_completions import RoutedCompletion


class ClauseCompletions(RoutedCompletion):
    def __init__(self, clauses):
        clauses = tuple(clauses)
        if not clauses:
            raise ValueError("expected at least one source clause")
        super().__init__(clauses, separate_clauses=True)

    def decode_factor(self, factor):
        fixed = normalized(factor)
        if not self.forced <= fixed <= self.forced | self.optional:
            raise ValueError("factor violates a fixed edge")
        settings = {name: tuple(sorted((a[0], b[1]))) in fixed
                    for name, (a, b) in self.switches.items()}
        if self.factor(settings) != fixed:
            raise ValueError("the optional edges do not form legal matchings")
        return {name[1]: x for name, x in settings.items() if name[0] == "variable"}, settings

    def sample_selectors(self, assignment, fugacity, rng):
        """Draw from the exact rational completion weight for a supplied variable assignment."""
        t = Fraction(fugacity)
        if t < 0:
            raise ValueError("negative activity")
        settings = {("variable", v): bool(x) for v, x in assignment.items()}
        for g in range(len(self.rows)):
            names = [("merge", g, j) for j in range(3)]
            options = []
            for word in product((False, True), repeat=3):
                settings.update(zip(names, word, strict=True))
                options.append((word, t.denominator if self.clause_passes(g, settings) else t.numerator))
            total = sum(count for _, count in options)
            if not total:
                raise ValueError("assignment has zero conditional mass")
            draw = rng.randrange(total)
            for word, count in options:
                if draw < count:
                    settings.update(zip(names, word, strict=True))
                    break
                draw -= count
        return settings


def half_loss_and_repair(n, factor):
    """A maximal-size independent set, a minimum-loss half set, and an even factor."""
    rings = factor_cycles(n, factor)
    odd = [r for r in rings if len(r) % 2]
    if len(odd) % 2:
        raise ValueError("even host side required")
    maximum = {v for r in rings for v in r[:2*(len(r)//2):2]}
    balanced = maximum | {r[-1] for r in odd[::2]}
    even = set(factor)
    for a, b in zip(odd[::2], odd[1::2], strict=True):
        even -= normalized(((a[0], a[1]), (b[0], b[1])))
        even |= normalized(((a[0], b[0]), (a[1], b[1])))
    return maximum, balanced, frozenset(even)


def completion_multiplicity(s, source_loss, deficit):
    """Number of merger settings on one source assignment at the specified deficit."""
    if not 0 <= source_loss <= deficit <= s:
        return 0
    return 8**source_loss * comb(s-source_loss, deficit-source_loss) * 2**(s-deficit) * 6**(deficit-source_loss)


def source_histogram(factor_histogram):
    s = len(factor_histogram) - 1
    result = []
    for j, observed in enumerate(factor_histogram):
        excess = observed - sum(count*completion_multiplicity(s, v, j) for v, count in enumerate(result))
        count, remainder = divmod(excess, completion_multiplicity(s, j, j))
        if count < 0 or remainder:
            raise ValueError("not a clause-completion histogram")
        result.append(count)
    return tuple(result)
