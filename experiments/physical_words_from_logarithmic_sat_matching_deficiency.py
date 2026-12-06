"""Lift a bounded-deficiency ordinary SAT model through physical five-neighbor terms."""

from collections import Counter, defaultdict

from networkx.utils import UnionFind

from merging_differently_trimmed_queries_on_twin_sat_sites import twin_numbered_word
from ordinary_sat_from_five_neighbor_conflict_components import compile_conflict_components
from reading_binary_low_services_from_supported_triangles import numbered_triangle_services
from sat_words_by_maximum_matching_deficiency import deficiency_word
from signed_sat_words_from_clause_variable_splits import SplitProjectionSource


class ConflictTreeSource(SplitProjectionSource):
    def conflict_model(self, *, log_multiplier=1, counts=None, allow_residual=False):
        """Return a perfect old word, or None if a tested ordinary component is unsatisfiable."""
        if type(log_multiplier) is not int or log_multiplier < 0:
            raise ValueError("the logarithmic budget multiplier must be a nonnegative integer")
        chart = compile_conflict_components(self, allow_residual=allow_residual)
        groups = UnionFind()
        for row in chart.primary + chart.side:
            groups.union(*map(abs, row))
        components = defaultdict(list)
        for row in chart.primary + chart.side:
            components[groups[abs(row[0])]].append(row)
        limit = log_multiplier * ((len(chart.primary) + 1).bit_length() - 1)
        word = {}
        for rows in components.values():
            local = deficiency_word(rows, limit=limit, counts=counts)
            if local is None:
                return None
            word.update(local)
        completed, cost = self.complete(chart.physical_bits(word))
        if cost:
            raise ArithmeticError("the physical word failed an old clause")
        return completed

    def conflict_word(self, *, allow_residual=False):
        try:
            word = self.conflict_model(allow_residual=allow_residual)
        except ValueError:
            word = None
        return self.split_word() if word is None else word


def conflict_old_word(rows):
    return ConflictTreeSource(Counter(map(tuple, rows))).conflict_word()


def conflict_numbered_word(printed, repetitions):
    return twin_numbered_word(printed, repetitions, conflict_old_word)


def conflict_triangle_words(printed):
    return numbered_triangle_services(printed, lambda counts: ConflictTreeSource(counts).conflict_word(),
                                      source_type=ConflictTreeSource)


def cyclic_old_word(rows):
    return ConflictTreeSource(Counter(map(tuple, rows))).conflict_word(allow_residual=True)


def cyclic_numbered_word(printed, repetitions):
    return twin_numbered_word(printed, repetitions, cyclic_old_word)


def cyclic_triangle_words(printed):
    return numbered_triangle_services(printed, lambda counts: ConflictTreeSource(counts).conflict_word(allow_residual=True),
                                      source_type=ConflictTreeSource)
