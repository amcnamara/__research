"""Find a five-neighbor SAT word by assigning one aligned root to two cells."""

from collections import Counter, defaultdict
from itertools import combinations

from networkx.utils import UnionFind

from matched_components_at_the_clause_cutoff import maximum_matching
from merging_differently_trimmed_queries_on_twin_sat_sites import twin_numbered_word
from reading_binary_low_services_from_supported_triangles import numbered_triangle_services
from words_for_five_distinct_neighbors_of_a_repeated_sat_pair import FiveNeighborSource, true_at


def own_component(requests):
    """Find one owner per cell, allowing one root to satisfy two compatible terms."""
    incidence = {i: tuple(row) for i, row in requests.items()}
    matched, _ = maximum_matching(incidence, incidence)
    if len(matched) == len(requests):
        return matched, ()
    if len(matched) + 1 != len(requests):
        return None
    uses = defaultdict(list)
    for i, row in requests.items():
        for root, term in row.items():
            uses[root].append((i, term))
    for root, terms in uses.items():
        for (i, first), (j, second) in combinations(terms, 2):
            if any(-v in second for v in first):
                continue
            remaining = {k: [x for x in row if x != root]
                         for k, row in incidence.items() if k != i and k != j}
            rest, _ = maximum_matching(remaining, remaining)
            if len(rest) == len(remaining):
                return rest, first + second
    return None


class SingleDefectSource(FiveNeighborSource):
    def singleton_word(self):
        system = self.aligned_system()
        if system is None:
            return None
        roots, equations = system
        if len(equations) != len(self.active) or any(len(row) != 4 for row in equations.values()):
            return None
        groups = UnionFind()
        requests = {}
        for index, (singles, double) in self.active.items():
            terms = [(v,) for v in singles] + [double]
            row = {abs(roots[abs(term[0])]): term for term in terms}
            groups.union(*row)
            requests[index] = row
        components = defaultdict(dict)
        for i, row in requests.items():
            components[groups[next(iter(row))]][i] = row
        root_values = {abs(root): 0 for root in roots.values()}
        individual = {}
        for component in components.values():
            owners = own_component(component)
            if owners is None:
                return None
            matched, both = owners
            for i, root in matched.items():
                root_values[root] = int(root in equations[i])
            individual.update({abs(lit): int(lit > 0) for lit in both})
        return {v: individual.get(v, true_at(root, root_values)) for v, root in roots.items()}

    def old_word(self):
        singleton_bits = self.singleton_word()
        if singleton_bits is None:
            return self.fit().word
        word, loss = self.complete(singleton_bits)
        if loss:
            raise ArithmeticError("assigned service terms did not satisfy their physical cells")
        return word


def single_defect_old_word(rows):
    return SingleDefectSource(Counter(map(tuple, rows))).old_word()


def single_defect_numbered_word(printed, repetitions):
    return twin_numbered_word(printed, repetitions, single_defect_old_word)


def single_defect_triangle_words(printed):
    return numbered_triangle_services(printed, lambda counts: SingleDefectSource(counts).old_word(),
                                      source_type=SingleDefectSource)
