"""Recover a global witness, including the unknown local order of each two-site component."""

from collections import Counter, defaultdict
from itertools import product

from conditional_implication_moments import solve_gf2
from gaussian_witnesses_on_signed_ordinary_triples import loss
from recovering_signed_five_row_paths import recover_printed_junctions
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word
from small_components_of_the_balanced_exterior import ExteriorComponents


def signed_corner(sites, a, b):
    if abs(a) != sites[0]:
        a, b = b, a
    return int(a < 0), int(b < 0)


class TypedTwoSiteExteriors:
    def __init__(self, model):
        if model.half != 15 or not model.rows or any(len(sites) != 2 for sites in model.sites.values()):
            raise ValueError("expected a nonempty balanced source with two sites per exterior component")
        self.model = model
        self.leaves = {c for c, rows in model.by_component.items() if len(rows) == 1}
        counts = Counter(abs(model.by_component[c][0][0]) for c in self.leaves)
        if self.leaves:
            if any(counts[p] not in (2, 4) for p in model.pivots):
                raise ValueError("each marked pivot must have two or four pendant exterior pairs")
            self.kinds = {p: int(counts[p] == 4) for p in model.pivots}
        else:
            degrees = sorted({len(rows) for rows in model.by_component.values()})
            if len(degrees) != 2:
                raise ValueError("the unmarked source must have two core degrees")
            low = Counter(abs(p) for rows in model.by_component.values() if len(rows) == degrees[0]
                          for p, _, _ in rows)
            if any(low[p] not in (12, 14) for p in model.pivots):
                raise ValueError("unmarked pivots must meet twelve or fourteen lower-degree cores")
            self.kinds = {p: int(low[p] == 12) for p in model.pivots}
        self.pivot_index = {p: i for i, p in enumerate(sorted(model.pivots))}
        self.component_index = {}
        first = len(self.pivot_index)
        for i, c in enumerate(sorted(model.sites.keys()-self.leaves)):
            self.component_index[c] = first + 3*i

    def equations(self):
        for c, offset in self.component_index.items():
            sites = self.model.sites[c]
            for p, a, b in self.model.by_component[c]:
                kind = self.kinds[abs(p)]
                corner = signed_corner(sites, a, b)
                mask = (1 << self.pivot_index[abs(p)]) | (1 << (offset+kind))
                if corner[0] != corner[1]:
                    mask |= 1 << (offset+2)
                yield mask, 1 ^ (p < 0) ^ corner[kind]

    def solution(self):
        return solve_gf2(self.equations())

    def read_phase(self, solution, shifts=(0, 0), menus=None):
        if solution is None or len(shifts) != 2 or any(b not in (0, 1) for b in shifts):
            raise ValueError("a consistent projection and two phase bits are required")
        if menus is not None and set(menus) != self.model.sites.keys():
            raise ValueError("supply menus on exactly the exteriors of the received source")
        word = {p: ((solution >> i) & 1) ^ shifts[self.kinds[p]] for p, i in self.pivot_index.items()}
        for c, sites in self.model.sites.items():
            if menus is not None:
                candidates = list(menus[c])
                if not candidates or any(len(w) != 2 or any(b not in (0, 1) for b in w) for w in candidates):
                    raise ValueError("each two-site menu must be nonempty and Boolean")
                active = [(a, b) for p, a, b in self.model.by_component[c] if word[abs(p)] == (p < 0)]
                choice = min(candidates, key=lambda w: loss(active, dict(zip(sites, w))))
            elif c in self.leaves:
                _, a, b = self.model.by_component[c][0]
                choice = tuple(1-bit for bit in signed_corner(sites, a, b))
            else:
                offset = self.component_index[c]
                swap = (solution >> (offset+2)) & 1
                choice = tuple(((solution >> (offset+(i^swap))) & 1) ^ shifts[i^swap] for i in (0, 1))
            word.update(zip(sites, choice))
        return loss(self.model.rows, word), word

    def witness(self, menus=None):
        solution = self.solution()
        if solution is None:
            return None
        if menus is None:
            score, word = self.read_phase(solution)
            if score:
                raise ArithmeticError("the recovered projection failed a named source row")
            return score, word
        return min((self.read_phase(solution, shifts, menus) for shifts in product((0, 1), repeat=2)),
                   key=lambda result: result[0])

    def corner_maxima(self):
        groups = defaultdict(Counter)
        for c in self.component_index:
            for p, a, b in self.model.by_component[c]:
                groups[c, self.kinds[abs(p)]][signed_corner(self.model.sites[c], a, b)] += 1
        return sum(max(group.values()) for group in groups.values())


def native_projected_word(printed):
    """Use the received microscopic clauses and report inconsistent projection equations."""
    printed = tuple(map(tuple, printed))
    source, decorated, mapping = recover_printed_junctions(printed)
    problem = TypedTwoSiteExteriors(ExteriorComponents(source))
    outcome = problem.witness()
    if outcome is None:
        return None
    score, raw = outcome
    return _physical_word(printed, source, decorated, mapping, raw, score)
