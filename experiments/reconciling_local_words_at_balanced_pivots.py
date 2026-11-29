"""Reconcile named component words and score the original balanced ternary clauses."""

from itertools import product

from choosing_pivot_polarities_before_exterior_pairs import named_two_sat
from recovering_signed_five_row_paths import recover_printed_junctions
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word
from small_components_of_the_balanced_exterior import ExteriorComponents


def distinct_component_slots(model):
    return all(len(rows) == len({abs(p) for p, _, _ in rows})
               for rows in model.by_component.values())


def critical_rows(rows, word):
    return frozenset(i for i, (_, a, b) in enumerate(rows)
                     if word[abs(a)] == int(a < 0) and word[abs(b)] == int(b < 0))


def minimal_entries(sites, rows, menu):
    """Remove choices whose set of critical row positions contains another choice's."""
    representatives = {}
    for entry in menu:
        bits = tuple(entry)
        if len(bits) != len(sites) or any(b not in (0, 1) for b in bits):
            raise ValueError("each entry must give one bit per component site in sorted order")
        critical = critical_rows(rows, dict(zip(sites, bits)))
        representatives.setdefault(critical, bits)
    if not representatives:
        raise ValueError("each component needs a nonempty menu")
    best = []
    for critical in sorted(representatives, key=len):
        if not any(prior <= critical for prior, _ in best):
            best.append((critical, representatives[critical]))
    return best


def best_cut_pairs(model, bit_budget):
    """Choose a maximum signed exterior cut separately in each small component."""
    if bit_budget < 0 or any(len(v) > bit_budget for v in model.sites.values()):
        raise ValueError("signed cut enumeration exceeds the component bit budget")
    pairs = {}
    for c, sites in model.sites.items():
        position = {v: i for i, v in enumerate(sites)}
        edges = [(position[abs(a)], position[abs(b)], int((a < 0) == (b < 0)))
                 for _, a, b in model.by_component[c]]
        center = max(((0,) + tail for tail in product((0, 1), repeat=len(sites)-1)),
                     key=lambda x: sum(x[i] ^ x[j] == parity for i, j, parity in edges))
        pairs[c] = (center, tuple(1-b for b in center))
    return pairs


class BinaryMenus:
    """One flag per component after eliminating dominated entries; pivot names stay intact."""

    def __init__(self, model, menus):
        if set(menus) != model.sites.keys():
            raise ValueError("a menu is required for each observed exterior component")
        self.model = model
        self.flags = {}
        self.entries = {}
        self.clauses = []
        fresh = max((abs(v) for row in model.rows for v in row), default=0) + 1
        for c, sites in model.sites.items():
            rows = model.by_component[c]
            choices = minimal_entries(sites, rows, menus[c])
            if len(choices) > 2:
                raise ValueError("the component has more than two undominated choices")
            first, second = choices[0], choices[-1]
            self.entries[c] = (first[1], second[1])
            self.flags[c] = fresh
            for i, (p, _, _) in enumerate(rows):
                at_zero, at_one = i in first[0], i in second[0]
                if at_zero and at_one:
                    self.clauses.append((p, p))
                elif at_zero or at_one:
                    self.clauses.append((p, fresh if at_zero else -fresh))
            fresh += 1

    def read(self, assignment):
        names = self.model.pivots | set(self.flags.values())
        if set(assignment) != names or any(b not in (0, 1) for b in assignment.values()):
            raise ValueError("supply one bit per pivot and component flag")
        word = {p: assignment[p] for p in self.model.pivots}
        for c, flag in self.flags.items():
            word.update(zip(self.model.sites[c], self.entries[c][assignment[flag]]))
        cost = sum(all(word[abs(v)] == int(v < 0) for v in row) for row in self.model.rows)
        return cost, word

    def perfect_word(self):
        values = named_two_sat(self.model.pivots | set(self.flags.values()), self.clauses)
        if values is None:
            return None
        cost, word = self.read(values)
        if cost:
            raise ArithmeticError("the Boolean flags failed an original clause")
        return word

    def signed_edges(self):
        """The number of met edge preferences is exactly twice the satisfied binary count."""
        edges = []
        for a, b in self.clauses:
            if a == b:
                edges.extend([(0, abs(a), int(a > 0))] * 2)
            else:
                edges.extend(((0, abs(a), int(a > 0)), (0, abs(b), int(b > 0)),
                              (abs(a), abs(b), int((a < 0) == (b < 0)))))
        return edges


def native_cut_pair_word(printed, bit_budget):
    """Input-only SCC reconstruction from the two local maximum-cut words."""
    printed = tuple(tuple(row) for row in printed)
    source, decorated, mapping = recover_printed_junctions(printed)
    model = ExteriorComponents(source)
    instance = BinaryMenus(model, best_cut_pairs(model, bit_budget))
    raw = instance.perfect_word()
    if raw is None:
        return None
    return _physical_word(printed, source, decorated, mapping, raw, 0)
