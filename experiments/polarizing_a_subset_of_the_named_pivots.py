"""Recognize and realize sparse extreme row probabilities on a balanced signed input."""

from collections import defaultdict
from fractions import Fraction
from functools import lru_cache

import networkx as nx

from high_girth_tables_for_balanced_pivot_sources import optimal_word
from recovering_signed_five_row_paths import recover_printed_junctions
from signed_charge_moments_on_euler_pivot_rows import affine_fiber
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word
from small_components_of_the_balanced_exterior import ExteriorComponents


def disjoint_pivots(model, limit=None):
    """Greedily select pivots whose exterior pairs have disjoint named endpoints."""
    if limit is not None and limit < 0:
        raise ValueError("the mark limit must be nonnegative")
    contacts = defaultdict(set)
    for p, a, b in model.rows:
        contacts[abs(p)].update((abs(a), abs(b)))
    marked = []
    used = set()
    for p in sorted(contacts):
        if limit is not None and len(marked) == limit:
            break
        if used.isdisjoint(contacts[p]):
            marked.append(p)
            used.update(contacts[p])
    return tuple(marked)


@lru_cache(maxsize=4096)
def quarter_tails(rates):
    """Tail numerators of independent coins with rates in quarters."""
    counts = [1]
    for r in rates:
        counts = [(4-r)*a + r*b for a, b in zip(counts+[0], [0]+counts)]
    for j in range(len(counts)-2, 0, -1):
        counts[j] += counts[j+1]
    return tuple(counts[1:])


class MarkedPivots:
    """Solve the marked odd equations, then use fair flips of the connected classes."""

    def __init__(self, model, marked, orientation=None):
        if any(len(rows) != len({abs(p) for p, _, _ in rows})
               for rows in model.by_component.values()):
            raise ValueError("each pivot must have distinct exterior components")
        self.model = model
        self.marked = frozenset(marked)
        if not self.marked <= model.pivots:
            raise ValueError("every mark must be an identified pivot")
        marked_rows = [row for row in model.rows if abs(row[0]) in self.marked]
        names = sorted({abs(v) for row in marked_rows for v in row})
        index = {v:i for i,v in enumerate(names)}
        equations = [(sum(1 << index[abs(v)] for v in row),
                      1 ^ (sum(v < 0 for v in row) % 2)) for row in marked_rows]
        if orientation is not None:
            if set(orientation) != self.marked or any(z not in (0,1) for z in orientation.values()):
                raise ValueError("the orientation must supply one bit per marked pivot")
            equations.extend((1 << index[p], z) for p,z in orientation.items())
        size, bits = affine_fiber(equations, len(names))
        if not size:
            raise ValueError("the marked rows have inconsistent signed parity")
        section = {v:(bits >> i) & 1 for v,i in index.items()}
        self.orientation = {p:section[p] for p in self.marked}

        graph = nx.Graph()
        graph.add_nodes_from(v for sites in model.sites.values() for v in sites)
        graph.add_edges_from((abs(a),abs(b)) for _,a,b in marked_rows)
        self.root = {}
        for group in nx.connected_components(graph):
            self.root.update(dict.fromkeys(group, min(group)))
        self.base = {v:section.get(v,0) for v in graph}
        self.leaks = []
        self.conditions = []
        self.rows_at_root = defaultdict(list)
        self.banks = defaultdict(lambda: ([], []))
        for i,(p,a,b) in enumerate(model.rows):
            left = self.root[abs(a)], self.base[abs(a)] ^ (a < 0)
            right = self.root[abs(b)], self.base[abs(b)] ^ (b < 0)
            conditions = (left,right)
            if left[0] == right[0]:
                conditions = (left,) if left == right else None
                if abs(p) not in self.marked:
                    self.leaks.append(i)
            self.conditions.append(conditions)
            for root, _ in conditions or ():
                self.rows_at_root[root].append(i)
            self.banks[abs(p)][p < 0].append(i)
        self.quarters = tuple(self.row_rate(i,{}) for i in range(len(model.rows)))
        self.denominator = 4 ** (2*model.half)
        self.mean = Fraction(sum(self.price(p,self.quarters) for p in self.banks), self.denominator)

    def row_rate(self, i, fixed):
        conditions = self.conditions[i]
        if conditions is None:
            return 0
        unknown = 0
        for root, bit in conditions:
            if root not in fixed:
                unknown += 1
            elif fixed[root] != bit:
                return 0
        return 4 >> unknown

    def price(self, p, rates):
        pos,neg = self.banks[p]
        a = quarter_tails(tuple(sorted(rates[i] for i in pos)))
        b = quarter_tails(tuple(sorted(rates[i] for i in neg)))
        return sum(x*y for x,y in zip(a,b))

    def word(self):
        """Fix every class flip using the exact conditional minimum of the two banks."""
        fixed = {}
        rates = list(self.quarters)
        for root in sorted(set(self.root.values())):
            rows = self.rows_at_root[root]
            pivots = {abs(self.model.rows[i][0]) for i in rows}
            costs = []
            for bit in (0,1):
                fixed[root] = bit
                for i in rows:
                    rates[i] = self.row_rate(i, fixed)
                costs.append(sum(self.price(p, rates) for p in pivots))
            fixed[root] = int(costs[1] < costs[0])
            for i in rows:
                rates[i] = self.row_rate(i, fixed)
        exterior = {v:self.base[v] ^ fixed[root] for v,root in self.root.items()}
        word = optimal_word(self.model.rows, exterior)
        loss = sum(all(word[abs(v)] == (v < 0) for v in row) for row in self.model.rows)
        if loss > self.mean or loss*self.denominator != sum(self.price(p,rates) for p in self.banks):
            raise ArithmeticError("the conditional price differs from the literal word score")
        return loss, word


def physical_marked_word(printed, half=15, limit=None):
    printed = tuple(tuple(row) for row in printed)
    rows, decorated, mapping = recover_printed_junctions(printed)
    model = ExteriorComponents(rows, half)
    law = MarkedPivots(model, disjoint_pivots(model, limit))
    loss, raw = law.word()
    return loss, _physical_word(printed,rows,decorated,mapping,raw,loss), law
