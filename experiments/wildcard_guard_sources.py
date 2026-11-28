"""Local reference laws for guarded complementary pairs on a cycle with remote edges."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import prod

from affine_path_uniform_filter import guarded
from passive_packet_perfect_sample import weighted_index
from reading_one_affine_path_syndrome import syndrome_word, truth


def wildcard_rows(n, edges, yes):
    if n < 3 or any(i == j or not (0 <= i < n and 0 <= j < n) for i, j in edges):
        raise ValueError("expected oriented simple edges on at least three cycle cells")
    unordered = {tuple(sorted(edge)) for edge in edges}
    if len(unordered) != len(edges) or max(Counter(v for edge in edges for v in edge).values(), default=0) > 8:
        raise ValueError("the remote graph must be simple with degree at most eight")
    rows = []
    for i in range(n):
        a, b, c = range(3*i+1, 3*i+4)
        corners = [tuple(-v if mask >> j & 1 else v for j, v in enumerate((a, b, c)))
                   for mask in range(1, 8)]
        rows.extend(2*(corners+[(-a, -b, -c) if yes else (a, b, c)]))
        rows.append((-a, -b, 3*((i+1) % n)+3))
    for i, j in edges:
        a, b, remote = 3*i+1, 3*i+2, 3*j+1
        rows.extend([(remote, -a, -b), (-remote, -a, -b)])
    return tuple(rows)


def choices(weights, rng):
    """Enumerate normalized rational choices, or take one unbiased integer draw."""
    if rng is not None:
        return ((weighted_index(weights, rng), F(1)),)
    total = sum(weights)
    return tuple((i, F(w, total)) for i, w in enumerate(weights) if w)


class WildcardSource:
    def __init__(self, n, edges, yes, switch, penalty, calibration, order=None):
        if not 0 < penalty < 1 or calibration < 0:
            raise ValueError("invalid guard penalty or calibration")
        self.n, self.switch, self.penalty = n, switch, F(penalty)
        self.rows = wildcard_rows(n, edges, yes)
        self.guards = guarded(self.rows, 3*n, calibration)
        self.width, self.calibration = 7*len(self.guards), calibration
        self.order = tuple(range(self.width)) if order is None else tuple(order)
        if len(self.order) != self.width or set(self.order) != set(range(self.width)):
            raise ValueError("expected one physical index per syndrome")
        self.logical = {edge: j for j, edge in enumerate(self.order)}
        self.calibration_word = syndrome_word([(1, 1, 1)], switch)
        self.sparse = bool(yes and switch)
        self.variables = []
        owner = {}
        for i in range(n):
            tail = i if self.sparse else (i+1) % n
            group = (3*i+1, 3*i+2, 3*tail+3)
            self.variables.append(group)
            owner.update(dict.fromkeys(group, i))
        self.row_groups = [frozenset(owner[abs(v)] for v in row) for row in self.rows]
        self.connectors = {17*i+16 for i in range(n)}
        baseline = [sum(self.helper_weights(i, 0)) for i in range(len(self.rows))]
        self.empty = self.penalty**(calibration*(1-switch))*prod(baseline)
        affected = [[] for _ in range(n)]
        for j, group in enumerate(self.row_groups):
            if self.sparse and j in self.connectors:
                continue
            for i in group:
                affected[i].append(j)
        self.tables = []
        for i in range(n):
            table = tuple(prod(sum(self.helper_weights(j, self.bits(i, val)))/baseline[j]
                               for j in affected[i]) for val in range(8))
            self.tables.append(table)
            if not self.sparse:
                self.empty *= sum(table)
        self.defect_rates = [sum(tab[1:]) for tab in self.tables] if self.sparse else []

    def bits(self, i, val):
        return sum(((val >> j) & 1) << (v-1) for j, v in enumerate(self.variables[i]))

    def helper_weights(self, row_index, word):
        a, b, c = self.rows[row_index]
        return (self.penalty if self.switch and not truth(a, word) else F(1),
                self.penalty if not (truth(b, word) or truth(c, word)) else F(1))

    def coord(self, edge):
        logical = self.logical[edge]-7*self.calibration
        return divmod(logical, 14) if logical >= 0 else (None, self.logical[edge] % 7)

    def dependencies(self, edge):
        row, _ = self.coord(edge)
        if row is None:
            return ()
        return tuple(('cell', i) for i in self.row_groups[row]) + (('helper', row),)

    def row_syndrome(self, row, word, helper):
        a, b, c = self.rows[row]
        bits = ((1-self.switch, truth(a, word), helper), (1-helper, truth(b, word), truth(c, word)))
        result = 0
        for j, values in enumerate(bits):
            val = sum(x << i for i, x in enumerate(values))
            for subset in range(1, 8):
                result |= (1 ^ ((val & subset).bit_count() % 2)) << (7*j+subset-1)
        return result

    def projected(self, edges, defects, rng=None):
        """Yield probability, saved old/helper labels, edge projection and connector factor."""
        rows = sorted({self.coord(e)[0] for e in edges if self.coord(e)[0] is not None})
        cells = sorted(defects if self.sparse else {i for j in rows for i in self.row_groups[j]})
        tables = [(F(0), *self.tables[i][1:]) if self.sparse else self.tables[i] for i in cells]
        for selected in product(*(choices(tab, rng) for tab in tables)):
            old = {i: state for i, (state, _) in zip(cells, selected)}
            word = sum(self.bits(i, state) for i, state in old.items())
            residual = prod(sum(self.helper_weights(17*i+16, word))/2 for i in defects) if self.sparse else F(1)
            for hidden in product(*(choices(self.helper_weights(j, word), rng) for j in rows)):
                helpers = {j: state for j, (state, _) in zip(rows, hidden)}
                values = {j: self.row_syndrome(j, word, helpers[j]) for j in rows}
                values[None] = self.calibration_word
                syndrome = 0
                for edge in edges:
                    row, slot = self.coord(edge)
                    syndrome |= ((values[row] >> slot) & 1) << edge
                yield prod(p for _, p in selected+hidden), (old, helpers), syndrome, residual

    def finish(self, old, helpers, rng):
        old, helpers = dict(old), dict(helpers)
        for i, tab in enumerate(self.tables):
            if i not in old:
                old[i] = 0 if self.sparse else weighted_index(tab, rng)
        word = sum(self.bits(i, value) for i, value in old.items())
        full = word | (self.switch << (3*self.n))
        for j in range(len(self.rows)):
            if j not in helpers:
                helpers[j] = weighted_index(self.helper_weights(j, word), rng)
            full |= helpers[j] << (3*self.n+1+j)
        syndrome = syndrome_word(self.guards, full)
        return sum(((syndrome >> j) & 1) << e for j, e in enumerate(self.order))
