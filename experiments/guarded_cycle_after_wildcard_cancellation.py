"""Sum both homogeneous guard sectors after literal complementary pairs cancel."""

from collections import Counter, defaultdict
from fractions import Fraction
from math import prod

from affine_path_uniform_filter import guarded
from passive_packet_perfect_sample import weighted_index
from reading_one_affine_path_syndrome import syndrome_word, truth


def cell_factors(rows):
    corners = defaultdict(set)
    for row in rows:
        ordered = sorted(row, key=abs)
        scope = tuple(map(abs, ordered))
        if len(scope) != 3 or len(set(scope)) != 3 or 0 in scope:
            raise ValueError("expected proper ordered triples")
        corners[scope].add(tuple(v < 0 for v in ordered))
    cells = sorted(scope for scope, signs in corners.items() if len(signs) >= 7)
    cell_of = {v: j for j, cell in enumerate(cells) for v in cell}
    if len(cell_of) != 3*len(cells) or set(cell_of) != {v for scope in corners for v in scope}:
        raise ValueError("the seven- or eight-corner scopes must partition the sites")
    counts = Counter((row[0], *sorted(row[1:], key=abs)) for row in rows)
    grouped = defaultdict(list)
    for row in sorted(counts):
        if not counts[row]:
            continue
        labels = [cell_of[abs(v)] for v in row]
        scope = frozenset(labels)
        if len(scope) == 2:
            j = next(i for i, c in enumerate(labels) if labels.count(c) == 1)
            flipped = tuple(-v if i == j else v for i, v in enumerate(row))
            pairs = min(counts[row], counts[flipped])
            if pairs:
                here = next(c for c in scope if c != labels[j])
                grouped[frozenset([here])].append(((row, flipped), pairs))
                counts[flipped] -= pairs
                counts[row] -= pairs
        if counts[row]:
            grouped[scope].append(((row,), counts[row]))
            counts[row] = 0
    if any(len(s) > 2 for s in grouped):
        raise ValueError("a factor meets more than two cells")
    graph = [set() for _ in cells]
    for scope in grouped:
        if len(scope) == 2:
            i, j = scope
            graph[i].add(j)
            graph[j].add(i)
    if not graph or any(len(neighbors) != 2 for neighbors in graph):
        raise ValueError("the surviving factors do not form a cycle")
    order, seen = [0], {0}
    while outside := graph[order[-1]] - seen:
        step = min(outside)
        order.append(step)
        seen.add(step)
    if len(seen) != len(cells) or order[0] not in graph[order[-1]]:
        raise ValueError("expected one connected cycle")
    return cells, order, grouped


class GuardedCellCycle:
    def __init__(self, rows, epsilon, calibration=None):
        rows = tuple(tuple(row) for row in rows)
        names = sorted({abs(lit) for row in rows for lit in row})
        ids = {v: i+1 for i, v in enumerate(names)}
        self.rows = [tuple(ids[abs(v)] * (1 if v > 0 else -1) for v in row) for row in rows]
        self.names = names
        self.epsilon = Fraction(epsilon)
        if not 0 < self.epsilon < 1:
            raise ValueError("expected positive native penalty below one")
        if calibration is None and len(rows) % 32:
            raise ValueError("the registered calibrator count requires 32 dividing the row count")
        self.r = len(rows)//32 if calibration is None else calibration
        cells, order, grouped = cell_factors(self.rows)
        self.words = [[sum(((s >> j) & 1) << (v-1) for j, v in enumerate(cells[i])) for s in range(8)]
                      for i in order]
        self.matrices, self.suffix, self.roots = [], [], []
        for switch in (0, 1):
            matrices = []
            for pos, i in enumerate(order):
                nxt = (pos+1) % len(order)
                edge = frozenset((i, order[nxt]))
                factors = grouped[frozenset([i])] + grouped[edge]
                matrices.append([[prod(prod(self.row_total(row, word | other, switch) for row in group)**copies
                                       for group, copies in factors)
                                  for other in self.words[nxt]] for word in self.words[pos]])
            self.matrices.append(matrices)
            tables, roots = [], []
            for start in range(8):
                back = [None]*len(order) + [[int(v == start) for v in range(8)]]
                for j in reversed(range(len(order))):
                    back[j] = [sum(w*b for w, b in zip(row, back[j+1])) for row in matrices[j]]
                roots.append(back[0][start])
                tables.append(back)
            self.suffix.append(tables)
            self.roots.append(roots)

    def helper_weights(self, row, word, switch):
        p, q = self.epsilon.as_integer_ratio()
        a, b, c = row
        return (p if switch and not truth(a, word) else q,
                p if not (truth(b, word) or truth(c, word)) else q)

    def row_total(self, row, word, switch):
        return sum(self.helper_weights(row, word, switch))

    def masses(self):
        q = self.epsilon.denominator
        return tuple(Fraction(sum(self.roots[y]), q**len(self.rows)) * self.epsilon**(self.r*(1-y))
                     for y in (0, 1))

    def draw(self, rng):
        p, q = self.epsilon.as_integer_ratio()
        switch = weighted_index([sum(self.roots[0])*p**self.r, sum(self.roots[1])*q**self.r], rng)
        first = state = weighted_index(self.roots[switch], rng)
        back = self.suffix[switch][first]
        word = 0
        for i, matrix in enumerate(self.matrices[switch]):
            word |= self.words[i][state]
            state = weighted_index([w*b for w, b in zip(matrix[state], back[i+1])], rng)
        assert state == first
        old = {v: (word >> j) & 1 for j, v in enumerate(self.names)}
        full = word | (switch << len(old))
        for j, row in enumerate(self.rows):
            helper = weighted_index(self.helper_weights(row, word, switch), rng)
            full |= helper << (len(old)+1+j)
        clauses = guarded(self.rows, len(old), self.r)
        return switch, old, full, syndrome_word(clauses, full)
