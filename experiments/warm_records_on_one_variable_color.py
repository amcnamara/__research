"""Recover a tripartite XOR signing modulo the unmeasured two-color cuts from warm records."""

from collections import defaultdict, deque
from dataclasses import dataclass

from compressing_native_right_extension_messages import reduce_equations


@dataclass(frozen=True)
class CycleQuery:
    chord: int
    rows: int
    first_sites: int


class ColorCycleDecoder:
    """Each public core row gives distinct IDs in the supplied order (observed, left, right)."""

    def __init__(self, core_rows):
        self.rows = tuple(tuple(row) for row in core_rows)
        if not self.rows or any(len(row) != 3 or min(row) < 0 for row in self.rows):
            raise ValueError("expected nonempty tripartite core rows with nonnegative identifiers")
        colors = [set(col) for col in zip(*self.rows)]
        if any(colors[i] & colors[j] for i, j in ((0, 1), (0, 2), (1, 2))):
            raise ValueError("the three public colors must be disjoint")
        graph = defaultdict(list)
        for i, (_, left, right) in enumerate(self.rows):
            graph[left].append((right, i))
            graph[right].append((left, i))
        root = min(graph)
        paths, labels, tree = {root: 0}, {root: 0}, set()
        queue = deque([root])
        while queue:
            u = queue.popleft()
            for v, i in graph[u]:
                if v in paths:
                    continue
                paths[v] = paths[u] ^ (1 << i)
                labels[v] = labels[u] ^ (1 << self.rows[i][0])
                tree.add(i)
                queue.append(v)
        if len(paths) != len(graph):
            raise ValueError("the two unmeasured colors need a connected projection")
        self.queries = tuple(CycleQuery(i, paths[u] ^ paths[v] ^ (1 << i), labels[u] ^ labels[v] ^ (1 << a))
                             for i, (a, u, v) in enumerate(self.rows) if i not in tree)

    def representative(self, signs):
        """Normalize every tree sign to zero using the two hidden vertex colors."""
        signs = tuple(signs)
        if len(signs) != len(self.queries) or any(v not in (0, 1) for v in signs):
            raise ValueError("one sign is needed for each fundamental cycle")
        return sum(value << q.chord for q, value in zip(self.queries, signs))

    def extendible_first_word(self, normalized_signing):
        """Return one first-color word that extends on the actual signing, or None if inconsistent."""
        first_system = reduce_equations((q.first_sites, (normalized_signing >> q.chord) & 1) for q in self.queries)
        if first_system is None:
            return None
        return sum(value << (mask.bit_length()-1) for mask, value in first_system)

    def learn(self, count_ones, error_bits):
        """count_ones(mask, n) returns the parity-one count from n fresh records on the specified sites."""
        if not isinstance(error_bits, int) or error_bits < 1:
            raise ValueError("error_bits must be a positive integer")
        signs = []
        for query in self.queries:
            trials = 8*(error_bits+max(1, len(self.queries).bit_length()))*15**(2*query.rows.bit_count())
            ones = count_ones(query.first_sites, trials)
            if not isinstance(ones, int) or not 0 <= ones <= trials:
                raise ValueError("invalid count from the same-color record source")
            signs.append(int(2*ones > trials))
        representative = self.representative(signs)
        return representative, self.extendible_first_word(representative)
