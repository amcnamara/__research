"""Extract a sparse subset of the field consequences from numbered bits.

No hidden parameter, SAT name, torus or designated control set is read by
the extractor. For the large numerical checks the caller passes a necessary
subset of the binary tables. Missing tables allow all settings.
"""
from collections import defaultdict
from itertools import combinations, product

from modular_transport_from_three_diagonal_bits import reduce_tables
from shared_integer_from_numbered_cubic_tables import Space, orient


class Local:
    def __init__(self, tables):
        self.g, self.fixed = reduce_tables(tables)

    def excludes(self, scope, value):
        s = tuple(sorted(scope))
        return s in self.g and tuple(value[scope.index(i)] for i in s) not in self.g[s]

    def excludes_two(self, a, b):
        return self.excludes((a, b), (1, 1))

    def implies(self, a, b):
        return self.excludes((a, b), (1, 0))

    def alphabet(self, s):
        if any(not self.excludes_two(i, j) for i, j in combinations(s, 2)):
            return False
        if len(s) == 3:
            return self.excludes(s, (0, 0, 0))
        x = s[0]
        for j, y in enumerate(s[1:-1], 1):
            z = s[-1]+2*j
            if not (self.excludes_two(x, y) and self.implies(x, z)
                    and self.implies(y, z) and self.excludes((x, y, z), (0, 0, 1))):
                return False
            x = z
        return self.excludes_two(x, s[-1]) and self.excludes((x, s[-1]), (0, 0))

    def alphabets(self, q):
        for i in sorted({i for scope in self.g for i in scope}):
            s = tuple(range(i, i+2*q, 2))
            if self.alphabet(s):
                yield s

    def shifts(self, heads, q):
        """By the public order a symbol begins at its color zero."""
        pending = set()
        for scope, good in self.g.items():
            for i in scope:
                if i not in heads:
                    continue
                for j in scope:
                    if i == j:
                        continue
                    if len(scope) == 2:
                        if self.implies(i, j):
                            for d in (0, 1):
                                start = j-2*((-d) % q)
                                if start in heads:
                                    pending.add((i, start, d, None))
                    elif len(scope) == 3 and j in heads:
                        c, = set(scope)-{i, j}
                        for e in (0, 1):
                            if self.excludes((i, j, c), (1, 0, e)):
                                pending.add((i, j, e, c))
        for i, j, d, c in sorted(pending, key=str):
            x, y = heads[i], heads[j]
            if not set(x).isdisjoint(y) or c in x or c in y:
                continue
            if c is None:
                if all(self.implies(x[r], y[r-d]) for r in range(q)):
                    yield x, y, d, c
            elif all(self.excludes((x[r], y[r-v], c), (1, 0, v ^ d))
                     for r in range(q) for v in (0, 1)):
                yield x, y, d, c

    def conservation(self, heads, q):
        sources = defaultdict(list)
        for group in heads.values():
            for a in group:
                sources[a].append(group)
        triples = set()
        for s, good in self.g.items():
            if len(s) == 3 and (1, 1, 1) not in good:
                for triple in product(*(sources[j] for j in s)):
                    if len(set().union(*triple)) == 3*q:
                        triples.add(tuple(sorted(triple)))
        for x, y, z in sorted(triples):
            for b, c in product((-1, 1), repeat=2):
                if all(self.excludes((x[i], y[j], z[k]), (1, 1, 1))
                       for i, j, k in product(range(q), repeat=3)
                       if (i+b*j+c*k) % q):
                    yield {x: 1, y: b, z: c}


def field(local, q, stats):
    heads = {s[0]: s for s in local.alphabets(q)}
    p = Space(q)
    vertices = shifts = fixed = 0
    for relation in local.conservation(heads, q):
        p.add(relation)
        vertices += 1
    for x, y, d, c in local.shifts(heads, q):
        # y is x minus (c XOR d), or a direct known shift d.
        row = {x: -1, y: 1}
        if c is None:
            row[()] = d
            fixed += 1
        else:
            row[c,] = 1-2*d
            row[()] = d
        p.add(row)
        shifts += 1
    stats[q] = len(heads), vertices, shifts, fixed, len(p.rows)
    return p


def consequences(tables, stats):
    local = Local(tables)
    return {q: field(local, q, stats) for q in (3, 5)}


def stride_results(fields):
    """Inspect all residual rows. Filter by a common ordered support."""
    by = {}
    for q, p in fields.items():
        by[q] = {}
        for i, row in p.rows.items():
            if len(i) != 1:
                continue
            ids = tuple(sorted(j[0] for j in row if j))
            if not ids or ids != tuple(range(ids[0], ids[-1]+1, 2)):
                continue
            found = orient(row, ids, q)
            if found is not None:
                by[q][ids] = found
    for ids in sorted(set.intersection(*(set(rows) for rows in by.values()))):
        specs = {q: rows[ids] for q, rows in by.items()}
        if len({s for s, _ in specs.values()}) == 1:
            yield ids, specs
