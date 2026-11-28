"""Check two covering ternary words and the effect of marking one literal per row."""

from collections import defaultdict
from itertools import combinations, product

from balanced_block_occurrences import connector
from cubic_monotone_four_site_sat_gap import EDGES, regularize

EQUAL = (1, 2, 2, 2, 1, 2, 2, 1, 1)
UNEQUAL = (0, 0, 2, 1, 2, 1, 0, 2, 1)
HOMOGENEOUS = (1, 1, 1, 1, 1, 1, 2, 2, 2)
PATCH = ((1, 2), (2, 0), (0, 2), (1, 2), (2, 0))


def check_unequal_template():
    assert PATCH[0][0] == 1 and 2 * PATCH[1][0] % 3 == 1
    for edge, u, v in zip(EDGES, UNEQUAL, HOMOGENEOUS):
        values = {(PATCH[i][0] * u + PATCH[i][1] * v) % 3 for i in edge}
        assert len(values) == 1 and 0 not in values


def build(source, marks):
    rows, first, second = [], [], []
    terminals = defaultdict(list)

    def new(a, b=0):
        first.append(a % 3)
        second.append(b % 3)
        return len(first) - 1

    def equal(i, j):
        template = EQUAL if first[i] == first[j] else UNEQUAL
        local = [[i], [j], [], [], []]
        for (p, q), a, b in zip(EDGES, template, HOMOGENEOUS):
            k = new(first[i] * a, b)
            local[p].append(k)
            local[q].append(k)
        rows.extend(tuple(row) for row in local)

    def opposite(i, j):
        center = tuple(new(a) for a in (1, 1, -1, -1))
        a, ap, b, bp = center
        rows.append(center)
        for left, right in ((i, a), (a, ap), (j, b), (b, bp)):
            equal(left, right)

    for clause, mark in zip(source, marks):
        row = []
        for pos, literal in enumerate(clause):
            vertex = new(-1 if pos == mark else 1)
            row.append(vertex)
            terminals[abs(literal)].append((vertex, literal < 0))
        rows.append(tuple(row + [new(-1)]))

    for uses in terminals.values():
        if len(uses) < 2:
            continue
        graph = {('t', j): site for j, (site, _) in enumerate(uses)}
        for left, right in connector(len(uses)):
            for label in (left, right):
                if label not in graph:
                    graph[label] = new(1)
            join = opposite if left[0] == 't' and uses[left[1]][1] else equal
            join(graph[left], graph[right])

    lifted, u = regularize(rows, first)
    _, v = regularize(rows, second)
    assert all(a % 3 or b % 3 for a, b in zip(u, v))
    assert all(sum(w[i] for i in row) % 3 == 0 for row in lifted for w in (u, v))
    return lifted, u, v


def locally_patchable(rows, u, v):
    """Intersect the allowed nonzero linear images on each row by signed equalities."""
    graph = defaultdict(list)
    for row in rows:
        patterns = {tuple((a * u[i] + b * v[i]) % 3 for i in row)
                    for a, b in product(range(3), repeat=2)}
        patterns = {p for p in patterns if all(p)}
        assert len(patterns) in (2, 4)
        relations = []
        for i, j in combinations(range(4), 2):
            signs = {p[i] * p[j] % 3 for p in patterns}
            if len(signs) == 1:
                s = next(iter(signs))
                relations.append((i, j, s))
                graph[row[i]].append((row[j], s))
                graph[row[j]].append((row[i], s))
        assert len(patterns) == sum(all(p[i] * p[j] % 3 == s for i, j, s in relations)
                                    for p in product((1, 2), repeat=4))
    signs = {}
    for root in list(graph):
        if root in signs:
            continue
        signs[root] = 1
        stack = [root]
        while stack:
            x = stack.pop()
            for y, s in graph[x]:
                z = signs[x] * s % 3
                if y in signs:
                    if signs[y] != z:
                        return False
                else:
                    signs[y] = z
                    stack.append(y)
    assert all(sum(signs[i] for i in row) % 3 == 0 for row in rows)
    return True


def source_marks(source):
    found = set()
    n = max(abs(i) for row in source for i in row)
    for w in product((-1, 1), repeat=n):
        marks = []
        for row in source:
            actual = [w[abs(i) - 1] * (1 if i > 0 else -1) for i in row]
            if abs(sum(actual)) == 3:
                break
            marks.append(actual.index(-sum(actual)))
        else:
            found.add(tuple(marks))
    return found


if __name__ == '__main__':
    check_unequal_template()
    for source in (((1, 2, 3), (1, 4, 2)), ((1, -2, 3), (-1, 4, 2))):
        valid = source_marks(source)
        tested = set()
        for marks in product(range(3), repeat=len(source)):
            rows, u, v = build(source, marks)
            if locally_patchable(rows, u, v):
                tested.add(marks)
        assert tested == valid
        assert valid and len(valid) < 9
        print(f"{len(rows)} regular blocks, {len(u)} sites, {len(valid)}/9 marks patch.")
    no = [(1, 2*s, 3*t) for s, t in product((-1, 1), repeat=2)]
    assert not source_marks(no)
    rows, u, v = build(no, (2, 2, 2, 2))
    assert not locally_patchable(rows, u, v)
    print(f"NO with {len(rows)} regular blocks and {len(u)} sites has a two-word cover.")
