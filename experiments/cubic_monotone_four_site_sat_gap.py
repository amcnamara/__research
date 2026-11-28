"""Verify signed port costs, optimum decoding and all-positive degree regularity."""

from collections import Counter, defaultdict
from itertools import combinations, product

from balanced_block_occurrences import connector, connector_minimum


def signs(n):
    return product((-1, 1), repeat=n)


def cost(row, word):
    return sum(word[v] for v in row) ** 2 // 4


EDGES = [edge for edge in combinations(range(5), 2) if edge != (0, 1)]


def equality_table():
    table = {}
    for u, v in signs(2):
        best = None
        for private in signs(9):
            totals = [u, v, 0, 0, 0]
            for (i, j), s in zip(EDGES, private):
                totals[i] += s
                totals[j] += s
            candidate = (sum(s * s // 4 for s in totals), private)
            if best is None or candidate < best:
                best = candidate
        assert best[0] == int(u != v)
        table[u, v] = best
    return table


def opposition_table(eq):
    table = {}
    for u, v in signs(2):
        choices = []
        for a, ap, b, bp in signs(4):
            total = (a + ap + b + bp) ** 2 // 4
            total += sum(eq[i, j][0] for i, j in [(u, a), (a, ap), (v, b), (b, bp)])
            choices.append((total, (a, ap, b, bp)))
        table[u, v] = min(choices)
        assert table[u, v][0] == int(u == v)
    return table


def positive_instance(source, source_word, eq, opp):
    blocks, values = [], []

    def new(value):
        values.append(value)
        return len(values) - 1

    def add_equal(u, v):
        rows = [[u], [v], [], [], []]
        for (i, j), value in zip(EDGES, eq[values[u], values[v]][1]):
            edge = new(value)
            rows[i].append(edge)
            rows[j].append(edge)
        blocks.extend(tuple(row) for row in rows)

    def add_opposite(u, v):
        center = tuple(new(x) for x in opp[values[u], values[v]][1])
        a, ap, b, bp = center
        blocks.append(center)
        for left, right in [(u, a), (a, ap), (v, b), (b, bp)]:
            add_equal(left, right)

    groups = defaultdict(list)
    for row in source:
        sites = []
        for lit in row:
            x = abs(lit) - 1
            site = new(source_word[x] if lit > 0 else -source_word[x])
            sites.append(site)
            groups[x].append((site, lit < 0))
        sites.append(new(-1 if sum(values[i] for i in sites) > 0 else 1))
        blocks.append(tuple(sites))
    for x, group in groups.items():
        if len(group) == 1:
            continue
        graph = {('t', i): site for i, (site, _) in enumerate(group)}
        for left, right in connector(len(group)):
            for label in (left, right):
                if label not in graph:
                    graph[label] = new(source_word[x])
            opposite = left[0] == 't' and group[left[1]][1]
            operation = add_opposite if opposite else add_equal
            operation(graph[left], graph[right])
    return blocks, values


def regularize(blocks, word):
    n = len(word)
    degrees = Counter(x for row in blocks for x in row)
    assert set(degrees) == set(range(n))
    rows, witness = [], []
    for layer in range(16):
        rows.extend(tuple(layer * n + x for x in row) for row in blocks)
        i, j = divmod(layer, 4)
        witness.extend((-value if (i + j) % 2 else value) for value in word)
    for x, degree in degrees.items():
        assert 1 <= degree <= 3
        if degree <= 2:
            for i in range(4):
                rows.append(tuple((4 * i + j) * n + x for j in range(4)))
        if degree == 1:
            for j in range(4):
                rows.append(tuple((4 * i + j) * n + x for i in range(4)))
    return rows, witness


def structure(rows, n):
    degrees, pairs = Counter(), set()
    parent = list(range(n))

    def root(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for row in rows:
        assert len(set(row)) == len(row) == 4
        degrees.update(row)
        for i, j in combinations(sorted(row), 2):
            assert (i, j) not in pairs
            pairs.add((i, j))
        for x in row[1:]:
            parent[root(x)] = root(row[0])
    assert set(degrees.values()) == {3} and len(degrees) == n
    assert len({root(x) for x in range(n)}) == 1


def exact_split_test(source):
    # For a fixed assignment to all twelve evaluated occurrence terminals, optimize
    # every disjoint connector independently by a min cut on the decoded signs.
    cuts = {w: connector_minimum(4, w) for w in signs(4)}
    best = 100
    for terminals in signs(12):
        groups = [tuple(terminals[3*j+i] * (1 if source[j][i] > 0 else -1)
                        for j in range(4)) for i in range(3)]
        decoded = [1 if sum(group) >= 0 else -1 for group in groups]
        original = source_loss(source, decoded)
        work = sum(abs(sum(terminals[3*j:3*j+3])) == 3 for j in range(4))
        actual = work + sum(cuts[group] for group in groups)
        assert actual >= original
        best = min(best, actual)
    assert best == 1


def source_loss(source, word):
    return sum(abs(sum(word[abs(lit)-1] * (1 if lit > 0 else -1)
                       for lit in row)) == 3 for row in source)


if __name__ == '__main__':
    eq = equality_table()
    opp = opposition_table(eq)
    no_source = [(1, 2*b, 3*c) for b, c in signs(2)]
    exact_split_test(no_source)
    for source in (no_source, no_source[:-1]):
        counts = []
        for case, old_word in enumerate(signs(3)):
            blocks, word = positive_instance(source, old_word, eq, opp)
            rows, witness = regularize(blocks, word)
            if case == 0:
                structure(rows, len(witness))
            loss = sum(cost(row, witness) for row in rows)
            assert loss == 16 * source_loss(source, old_word)
            counts.append(loss)
        print(f"{len(source)} signed rows -> {len(rows)} positive blocks, "
              f"{len(witness)} degree-three sites, minimum lifted loss {min(counts)}.")
    print("All 4,096 terminal configurations satisfy majority decoding; all port costs matched.")
