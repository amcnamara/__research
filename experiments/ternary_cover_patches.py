"""Exact controls for rowwise linear projections of two covering ternary words."""

from collections import Counter, defaultdict
from itertools import combinations, product

from balanced_block_occurrences import connector
from cubic_monotone_four_site_sat_gap import EDGES, regularize, structure


PLANE = tuple(product(range(3), repeat=2))
A, B = (1, 0), (0, 1)


def neg(v):
    return tuple(-x % 3 for x in v)


def dot(a, b):
    return sum(x * y for x, y in zip(a, b)) % 3


# Ports 0 and 1, followed by the edges of K5 minus 01 in lexicographic order.
EROWS = [tuple(([v] if v < 2 else []) + [i + 2 for i, edge in enumerate(EDGES) if v in edge])
         for v in range(5)]

GOOD = {
    A: (A, A, B, A, (1, 2), (2, 1), B, B, (2, 0), (2, 1), (0, 2)),
    (2, 0): (A, (2, 0), B, (2, 0), (0, 2), (2, 1), (1, 1), (1, 1), A, B, (2, 2)),
    B: (A, B, B, (1, 1), (1, 1), (1, 1), (1, 1), A, A, (1, 1), B),
}
BAD = ((1, 2), (1, 2), (2, 0), (2, 2), (1, 2), (0, 2),
       (0, 1), (2, 1), (1, 2), (0, 2), (0, 1))


def profiles(labels):
    assert all(v != (0, 0) for v in labels)
    assert all(sum(col) % 3 == 0 for col in zip(*labels))
    words = {tuple(dot(v, t) for v in labels) for t in PLANE}
    return {w for w in words if 0 not in w}


def forced_edges(words):
    for i, j in combinations(range(4), 2):
        relations = {w[i] * w[j] % 3 for w in words}
        if len(relations) == 1:
            yield i, j, relations.pop()


def sign_solve(n, edges):
    adjacency = [[] for _ in range(n)]
    for i, j, rel in edges:
        adjacency[i].append((j, rel))
        adjacency[j].append((i, rel))
    signs = [0] * n
    for root in range(n):
        if signs[root]:
            continue
        signs[root] = 1
        stack = [root]
        while stack:
            i = stack.pop()
            for j, rel in adjacency[i]:
                want = signs[i] * rel % 3
                if signs[j] == 0:
                    signs[j] = want
                    stack.append(j)
                elif signs[j] != want:
                    return None
    return signs


def patch(rows, labels):
    edges = []
    cache = {}
    for row in rows:
        key = tuple(labels[i] for i in row)
        if key not in cache:
            cache[key] = tuple(forced_edges(profiles(key)))
        for i, j, rel in cache[key]:
            edges.append((row[i], row[j], rel))
    signs = sign_solve(len(labels), edges)
    if signs:
        assert all(sum(signs[i] for i in r) % 3 == 0 for r in rows)
    return signs


def finite_controls():
    counts = Counter()
    for row in product(PLANE[1:], repeat=4):
        if any(sum(col) % 3 for col in zip(*row)):
            continue
        words = profiles(row)
        req = tuple(forced_edges(words))
        recovered = {w for w in product((1, 2), repeat=4)
                     if all(w[i] * w[j] % 3 == s for i, j, s in req)}
        assert recovered == words
        counts[len(words)] += 1
    assert counts == {2: 312, 4: 144}
    assert patch(EROWS, BAD) is None
    for i, j, block in [(5, 6, 1), (6, 8, 3), (8, 5, 2)]:
        row = EROWS[block]
        assert all(w[row.index(i)] != w[row.index(j)] for w in profiles([BAD[k] for k in row]))
    for port, labels in GOOD.items():
        assert labels[:2] == (A, port)
        signs = patch(EROWS, labels)
        assert signs and signs[0] == signs[1]
    print("All plane rows:", dict(sorted(counts.items())), "by number of profiles; "
          "three good port orbits and one contradictory triangle verified.")


def good_port_table():
    out = {}
    for first, second in product(PLANE, repeat=2):
        if (first[0] * second[1] - first[1] * second[0]) % 3 == 0:
            continue
        for pattern in GOOD.values():
            image = [tuple((x * first[i] + y * second[i]) % 3 for i in range(2))
                     for x, y in pattern]
            out[tuple(image[:2])] = image
    assert len(out) == 64
    return out


def build(source, selection, table, corrupt=False):
    labels, rows, by_variable = [], [], defaultdict(list)
    used_bad = False

    def new(v):
        labels.append(v)
        return len(labels) - 1

    def equal(u, v):
        nonlocal used_bad
        pair = (labels[u], labels[v])
        witness = table[pair]
        if corrupt and not used_bad and pair[0] == pair[1]:
            # An invertible map carrying both (1,2) ports of BAD to pair[0].
            for x, y in product(PLANE, repeat=2):
                if (x[0] * y[1] - x[1] * y[0]) % 3 == 0:
                    continue
                image = [tuple((i * x[k] + j * y[k]) % 3 for k in range(2)) for i, j in BAD]
                if tuple(image[:2]) == pair:
                    witness = image
                    used_bad = True
                    break
        indices = [u, v] + [new(lab) for lab in witness[2:]]
        rows.extend(tuple(indices[i] for i in row) for row in EROWS)

    def opposite(u, v):
        a, ap, b, bp = (new(label) for label in (A, A, neg(A), neg(A)))
        rows.append((a, ap, b, bp))
        for left, right in [(u, a), (a, ap), (v, b), (b, bp)]:
            equal(left, right)

    for clause, (i, j) in zip(source, selection):
        terminals = [B] * 3
        terminals[i], terminals[j] = A, neg(A)
        sites = tuple(new(v) for v in terminals)
        rows.append(sites + (new(neg(B)),))
        for lit, site in zip(clause, sites):
            by_variable[abs(lit)].append((site, lit < 0))
    for group in by_variable.values():
        if len(group) == 1:
            continue
        graph = {('t', i): site for i, (site, _) in enumerate(group)}
        for left, right in connector(len(group)):
            for label in (left, right):
                if label not in graph:
                    graph[label] = new(A)
            action = opposite if left[0] == 't' and group[left[1]][1] else equal
            action(graph[left], graph[right])
    assert not corrupt or used_bad
    lifted = []
    for col in zip(*labels):
        full_rows, word = regularize(rows, col)
        lifted.append([x % 3 for x in word])
    return full_rows, list(zip(*lifted))


def source_signs(source, selection):
    edges = []
    for row, (i, j) in zip(source, selection):
        a, b = row[i], row[j]
        edges.append((abs(a) - 1, abs(b) - 1, 2 if (a > 0) == (b > 0) else 1))
    return sign_solve(max(abs(lit) for row in source for lit in row), edges)


def compiler_controls():
    # Both inputs have a satisfying word. Opposite-pair selections can still conflict.
    table = good_port_table()
    choices = ((0, 1), (0, 2), (1, 2))
    sources = [((1, 2, 3), (1, 2, 4), (2, 3, 4)),
               ((-1, 2, 3), (1, 2, 4), (2, 3, -4))]
    for source in sources:
        good = bad = 0
        for selection in product(choices, repeat=3):
            w = source_signs(source, selection)
            rows, labels = build(source, selection, table)
            found = patch(rows, labels)
            assert bool(found) == bool(w)
            if w:
                good += 1
            else:
                bad += 1
        assert good and bad
        rows, labels = build(source, (choices[0],) * 3, table, corrupt=True)
        structure(rows, len(labels))
        assert patch(rows, labels) is None
        print(f"{good} consistent and {bad} inconsistent source selections on "
              f"{len(labels)} sites; planted connector contradiction verified.")


if __name__ == "__main__":
    finite_controls()
    compiler_controls()
