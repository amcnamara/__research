"""Finite controls for the sparse four-element flow and the two-label repair."""

from collections import Counter, defaultdict
from itertools import combinations, permutations, product

from uniform_thirds_cover import cases, compile_graph


def near_flow(n, edges, near, rows):
    labels = [None] * len(rows)

    def put(i, label):
        assert labels[i] in (None, label)
        labels[i] = label

    for v in range(n):
        for row in rows[3*v:3*v+3]:
            for c, col in enumerate(row):
                put(col, 1+(c-near[v]) % 3)
    offset = 3*n
    for u, v in edges:
        for c in range(3):
            a, b = 1+(c-near[u]) % 3, 1+(c-near[v]) % 3
            for i, j, k in rows[offset:offset+3]:
                put(i, a)
                put(j, b)
                put(k, a ^ b)
            offset += 3
    for i, j, k in rows[offset:]:
        a, b = sorted({1, 2, 3} - {labels[i]})
        put(j, a)
        put(k, b)
    assert all(labels[i] ^ labels[j] ^ labels[k] == 0 for i, j, k in rows)
    assert labels.count(0) == 3
    duplicate = Counter(max(labels[i] for i in row) for row in rows if any(labels[i] == 0 for i in row))
    assert duplicate == {1: 3, 2: 3, 3: 3}
    return labels


def two_labels(rows, labels):
    """Solve XOR constraints whose nodes denote chosen physical columns; use -1 as zero."""
    zeros = [i for i, a in enumerate(labels) if a == 0]
    for excluded in (1, 2, 3):
        for bits in product(range(2), repeat=len(zeros)):
            chosen = {i for i, bit in zip(zeros, bits) if bit}
            constraints = defaultdict(list)

            def link(i, j, parity):
                constraints[i].append((j, parity))
                constraints[j].append((i, parity))

            for row in rows:
                needed = 1 - len(chosen.intersection(row))
                options = [i for i in row if labels[i] not in (0, excluded)]
                if needed < 0 or needed > len(options):
                    break
                if needed == 0 or len(options) == 1:
                    for i in options:
                        link(i, -1, needed)
                else:
                    assert len(options) == 2 and needed == 1
                    link(*options, 1)
            else:
                values = {}
                good = True
                for root in [-1, *constraints]:
                    if root in values:
                        continue
                    values[root] = 0
                    stack = [root]
                    while stack:
                        x = stack.pop()
                        for y, parity in constraints[x]:
                            value = values[x] ^ parity
                            if y in values:
                                good &= values[y] == value
                            else:
                                values[y] = value
                                stack.append(y)
                if good:
                    answer = chosen | {i for i, v in values.items() if v}
                    assert all(len(answer.intersection(row)) == 1 for row in rows)
                    return answer
    return None


def regular_fixture(n, counts):
    k = sum(counts)//3
    columns = [0]*k
    available = {}
    for c, h in enumerate(counts, 1):
        size = (n-3*k+2*h)//3
        start = len(columns)
        columns += [c]*size
        available[c] = iter(list(range(start, start+size))*3)
    rows = [[next(available[c]) for c in (1, 2, 3)] for _ in range(n-3*k)]
    zero_slots = iter(list(range(k))*3)
    for c, h in enumerate(counts, 1):
        for _ in range(h):
            rows.append([next(zero_slots), next(available[c]), next(available[c])])
    assert all(len(set(row)) == 3 for row in rows)
    assert Counter(i for row in rows for i in row) == {i: 3 for i in range(n)}
    assert all(columns[i] ^ columns[j] ^ columns[k] == 0 for i, j, k in rows)
    absent = 1 + counts.index(0)
    chosen = {i for i, c in enumerate(columns) if c in (0, absent)}
    assert all(len(chosen.intersection(row)) == 1 for row in rows)
    assert two_labels(rows, columns) is not None


def rook():
    coords = list(product(range(3), repeat=2))
    edges = [(i, j) for i, j in combinations(range(9), 2) if any(a == b for a, b in zip(coords[i], coords[j]))]
    edges.append((0, 5))
    near = [(a+b) % 3 for a, b in coords]
    solutions = [word for word in product(range(3), repeat=9) if all(word[i] != word[j] for i, j in edges)]
    assert len(solutions) == 6
    assert all({(a-b) % 3 for a, b in zip(word, near)} == {0, 1, 2} for word in solutions)
    rows, _, _, _ = compile_graph(9, edges, near, solutions[0])
    labels = near_flow(9, edges, near, rows)
    assert two_labels(rows, labels) is None
    return len(rows)


def count_core():
    graphs = 0
    for n in range(2, 5):
        pairs = list(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            edges = [e for j, e in enumerate(pairs) if (mask >> j) & 1]
            connected = {0}
            for _ in range(n):
                connected |= {v for e in edges if connected.intersection(e) for v in e}
            if len(connected) != n:
                continue
            colorings = sum(all(w[i] != w[j] for i, j in edges) for w in product(range(3), repeat=n))
            tuples = list(permutations((1, 2, 3)))
            flows = sum(all(all(a != b for a, b in zip(w[i], w[j])) for i, j in edges)
                        for w in product(tuples, repeat=n))
            assert flows == 2*colorings
            graphs += 1
    return graphs


if __name__ == '__main__':
    raw = 0
    for n, edges, near, _ in cases():
        rows, _, _, _ = compile_graph(n, edges, near, None)
        near_flow(n, edges, near, rows)
        raw += len(rows)
    fixtures = 0
    for n in (12, 15, 18):
        for counts in [(0, 0, 0), (3, 0, 0), (6, 0, 0), (3, 3, 0)]:
            for order in set(permutations(counts)):
                regular_fixture(n, list(order))
                fixtures += 1
    print('Raw near-flow rows', raw, 'rounding fixtures', fixtures,
          'two-label obstruction rows', rook(), 'connected core counts', count_core())
