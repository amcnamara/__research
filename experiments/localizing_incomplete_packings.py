"""Check physical one-overlap gluing and three-color tree patches."""

from collections import defaultdict, deque
from fractions import Fraction
from itertools import combinations, product

from one_overlap_packing import scalar
from uniform_thirds_cover import cases, proper_witness


def conflict(rows):
    adj = defaultdict(set)
    for row in rows:
        for x, y in combinations(row, 2):
            adj[x].add(y)
            adj[y].add(x)
    return adj


def distances(adj, start):
    d = {start: 0}
    queue = deque([start])
    while queue:
        x = queue.popleft()
        for y in adj[x]:
            if y not in d:
                d[y] = d[x]+1
                queue.append(y)
    return d


def outside_pieces(rows, p, q, n):
    r = set(range(n)) - p - q
    for row in rows:
        available = sorted(r.intersection(row))
        if len(available) > 1:
            r.remove(available[0])
    for part in (p, q, r):
        assert all(len(part.intersection(row)) <= 1 for row in rows)
    return [p, q, r]


def verify_glue(rows, d, outer, inner, radius, correlated):
    total = 0
    counts = defaultdict(int)
    labels = len(inner)
    for j in range(1, radius+1):
        for a, i in enumerate(inner):
            outs = [outer[a % 3]] if correlated else outer
            for o in outs:
                merged = {v for v in i if d[v] < j} | {v for v in o if d[v] > j}
                assert all(len(merged.intersection(row)) <= 1 for row in rows)
                for v in merged:
                    counts[v] += 1
                total += 1
    delta = max(abs(Fraction(sum(v in i for i in inner), labels)-Fraction(1, 3))
                for v in d if d[v] < radius)
    for v, a in d.items():
        value = Fraction(counts[v], total)
        assert abs(value-Fraction(1, 3)) <= delta + Fraction(1, 3*radius)
        if not delta:
            assert value == Fraction(radius - int(1 <= a <= radius), 3*radius)
    return total


def physical_controls():
    graphs = packs = 0
    for n, edges, plant, _ in cases():
        rows, flow = scalar(edges, plant)
        z = flow.index(0)
        s, _ = next((a, b) for a, b in edges if plant[a] == plant[b])
        p, q = [{i for i, value in enumerate(flow) if value in (0, c)}
                for c in ({1, 2, 3} - {plant[s]+1})]
        d = distances(conflict(rows), z)
        if len(d) != len(rows):
            continue
        outer = outside_pieces(rows, p, q, len(rows))
        assert all(sum(v in part for part in outer) == 1 for v, k in d.items() if k > 1)
        proper = proper_witness(n, edges)
        for radius in (1, 2, 3, 5):
            if proper:
                good_rows, labels = scalar(edges, proper)
                assert good_rows == rows
                inner = [{i for i, l in enumerate(labels) if l == c} for c in (1, 2, 3)]
                packs += verify_glue(rows, d, outer, inner, radius, True)
                # A nonuniform local mixture need not be mutually coupled with the outside.
                packs += verify_glue(rows, d, outer, inner + [set()], radius, False)
            else:
                packs += verify_glue(rows, d, outer, outer + [set()], radius, False)
        graphs += 1
    return graphs, packs


def tree_controls():
    totals = sites = 0
    for radius in (1, 2, 3, 4):
        labels = [3]  # bit 1 = P, bit 2 = Q
        colors = [0]
        rows = []
        current = [0]
        for depth in range(radius + 1):
            next_layer = []
            for v in current:
                children = {3: (0, 0), 2: (1, 0), 1: (2, 0), 0: (1, 2)}[labels[v]]
                for _ in range(3 if depth == 0 else 2):
                    i = len(labels)
                    rows.append((v, i, i+1))
                    labels.extend(children)
                    colors.extend(sorted({0, 1, 2}-{colors[v]}))
                    next_layer.extend((i, i+1))
            current = next_layer
        p = {i for i, a in enumerate(labels) if a & 1}
        q = {i for i, a in enumerate(labels) if a & 2}
        assert p & q == {0}
        d = distances(conflict(rows), 0)
        outer = outside_pieces(rows, p, q, len(labels))
        inner = [{i for i, c in enumerate(colors) if c == k} for k in range(3)]
        totals += verify_glue(rows, d, outer, inner, radius, True)
        sites += len(labels)
    return totals, sites


def field_flow_controls():
    fano = sorted({tuple(sorted((a-1, b-1, (a ^ b)-1)))
                   for a, b in combinations(range(1, 8), 2)})
    assert len(fano) == 7
    count = 0
    for rows in [[(0, 1, 2)]*3, fano]:
        n = len(rows)
        adj = conflict(rows)
        for labels in product(range(4), repeat=n):
            if any(labels[a] ^ labels[b] ^ labels[c] for a, b, c in rows):
                continue
            zeros = {i for i, x in enumerate(labels) if x == 0}
            classes = [{i for i, x in enumerate(labels) if x == a} for a in (1, 2, 3)]
            for row in rows:
                for part in classes:
                    repeated = sorted(part.intersection(row))
                    if len(repeated) > 1:
                        part.remove(repeated[0])
            assert all(len(part.intersection(row)) <= 1 for part in classes for row in rows)
            missing = set(range(n)) - set.union(*classes)
            assert len(missing) <= 4*len(zeros)
            assert all(i in zeros or zeros.intersection(adj[i]) for i in missing)
            count += 1
    return count


if __name__ == "__main__":
    print(f"{field_flow_controls()} cubic F4 row-sum flow repairs")
    graphs, packs = physical_controls()
    tree_packs, sites = tree_controls()
    print(f"{graphs} raw one-overlap systems, {packs} physical packing checks")
    print(f"{tree_packs} equally weighted tree-patch packings, {sites} exact site marginals")
