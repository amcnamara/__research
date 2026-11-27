"""Balanced ternary addition, product orientations and physical one-third packings."""

from collections import Counter, defaultdict
from itertools import combinations, product

from one_overlap_packing import scalar


TRITS = range(3)


def addition_witnesses(coefficient):
    legal = [(x, y, (x + coefficient*y) % 3) for x, y in product(TRITS, repeat=2)]
    tables = {}
    for forbidden in product(TRITS, repeat=3):
        if forbidden in legal:
            continue
        table = {}
        no_matches = []
        for point in legal:
            different = [k for k in TRITS if point[k] != forbidden[k]]
            if len(different) == 1:
                table[point] = different[0]
            elif len(different) == 2:
                missing, = set(TRITS) - set(different)
                table[point] = (missing + 1) % 3
            else:
                assert len(different) == 3
                no_matches.append(point)
        assert len(no_matches) == 3
        table.update(zip(no_matches, TRITS))
        assert Counter(table.values()) == {k: 3 for k in TRITS}
        assert all(point[k] != forbidden[k] for point, k in table.items())
        tables[forbidden] = table
    for point in product(TRITS, repeat=3):
        extendible = all(any(point[k] != forbidden[k] for k in TRITS) for forbidden in tables)
        assert extendible == (point in legal)
    return tables


def mask_graph(dimension, tables):
    seeds = list(product(TRITS, repeat=dimension))
    basis = [tuple(int(k == j) for k in range(dimension)) for j in range(dimension)]
    forms = [v for v in seeds if next((entry for entry in v if entry), 0) == 1]
    edges, masks = [], []
    values, registers = {}, {}

    def trit_register(trits):
        start = len(masks)
        masks.extend(sum(1 << i for i, val in enumerate(trits) if val == k) for k in TRITS)
        edges.extend((start+a, start+b) for a, b in combinations(TRITS, 2))
        return start

    for v in sorted(forms, key=lambda form: sum(bool(t) for t in form)):
        values[v] = [sum(a*b for a, b in zip(v, z)) % 3 for z in seeds]
        registers[v] = trit_register(values[v])
        if v in basis:
            continue
        j = max(k for k, val in enumerate(v) if val)
        prefix = tuple(0 if k == j else val for k, val in enumerate(v))
        source = [prefix, basis[j], v]
        triples = list(zip(*(values[w] for w in source)))
        assert len(set(triples)) == 9
        for forbidden, table in tables[v[j]].items():
            r = trit_register([table[point] for point in triples])
            edges.extend((r+k, registers[w]+forbidden[k]) for k, w in enumerate(source))
    for u, v in edges:
        assert not (masks[u] & masks[v])
    assert all(mask.bit_count()*3 == len(seeds) for mask in masks)
    # Exact Gram matrix over Q(omega) using the three exponent counts.
    if dimension <= 3:
        characters = [[sum(a*b for a, b in zip(v, z)) % 3 for z in seeds] for v in seeds]
        for i, left in enumerate(characters):
            for j, right in enumerate(characters):
                hist = Counter((a-b) % 3 for a, b in zip(left, right))
                assert (hist == {0: len(seeds)}) if i == j else (hist[0] == hist[1] == hist[2])
    return masks, edges


def complete_edges(masks, edges, whole):
    completed = list(edges)
    extended = list(masks)
    for u, v in edges:
        w = len(extended)
        extended.append(whole ^ (masks[u] | masks[v]))
        completed.extend([(u, w), (v, w)])
    return extended, completed


def product_with_triangle(size, edges):
    lifted = []
    for u, v in edges:
        for i, j in product(TRITS, repeat=2):
            if i != j:
                lifted.append((size*i+u, size*j+v))
    return lifted + [edges[0]]


def physical_control(masks, edges, denominator):
    whole = (1 << denominator)-1
    ymasks, yedges = complete_edges(masks, edges, whole)
    n = len(ymasks)
    jedges = product_with_triangle(n, yedges)
    planted = [i for i in TRITS for _ in ymasks]
    labels = ymasks * 3
    rows, flow = scalar(jedges, planted)
    twins = [{i for i, val in enumerate(flow) if val in (0, c)} for c in (2, 3)]
    assert len(twins[0] & twins[1]) == 1
    degree = Counter()
    neighbor = {}
    physical = []
    for u, v in jedges:
        neighbor[u], neighbor[v] = v, u
        degree[u] += 1
        degree[v] += 1
        a, b = labels[u], labels[v]
        assert not (a & b)
        physical.append(whole ^ (a | b))
        physical.extend([a, b] * 3)
    for v, deg in degree.items():
        a, b = labels[v], labels[neighbor[v]]
        physical.extend([b, whole ^ (a | b)] * (2*deg))
    assert len(rows) == len(physical)
    assert all(m.bit_count()*3 == denominator for m in physical)
    for row in rows:
        a, b, c = [physical[k] for k in row]
        assert a|b|c == whole and not ((a&b)|(a&c)|(b&c))
        assert all(len(cover.intersection(row)) == 1 for cover in twins)
    # Constant linear wire used at each nondefective incidence: test every puncture.
    points = list(product(TRITS, repeat=2))
    line_rows = [set(j for j, (x, y) in enumerate(points) if expr(x, y) % 3 == k)
                 for expr in (lambda x,y: x, lambda x,y: y, lambda x,y: y-x) for k in TRITS]
    classes = [{j for j, (x, y) in enumerate(points) if (x+y) % 3 == k} for k in TRITS]
    assert all(len(a&b) <= 1 for a, b in combinations(line_rows, 2))
    for row in line_rows:
        for port in row:
            for cls in classes:
                assert all(len(r&cls) == 1 for r in line_rows)
                assert len((row-{port})&cls) + (port in cls) == 1
    return len(rows)


def product_controls():
    squares = list(product(TRITS, repeat=2))
    maximal = []
    for mask in range(1 << len(squares)):
        chosen = [pair for k, pair in enumerate(squares) if mask >> k & 1]
        if any(a != c and b != d for (a,b), (c,d) in combinations(chosen, 2)):
            continue
        assert len(chosen) <= 3
        if len(chosen) == 3:
            assert any(len({pair[k] for pair in chosen}) == 1 for k in (0, 1))
            maximal.append(frozenset(chosen))
    assert len(set(maximal)) == 6
    # Direct candidate enumeration on (H Cartesian K3) categorical K3.
    tested = 0
    for positive in (False, True):
        edges = [e for e in combinations(range(4), 2) if e != (0,1) and (e != (2,3) or not positive)]
        feasible = []
        for blocks in product(maximal, repeat=4):
            if any(i == j and u != v for a,b in edges for i,u in blocks[a] for j,v in blocks[b]):
                continue
            if (0,0) in blocks[0] and (0,1) in blocks[1]:
                continue
            feasible.append(blocks)
            vertical = all(len({i for i,_ in block}) == 1 for block in blocks)
            horizontal = all(block == blocks[0] and len({y for _,y in block}) == 1 for block in blocks)
            assert vertical != horizontal
            if vertical and not positive:
                assert all(i != 0 for i,_ in blocks[0])
        assert any(all((0,y) in blocks[0] for y in TRITS) for blocks in feasible) == positive
        tested += len(feasible)
    return tested


if __name__ == '__main__':
    tables = {c: addition_witnesses(c) for c in (1, 2)}
    counts = Counter()
    for d in (2, 3, 4):
        masks, edges = mask_graph(d, tables)
        counts['balanced graph vertices'] += len(masks)
        counts['balanced graph edges'] += len(edges)
        if d == 2:
            counts['full scalar rows'] = physical_control(masks, edges, 3**d)
    counts['saturated orientation masks'] = product_controls()
    print(dict(counts))
