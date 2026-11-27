"""Physical thirds partition, signed defect, and three holes for graph coloring."""

from collections import Counter, defaultdict
from itertools import combinations, product
from random import Random

from explicit_thirds_hub import raw_feasible


def proper_witness(n, edges):
    adj = [set() for _ in range(n)]
    for a, b in edges:
        adj[a].add(b)
        adj[b].add(a)
    order = sorted(range(n), key=lambda v: -len(adj[v]))
    word = [-1] * n

    def search(pos):
        if pos == n:
            return tuple(word)
        v = order[pos]
        used = {word[w] for w in adj[v]}
        for c in range(3):
            if c not in used:
                word[v] = c
                found = search(pos+1)
                if found is not None:
                    return found
        word[v] = -1
        return None

    return search(0)


def compile_graph(n, edges, near, proper):
    bad, = [j for j, (u, v) in enumerate(edges) if near[u] == near[v]]
    special = edges[bad][0]
    signed = []
    phases = []
    removed = set()
    positions = defaultdict(list)
    special_positions = defaultdict(list)
    rows = []

    def make(value, phase):
        idx = len(signed)
        signed.append(value)
        phases.append(phase)
        return idx

    for v in range(n):
        for _ in range(3):
            row = len(rows)
            rows.append([None, None, None])
            for c in range(3):
                positions[v, c].append((row, c))
    for j, (u, v) in enumerate(edges):
        for c in range(3):
            slack_value = 1-int(near[u] == c)-int(near[v] == c)
            slack_phase = None
            if proper is not None:
                a, b = (c-proper[u]) % 3, (c-proper[v]) % 3
                slack_phase, = set(range(3)) - {a, b}
            slack = make(slack_value, slack_phase)
            for _ in range(3):
                row = len(rows)
                rows.append([None, None, slack])
                positions[u, c].append((row, 0))
                positions[v, c].append((row, 1))
                if j == bad:
                    special_positions[c].append((row, 0))

    def equate(a, b, c):
        value = signed[a]
        assert signed[b] == signed[c] == value and value in (0, 1)
        base = phases[a]
        assert phases[b] == phases[c] == base
        left = make(1-value, None if base is None else (base+1) % 3)
        right = make(0, None if base is None else (base+2) % 3)
        rows.extend(([a, left, right], [b, left, right], [c, left, right]))

    for (v, color), cells in positions.items():
        value = int(near[v] == color)
        phase = None if proper is None else (color-proper[v]) % 3
        if v != special:
            terminals = [make(value, phase) for _ in cells]
            for (row, j), terminal in zip(cells, terminals):
                rows[row][j] = terminal
            for shift in (0, 1):
                for start in range(0, len(terminals), 3):
                    equate(*(terminals[(start+shift+j) % len(terminals)] for j in range(3)))
            continue
        selected = special_positions[color]
        others = [cell for cell in cells if cell not in selected]
        terminals = [make(value, phase) for _ in range(len(cells)-1)]
        raw_order = [terminals[0], *terminals]
        for (row, j), terminal in zip(selected+others, raw_order):
            rows[row][j] = terminal
        if value:
            removed.update(terminals[:2])
        groups = [(0, 1, 2), (1, 3, 4), (2, 3, 4)]
        for p in range(5, len(terminals), 3):
            a, b, c = groups.pop(0)
            q, r = p+1, p+2
            groups.extend([(a, p, q), (b, q, r), (c, r, p)])
        for a, b, c in groups:
            equate(terminals[a], terminals[b], terminals[c])
    packing = [int(value == 1 and i not in removed) for i, value in enumerate(signed)]
    assert len(removed) == 2
    return rows, signed, packing, phases


def verify(rows, signed, packing, phases):
    n = len(rows)
    assert len(signed) == len(packing) == len(phases) == n
    assert all(len(set(row)) == 3 for row in rows)
    assert Counter(i for row in rows for i in row) == {i: 3 for i in range(n)}
    assert signed.count(-1) == 1 and set(signed) <= {-1, 0, 1}
    assert all(sum(signed[i] for i in row) == 1 for row in rows)
    coverage = Counter(sum(packing[i] for i in row) for row in rows)
    assert coverage == {0: 3, 1: n-3}
    if phases[0] is None:
        assert all(c is None for c in phases)
        return
    covers = [{i for i, label in enumerate(phases) if label == c} for c in range(3)]
    assert all(len(cover) == n//3 for cover in covers)
    assert all(len(set(row) & cover) == 1 for row in rows for cover in covers)
    assert set.union(*covers) == set(range(n))
    assert all(not (a & b) for a, b in combinations(covers, 2))


def linearize(rows, signed, packing, phases):
    lines = [[3*i+j for i, j in product(range(3), repeat=2)
              if (i, j, (i-j) % 3)[axis] == z] for axis, z in product(range(3), repeat=2)]
    classes = [(i+j) % 3 for i, j in product(range(3), repeat=2)]
    wire_rows = [list(row) for row in rows]
    wire_signed, wire_packing, wire_phases = list(signed), list(packing), list(phases)
    for j, row in enumerate(rows):
        for k, x in enumerate(row):
            if signed[x] == -1:
                continue
            s = len(wire_signed)
            for vector in (wire_signed, wire_packing):
                mode = 0 if vector[x] else 1
                vector.extend(int(c == mode) for c in classes)
            wire_phases.extend(None if phases[x] is None else (phases[x]+c) % 3
                               for c in classes)
            wire_rows[j][k] = s
            wire_rows.extend([x if pos == 0 and v == 0 else s+v for v in line]
                             for pos, line in enumerate(lines))
    pairs = {tuple(sorted((a, b))) for row in wire_rows for a, b in combinations(row, 2)}
    assert len(pairs) == 3*len(wire_rows)
    verify(wire_rows, wire_signed, wire_packing, wire_phases)
    return len(wire_rows)


def cases():
    k4 = list(combinations(range(4), 2))
    yield 2, [(0, 1)], [0, 0], True
    yield 4, k4, [0, 0, 1, 2], True
    yield 4, k4[:-1], [0, 0, 1, 2], True
    for leaves in (1, 5, 19):
        yield leaves+2, [(0, i) for i in range(1, leaves+2)], [0, 0]+[1]*leaves, False
        yield leaves+4, k4+[(0, i+4) for i in range(leaves)], [0, 0, 1, 2]+[1]*leaves, False
    odd_wheel = [(5, i) for i in range(5)]+[(i, (i+1) % 5) for i in range(5)]
    yield 6, odd_wheel, [0, 1, 2, 1, 2, 0], False
    rng = Random(31517)
    for _ in range(24):
        n = rng.randrange(3, 9)
        near = [0, 0, 1]+[rng.randrange(3) for _ in range(n-3)]
        edges = [(0, 1)]
        for i in range(2, n):
            eligible = [v for v in range(i) if near[v] != near[i]]
            edges.append((rng.choice(eligible), i))
        for e in combinations(range(n), 2):
            if near[e[0]] != near[e[1]] and e not in edges and rng.random() < 0.65:
                edges.append(e)
        yield n, edges, near, False


if __name__ == "__main__":
    outcomes = Counter()
    degrees = set()
    for n, edges, near, with_wire in cases():
        proper = proper_witness(n, edges)
        rows, signed, packing, phases = compile_graph(n, edges, near, proper)
        verify(rows, signed, packing, phases)
        assert raw_feasible(rows) == (proper is not None)
        u, _ = next(e for e in edges if near[e[0]] == near[e[1]])
        degrees.add(sum(u in e for e in edges))
        outcomes["YES" if proper is not None else "NO"] += 1
        outcomes["raw rows"] += len(rows)
        if with_wire:
            outcomes["wire rows"] += linearize(rows, signed, packing, phases)
            outcomes["wire inputs"] += 1
    print(dict(outcomes))
    print("exceptional graph degrees", sorted(degrees))
