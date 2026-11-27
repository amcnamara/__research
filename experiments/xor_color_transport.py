"""Exact finite controls for the bounded-degree 3-color XOR gadget."""

from collections import Counter
from itertools import permutations, product
from math import isqrt
from random import Random


PALETTE = (0, 1, 2)


def candidates(ports):
    """Lexicographically first best rainbow extension."""
    return min(permutations(PALETTE),
               key=lambda colors: sum(a == b for a, b in zip(colors, ports)))


def triangle_cost(inputs, colors):
    return (sum(colors[j] == colors[(j+1) % 3] for j in range(3)) +
            sum(a == b for a, b in zip(colors, inputs)))


def literal_gate_tables():
    best = {}
    for inputs in product(PALETTE, repeat=3):
        best[inputs] = min(triangle_cost(inputs, colors) for colors in product(PALETTE, repeat=3))
    for inputs in product(range(2), repeat=3):
        assert best[inputs] == int(len(set(inputs)) == 1)
        assert triangle_cost(inputs, candidates(inputs)) == best[inputs]
    for l, m, n in product(range(2), repeat=3):
        cost = min((t == s) + (t == 2) + (s == 2) + best[l, m, t] + best[s, n, 0]
                   for t, s in product(PALETTE, repeat=2))
        t = int(not (l or m))
        assert cost == int(not (l or m or n))
        assert best[l, m, t] + best[1-t, n, 0] == cost
    for left, right in product(PALETTE, repeat=2):
        extensions = [(a, b) for a, b in product(PALETTE, repeat=2)
                      if a != b and left not in (a, b) and right not in (a, b)]
        assert len(extensions) == 2*int(left == right)
    return len(best), 8, 9


def coloring_graph(n, rows, word):
    colors, edges = [], []

    def vertex(color):
        colors.append(color)
        return len(colors)-1

    def edge(u, v, row=None):
        assert u != v
        edges.append((u, v, row))

    def duplicate(parent):
        child = vertex(colors[parent])
        a, b = (vertex(c) for c in PALETTE if c != colors[parent])
        for u, v in ((a, b), (parent, a), (parent, b), (child, a), (child, b)):
            edge(u, v)
        return child

    def ports(root, count):
        if count < 2:
            return [root] if count else []
        return (ports(duplicate(root), count//2) +
                ports(duplicate(root), count-count//2))

    def triangle(inputs, row):
        nodes = [vertex(x) for x in candidates(tuple(colors[u] for u in inputs))]
        for j in range(3):
            edge(nodes[j], nodes[(j+1) % 3], row)
            edge(nodes[j], inputs[j], row)

    f, t, blue = [vertex(c) for c in PALETTE]
    for u, v in ((f, t), (f, blue), (t, blue)):
        edge(u, v)
    all_clauses = [(e, scope, corner) for e, (scope, rhs) in enumerate(rows)
                   for corner in range(8) if (corner.bit_count() & 1) != rhs]
    blue_ports = ports(blue, 2*n + 2*len(all_clauses))
    false_ports = ports(f, len(all_clauses))
    roots = []
    counts = [[0, 0] for _ in range(n)]
    for _, scope, corner in all_clauses:
        for j, i in enumerate(scope):
            counts[i][(corner >> j) & 1] += 1
    taps = []
    for i in range(n):
        x = (word >> i) & 1
        pos, neg = vertex(x), vertex(1-x)
        roots.append(pos)
        edge(pos, neg)
        for u in (pos, neg):
            edge(u, blue_ports.pop())
        taps.append([ports(pos, counts[i][0]), ports(neg, counts[i][1])])
    for e, scope, corner in all_clauses:
        ls = [taps[i][(corner >> j) & 1].pop() for j, i in enumerate(scope)]
        value = int(not (colors[ls[0]] or colors[ls[1]]))
        sel, opposite = vertex(value), vertex(1-value)
        for u in (sel, opposite):
            edge(u, blue_ports.pop(), e)
        edge(sel, opposite, e)
        triangle((ls[0], ls[1], sel), e)
        triangle((opposite, ls[2], false_ports.pop()), e)
    assert not blue_ports and not false_ports
    return edges, colors, roots, t


def check_xor_color_gadget():
    triangle_cases, clause_cases, diamond_cases = literal_gate_tables()
    words, sizes = 0, set()
    for rhs in product(range(2), repeat=2):
        rows = [((0, 1, 2), rhs[0]), ((1, 2, 3), rhs[1])]
        topology = None
        truth_tables = []
        for x in range(16):
            edges, colors, roots, t = coloring_graph(4, rows, x)
            if topology is None:
                topology = edges
            assert topology == edges
            assert len({(min(u,v), max(u,v)) for u,v,_ in edges}) == len(edges)
            degrees = [0]*len(colors)
            for u, v, _ in edges:
                degrees[u] += 1
                degrees[v] += 1
            assert max(degrees) <= 6
            misses = [e for u, v, e in edges if colors[u] == colors[v]]
            wrong = [e for e, (scope, b) in enumerate(rows)
                     if (sum((x >> i) & 1 for i in scope) & 1) != b]
            assert sorted(misses) == wrong
            for perm in permutations(PALETTE):
                decoded = sum((perm[colors[v]] == perm[colors[t]]) << i
                              for i, v in enumerate(roots))
                assert decoded == x
            truth_tables.append(colors)
            words += 1
            sizes.add((len(colors), len(edges), max(degrees)))
        for v in range(len(truth_tables[0])):
            depends = {i for i in range(4) if any(truth_tables[x][v] != truth_tables[x ^ (1 << i)][v]
                                                  for x in range(16))}
            assert any(depends <= set(scope) for scope, _ in rows)
    return triangle_cases, clause_cases, diamond_cases, words, sorted(sizes)


def square_links(q):
    links = []
    for i, j in product(range(q), repeat=2):
        here = q*i+j
        for u, v in ((i+2*j, j), (i+2*j+1, j), (i, j+2*i), (i, j+2*i+1)):
            other = q*(u % q)+(v % q)
            if here != other:
                links.append((here, other))
    return links


def robust_graph(n, tests, word):
    q = max(4, isqrt(n + len(tests)-1)+1)
    colors, edges, owners = [], [], []

    def vertex(value, owner):
        colors.append(value)
        owners.append(owner)
        return len(colors)-1

    def edge(u, v, kind, index):
        edges.append((u, v, kind, index))

    palettes = [tuple(vertex(c, v) for c in PALETTE) for v in range(q*q)]
    for i, tri in enumerate(palettes):
        for j in range(3):
            edge(tri[j], tri[(j+1) % 3], 'palette', i)
    diamonds = []
    for link, (left, right) in enumerate(square_links(q)):
        for c in PALETTE:
            u, v = palettes[left][c], palettes[right][c]
            a, b = tuple(vertex(z, left) for z in PALETTE if z != c)
            diamonds.append((u, v, a, b))
            for i, j in ((a, b), (u, a), (u, b), (v, a), (v, b)):
                edge(i, j, 'diamond', link)
    literals = []
    for i in range(n):
        value = (word >> i) & 1
        pos, neg = vertex(value, i), vertex(1-value, i)
        literals.append((pos, neg))
        for u, v in ((pos, neg), (pos, palettes[i][2]), (neg, palettes[i][2])):
            edge(u, v, 'variable', i)
    for j, (scope, rhs) in enumerate(tests):
        owner = n+j
        f, t, blue = palettes[owner]
        if len(scope) == 1:
            edge(literals[scope[0]][0], (t, f)[rhs], 'test', j)
            continue
        for corner in range(8):
            if corner.bit_count() % 2 == rhs:
                continue
            ls = [literals[u][(corner >> k) & 1] for k, u in enumerate(scope)]
            value = int(not (colors[ls[0]] or colors[ls[1]]))
            a, b = vertex(value, owner), vertex(1-value, owner)
            for u, v in ((a, b), (a, blue), (b, blue)):
                edge(u, v, 'test', j)
            for ports in ((ls[0], ls[1], a), (b, ls[2], f)):
                tri = [vertex(z, owner) for z in candidates(tuple(colors[u] for u in ports))]
                for i in range(3):
                    edge(tri[i], tri[(i+1) % 3], 'test', j)
                    edge(tri[i], ports[i], 'test', j)
    return colors, edges, owners, palettes, diamonds, literals


def palette_bounds(palette_values, links):
    classes = Counter(palette_values)
    mode = max(classes, key=classes.get)
    reference = mode if len(set(mode)) == 3 else PALETTE
    defects = sum(len(set(v)) != 3 for v in palette_values)
    crossings = sum(palette_values[i] != palette_values[j] for i, j in links)
    different = sum(v != reference for v in palette_values)
    assert different <= defects + 5*crossings
    return reference, different


def robust_controls():
    rng = Random(42311)
    links = square_links(4)
    # Exhaust the exact integral cut inequality on the side-four host.
    for mask in range(1 << 16):
        cut = sum(((mask >> x) ^ (mask >> y)) & 1 for x, y in links)
        small = min(mask.bit_count(), 16-mask.bit_count())
        assert 5*cut >= 2*small
    # Include illegal modal triples and three or more competing frames.
    permlist = list(permutations(PALETTE))
    illegal = [(0, 0, 0), (0, 1, 1), (2, 1, 2)]
    for _ in range(2000):
        palette_values = [rng.choice(permlist + illegal) for _ in range(16)]
        palette_bounds(palette_values, links)
    covers = [(0, 1, 2), (1, 2, 3), (1,), (3,)]
    n, q, checked, approximate = 4, 4, 0, 0
    max_degree = max(sum(i in scope for scope in covers) for i in range(n))

    def score(word, tests):
        return [j for j, (scope, rhs) in enumerate(tests)
                if sum((word >> i) & 1 for i in scope) % 2 != rhs]

    def round_check(colors, edges, palettes, literals, tests):
        frames = [tuple(colors[u] for u in tri) for tri in palettes]
        reference, different = palette_bounds(frames, links)
        failed = Counter(kind for u, v, kind, _ in edges if colors[u] == colors[v])
        assert different <= failed['palette'] + 5*failed['diamond']
        decoded = sum((colors[u] == reference[1]) << i for i, (u, _) in enumerate(literals))
        loss = len(score(decoded, tests))
        assert loss <= max_degree*(different+failed['variable'])+failed['test']
        assert loss <= 5*max_degree*sum(failed.values())
        return decoded

    for rhs in product(range(2), repeat=len(covers)):
        tests = list(zip(covers, rhs))
        for w in range(1 << n):
            colors, edges, owners, palettes, diamonds, literals = robust_graph(n, tests, w)
            deg = Counter(u for a, b, _, _ in edges for u in (a, b))
            assert max(deg.values()) <= max(26, 2+2*max_degree)
            bad = [(kind, j) for u, v, kind, j in edges if colors[u] == colors[v]]
            assert bad == [('test', j) for j in score(w, tests)]
            assert round_check(colors, edges, palettes, literals, tests) == w
            checked += 1
            if w % 4:
                continue
            for trial in range(3):
                frames = [rng.choice(permlist) if rng.randrange(trial+2)==0 else PALETTE
                          for _ in range(q*q)]
                changed = [frames[owner][c] for c, owner in zip(colors, owners)]
                for u, v, a, b in diamonds:
                    endpoints = changed[u], changed[v]
                    # Independently optimize each diamond under the permuted endpoints.
                    changed[a], changed[b] = min(product(PALETTE, repeat=2),
                        key=lambda pair: int(pair[0] == pair[1]) +
                            sum(c == d for c in pair for d in endpoints))
                if trial == 1:
                    for tri in palettes[:9]:
                        changed[tri[2]] = changed[tri[1]]
                elif trial == 2:
                    for _ in range(15):
                        changed[rng.randrange(len(changed))] = rng.choice(PALETTE)
                round_check(changed, edges, palettes, literals, tests)
                approximate += 1
    return 1 << 16, 2000, checked, approximate

if __name__ == '__main__':
    print('Triangle, clause, diamond, full XOR word cases, graph sizes (vertices, edges, degree)')
    print(check_xor_color_gadget())
    print("Square cuts, palette partitions, canonical row/pin colorings, perturbed colorings")
    print(robust_controls())
