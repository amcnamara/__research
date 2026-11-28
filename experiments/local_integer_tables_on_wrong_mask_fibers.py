"""Signed-integer local tables on a separately checked false coloring mode."""
from collections import Counter
from itertools import combinations, permutations, product


REAL_EDGE = ((0, 1, 1), (1, 0, 1), (1, 1, 0))  # Scale six.
INT_EDGE = ((0, 1, 0), (0, 0, 0), (1, -1, 0))
VERTICES = tuple(range(4))
COLORS = tuple(range(3))
EDGES = tuple(combinations(VERTICES, 2))


def local_mode_geometry():
    words = list(product(COLORS, repeat=4))
    assert not any(all(w[i] != w[j] for i, j in EDGES) for w in words)
    assert max(sum(w[i] != w[j] for i, j in EDGES) for w in words) == 5
    # Both table systems are normalized and agree under both projections.
    for tab, marg in ((INT_EDGE, (1, 0, 0)), (REAL_EDGE, (2, 2, 2))):
        assert tuple(map(sum, tab)) == tuple(map(sum, zip(*tab))) == marg
        assert all(tab[i][i] == 0 for i in COLORS)
    perms = list(permutations(COLORS))
    for coord in combinations(range(3), 2):
        projected = Counter(tuple(w[i] for i in coord) for w in perms)
        assert all(projected[i, j] == REAL_EDGE[i][j] for i, j in product(COLORS, repeat=2))
    # At level three each color occurs once on every allowed triple.
    # Therefore all sums over three singleton weights equal one. Pairwise
    # subtractions force equality of all four weights, leaving 3p = 1.
    incidence = [tuple(int(v != missing) for v in VERTICES) for missing in VERTICES]
    for a, b in EDGES:
        diff = tuple(x-y for x, y in zip(incidence[a], incidence[b]))
        assert diff[a] == -1 and diff[b] == 1 and sum(map(abs, diff)) == 2
    assert sum(incidence[0]) == 3
    assert all(sum(z == color for z in w) == 1 for color in COLORS for w in perms)
    return len(words), len(perms)


def majority_word(bit, mask, parity):
    return next(x for x in range(8) if (x.bit_count() >= 2) == bit
                and (x & mask).bit_count() % 2 == parity)


def one_symbol_coordinates(masks, target, initial):
    # Eight blocks code the color bits at the four vertices. The ninth is a
    # free dormant-mode block, whose logical bit can here be fixed at zero.
    assert len(masks) == 9 and any(masks)
    pivot = next(i for i, h in enumerate(masks) if h)
    variables = []
    prefix = initial
    for block, mask in enumerate(masks):
        site = block // 2 if block < 8 else 0
        contribution = (target ^ initial) if block == pivot else 0
        code = [majority_word((color >> (block % 2)) & 1 if block < 8 else 0, mask, contribution)
                for color in COLORS]
        running = [prefix]*3
        for j in range(3):
            bits = [(a >> j) & 1 for a in code]
            variables.append((site, bits))
            for c in COLORS:
                running[c] ^= ((mask >> j) & 1) * bits[c]
            variables.append((site, running.copy()))
        prefix ^= contribution
        assert running == [prefix]*3
    assert prefix == target
    return variables


def pushforward(x, y, table):
    i, row_x = x
    j, row_y = y
    result = [[0, 0], [0, 0]]
    if i == j:
        for a, weight in enumerate(map(sum, table)):
            result[row_x[a]][row_y[a]] += weight
    else:
        for a, b in product(COLORS, repeat=2):
            weight = table[a][b] if i < j else table[b][a]
            result[row_x[a]][row_y[b]] += weight
    return result


def pushed_tables():
    masks = [(1, 2, 3, 4, 5, 6, 7, 0, 1), (0, 0, 0, 0, 0, 0, 0, 0, 7),
             (0, 0, 0, 0, 0, 0, 3, 0, 0)]
    comparisons = 0
    for mask, target, initial in product(masks, range(2), range(2)):
        variables = one_symbol_coordinates(mask, target, initial)
        singles = {scale: [list(map(sum, pushforward(x, x, table))) for x in variables]
                   for scale, table in ((1, INT_EDGE), (6, REAL_EDGE))}
        for i, j in combinations(range(len(variables)), 2):
            signed = pushforward(variables[i], variables[j], INT_EDGE)
            positive = pushforward(variables[i], variables[j], REAL_EDGE)
            for scale, tab in ((1, signed), (6, positive)):
                assert list(map(sum, tab)) == singles[scale][i]
                assert list(map(sum, zip(*tab))) == singles[scale][j]
                assert sum(map(sum, tab)) == scale
            assert all(not signed[a][b] or positive[a][b] > 0 for a, b in product(range(2), repeat=2))
            comparisons += 1
        for scale in (1, 6):
            assert singles[scale][-1][target] == scale
    return comparisons


def complete_bidirected(n):
    return {i: set(range(n))-{i} for i in range(n)}


def line_digraph(graph):
    return {(u, v): {(v, w) for w in graph[v]} for u, neighbors in graph.items() for v in neighbors}


def relabel(graph, seed):
    from random import Random
    keys = list(graph)
    labels = list(range(len(keys)))
    Random(seed).shuffle(labels)
    perm = dict(zip(keys, labels))
    return {perm[v]: {perm[w] for w in nbrs} for v, nbrs in graph.items()}


def recover_root(graph):
    heads = {e: frozenset(nbrs) for e, nbrs in graph.items()}
    classes = set(heads.values())
    if frozenset() in classes:
        return None
    tail = {}
    for block in classes:
        for e in block:
            if e in tail or e not in graph:
                return None
            tail[e] = block
    if set(tail) != set(graph):
        return None
    endpoints = {e: (tail[e], heads[e]) for e in graph}
    root = {block: set() for block in classes}
    for a, b in endpoints.values():
        root[a].add(b)
    assert all(graph[e] == {f for f, (a, _) in endpoints.items() if a == heads[e]} for e in graph)
    return root, endpoints


def hidden_roots():
    cases = 0
    for n, layers in [(9, 1), (3, 2), (4, 2)]:
        graph = complete_bidirected(n)
        for layer in range(layers):
            graph = relabel(line_digraph(graph), 71 + layer)
        for layer in range(layers):
            graph, endpoints = recover_root(graph)
            assert len(set(endpoints.values())) == len(endpoints)
            cases += 1
        assert len(graph) == n and all(nbrs == set(graph)-{v} for v, nbrs in graph.items())
    # In a 3-coloring of the arc conflict graph, a root vertex is assigned
    # the subset of colors used on its outgoing arcs. Every arc forces the
    # tail and head subsets to differ. Nine mutually adjacent root sites
    # cannot take distinct subsets of three colors.
    assert 9 > 1 << 3
    damaged = relabel(line_digraph(complete_bidirected(4)), 491)
    a = next(iter(damaged))
    b = next(v for v in damaged if damaged[v].isdisjoint(damaged[a]))
    damaged[a].add(next(iter(damaged[b])))
    assert recover_root(damaged) is None
    return cases, 1


def undirected(graph):
    shadow = {v: set(nbrs) for v, nbrs in graph.items()}
    for v, nbrs in graph.items():
        for w in nbrs:
            shadow[w].add(v)
    return shadow


def root_from_shadow(graph):
    vertices = list(graph)
    if any(v in graph[v] or any(v not in graph[w] for w in graph[v]) for v in vertices):
        return None
    shared = {v: {v} for v in vertices}
    for u, v in combinations(vertices, 2):
        if len(graph[u] & graph[v]) >= 3:
            shared[u].add(v)
            shared[v].add(u)
    stars = {frozenset(shared[u] & shared[v]) for u in vertices for v in shared[u] if u != v}
    if any(len(star) < 3 for star in stars):
        return None
    holders = {v: [s for s in stars if v in s] for v in vertices}
    if any(len(ss) != 2 for ss in holders.values()):
        return None
    opposite = {s: set() for s in stars}
    partners = {}
    for s in stars:
        complete = [t for t in stars if t != s and all(t <= graph[v] for v in s)]
        if len(complete) != 1:
            return None
        partners[s] = complete[0]
        opposite[s].add(complete[0])
    for s, t in holders.values():
        opposite[s].add(t)
        opposite[t].add(s)
    side = {}
    for s in stars:
        if s in side:
            continue
        side[s] = 0
        stack = [s]
        while stack:
            here = stack.pop()
            for there in opposite[here]:
                if there in side and side[there] == side[here]:
                    return None
                if there not in side:
                    side[there] = 1-side[here]
                    stack.append(there)
    roots = {s: frozenset((s, partners[s])) for s in stars}
    root = {r: set() for r in roots.values()}
    arcs = {}
    for v, pair in holders.items():
        s, t = sorted(pair, key=side.get)
        a, b = roots[s], roots[t]
        if a == b or b in root[a]:
            return None
        root[a].add(b)
        arcs[v] = (a, b)
    for v, (a, b) in arcs.items():
        if graph[v] != {w for w, (c, d) in arcs.items() if b == c or d == a}:
            return None
    return root


def hidden_shadow_roots():
    cases = 0
    for n, layers in [(9, 1), (4, 2), (5, 2), (4, 3)]:
        graph = complete_bidirected(n)
        for layer in range(layers):
            graph = relabel(line_digraph(graph), 132 + layer)
        # Discard *all* given orientations before starting.
        graph = root_from_shadow(undirected(graph))
        assert graph is not None
        cases += 1
        for _ in range(layers-1):
            graph, _ = recover_root(graph)
            cases += 1
        assert len(graph) == n and all(nbrs == set(graph)-{v} for v, nbrs in graph.items())
    damaged = undirected(relabel(line_digraph(complete_bidirected(5)), 121))
    v = next(iter(damaged))
    for w in damaged[v]:
        damaged[w].remove(v)
    damaged[v] = set()
    assert root_from_shadow(damaged) is None
    return cases, 1


if __name__ == "__main__":
    print("Root rounds from an unoriented shadow and damaged shadows rejected:", *hidden_shadow_roots())
    print("Hidden line-digraph roots recovered and damaged diagrams rejected:", *hidden_roots())
    print("Complete four-vertex colorings and legal triple records:", *local_mode_geometry())
    print("Nested signed/positive mask-coordinate pair tables at both outputs:", pushed_tables())
