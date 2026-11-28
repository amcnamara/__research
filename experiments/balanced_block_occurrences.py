from collections import Counter, defaultdict
from itertools import combinations, permutations, product


def block_cost(values):
    return sum(values) ** 2 // 4


def tour_word(blocks, start):
    """Color all sites of a connected closed component along its Euler tour."""
    ends = defaultdict(list)
    for vertex, block in enumerate(blocks):
        for site, literal in block:
            ends[site].append((vertex, literal))
    links = defaultdict(list)
    for site, ((v, left), (w, right)) in ends.items():
        links[v].append((w, site, left, right))
        links[w].append((v, site, right, left))
    vertices = [start]
    incoming = []
    reverse = []
    used = set()
    while vertices:
        v = vertices[-1]
        while links[v] and links[v][-1][1] in used:
            links[v].pop()
        if links[v]:
            w, site, first, second = links[v].pop()
            used.add(site)
            vertices.append(w)
            incoming.append((site, first, second))
        else:
            vertices.pop()
            if incoming:
                reverse.append(incoming.pop())
    word = {}
    outgoing = 1
    for site, first, second in reversed(reverse):
        word[site] = first * outgoing
        outgoing = -second * word[site]
    assert word.keys() == ends.keys()
    return word


def test_tours():
    # Two parallel edges on each side of a triangle.
    edges = [(0, 1), (0, 1), (1, 2), (1, 2), (2, 0), (2, 0)]
    cases = 0
    for switches in product((-1, 1), repeat=len(edges)):
        blocks = [[], [], []]
        for i, ((u, v), switch) in enumerate(zip(edges, switches, strict=True)):
            blocks[u].append((i, 1))
            blocks[v].append((i, switch))
        losses = [sum(block_cost([a*z[i] for i, a in row]) for row in blocks)
                  for z in product((-1, 1), repeat=6)]
        defect = switches.count(-1) % 2
        assert min(losses) == defect
        for start in range(3):
            z = tour_word(blocks, start)
            assert [block_cost([a*z[i] for i, a in row]) for row in blocks] == [
                defect * (v == start) for v in range(3)]
            cases += 1
    print(f"{cases} parity and prescribed-defect Euler tours matched exact minima.")


def test_equality():
    edges = [e for e in combinations(range(5), 2) if e != (0, 1)]
    table = {}
    for u, v in product((-1, 1), repeat=2):
        costs = []
        for private in product((-1, 1), repeat=9):
            sums = [u, v, 0, 0, 0]
            for (a, b), z in zip(edges, private, strict=True):
                sums[a] += z
                sums[b] += z
            costs.append(sum(x*x // 4 for x in sums))
        table[u, v] = min(costs)
    assert all(cost == int(u != v) for (u, v), cost in table.items())
    print("All four fixed-port equality minima verified on 2,048 words.")


def connector(d):
    edges = []
    for col in range(d):
        edges.append((('t', col), ('v', col, 0)))
        for row in range(d):
            edges.append((('v', col, row), ('h', col, row)))
            if row + 1 < d:
                edges.append((('v', col, row), ('v', col, row+1)))
            if col + 1 < d:
                edges.append((('h', col, row), ('h', col+1, row)))
    return edges


def connector_minimum(d, signs):
    """Unit-capacity minimum cut with pinned terminals, via augmenting paths."""
    graph = defaultdict(dict)
    edges = connector(d)
    for u, v in edges:
        graph[u][v] = graph[v][u] = 1
    assert max(map(len, graph.values())) <= 3
    source, sink = 'source', 'sink'
    for i, sign in enumerate(signs):
        terminal = ('t', i)
        u, v = (source, terminal) if sign > 0 else (terminal, sink)
        graph[u][v] = len(edges) + 1
        graph[v][u] = 0
    value = 0
    while True:
        parent = {source: None}
        queue = [source]
        for u in queue:
            for v, residual in graph[u].items():
                if residual > 0 and v not in parent:
                    parent[v] = u
                    queue.append(v)
        if sink not in parent:
            return value
        v = sink
        while v != source:
            u = parent[v]
            graph[u][v] -= 1
            graph[v][u] += 1
            v = u
        value += 1


def test_compiler():
    cuts = {}
    for d in range(2, 8):
        for signs in product((-1, 1), repeat=d):
            result = connector_minimum(d, signs)
            assert result == min(signs.count(-1), signs.count(1))
            cuts[signs] = result
    # The four clauses exclude one representative of each complementary pair.
    source = [(1, a, b) for a, b in product((-1, 1), repeat=2)]
    base_min = min(sum(abs(sum(s*z for s, z in zip(row, word, strict=True))) == 3
                       for row in source) for word in product((-1, 1), repeat=3))
    split_min = 4
    for terminals in product((-1, 1), repeat=12):
        groups = [terminals[i::3] for i in range(3)]
        source_cost = sum(abs(sum(sign*terminals[3*j+i] for i, sign in enumerate(row))) == 3
                          for j, row in enumerate(source))
        cost = source_cost + sum(cuts[g] for g in groups)
        word = tuple(1 if sum(g) >= 0 else -1 for g in groups)
        assert cost >= sum(abs(sum(s*z for s, z in zip(row, word, strict=True))) == 3
                           for row in source)
        split_min = min(split_min, cost)
    assert base_min == split_min == 1
    print(f"{len(cuts)} fixed-terminal min cuts and 4,096 split words, both optima one.")


def determinant(matrix):
    total = 0
    for perm in permutations(range(len(matrix))):
        inversions = sum(perm[i] > perm[j] for i, j in combinations(range(len(perm)), 2))
        term = (-1)**inversions
        for i, j in enumerate(perm):
            term *= matrix[i][j]
        total += term
    return total


def test_rank_and_rigidity():
    # Two disjoint triangles and a triangle with three tree attachments in K2,2,2.
    triangle = [(0, 2), (2, 4), (0, 4)]
    bases = [triangle + [(1, 3), (3, 5), (1, 5)],
             triangle + [(1, 2), (3, 4), (0, 5)]]
    assert [abs(determinant([[int(v in edge) for edge in basis]
                             for v in range(6)])) for basis in bases] == [4, 2]
    # In the directed 3 by 3 torus explicitly reverse a cycle through each
    # named edge while preserving another named edge and every row constraint.
    edges = []
    for x, y in product(range(3), repeat=2):
        edges.extend([((x, y), ((x+1) % 3, y)), ((x, y), (x, (y+1) % 3))])
    cases = 0
    for i, j in permutations(range(len(edges)), 2):
        u, v = edges[i]
        parent = {v: None}
        queue = [v]
        for vertex in queue:
            for index, (a, b) in enumerate(edges):
                if index != j and a == vertex and b not in parent:
                    queue.append(b)
                    parent[b] = (a, index)
        assert u in parent
        reverse = {i}
        while u != v:
            u, k = parent[u]
            reverse.add(k)
        assert i in reverse and j not in reverse
        sums = Counter()
        for k, (a, b) in enumerate(edges):
            sign = -1 if k in reverse else 1
            sums[a] += sign
            sums[b] -= sign
        assert all(value == 0 for value in sums.values())
        cases += 1
    print(f"{cases} independently reversible ordered edge pairs; octahedron basis volumes 4 and 2.")


def projected_dimension(rows):
    """Rank of the parity solution space restricted to sites in at least three blocks."""
    occurrences = Counter(i for row in rows for i in row)
    ids = {i: j for j, i in enumerate(occurrences)}
    high = {i for i, degree in occurrences.items() if degree > 2}
    high_mask = sum(1 << ids[i] for i in high)
    vectors = [sum(1 << ids[i] for i in row) for row in rows]

    def rank(words):
        pivots = {}
        for word in words:
            while word:
                i = word.bit_length()
                if i not in pivots:
                    pivots[i] = word
                    break
                word ^= pivots[i]
        return len(pivots)

    return len(high) - rank(vectors) + rank(v & ~high_mask for v in vectors)


def test_full_compiler():
    # Three repeated variables and one occurrence-one variable.
    source = [(0, 1, 2), (0, 1, 2), (0, 1, 3)]
    rows = []
    groups = defaultdict(list)
    for j, row in enumerate(source):
        sites = []
        for i in row:
            site = (i, 't', len(groups[i]))
            groups[i].append(site)
            sites.append(site)
        rows.append(sites + [('work', j)])
    for i, sites in groups.items():
        if len(sites) == 1:
            continue
        for j, (u, v) in enumerate(connector(len(sites))):
            gadget = [[(i, *u)], [(i, *v)], [], [], []]
            for a, b in combinations(range(5), 2):
                if (a, b) != (0, 1):
                    label = ('private', i, j, a, b)
                    gadget[a].append(label)
                    gadget[b].append(label)
            rows.extend(gadget)
    degrees = Counter(i for row in rows for i in row)
    assert max(degrees.values()) == 3
    seen = set()
    for row in rows:
        assert len(set(row)) == 4
        for pair in combinations(row, 2):
            key = frozenset(pair)
            assert key not in seen
            seen.add(key)
    assert projected_dimension(rows) == 3
    print(f"Full three-occurrence compiler: {len(rows)} four-site blocks, "
          "simple overlaps and projected parity dimension three.")


def test_pinned_factor():
    # A high site is pinned in all three rows. Remaining sites cover the equal-end,
    # opposite-end and dangling cases. Compare exact feasible pinned assignments.
    rows = [[(0, 1), (1, 1), (2, 1), (3, 1)],
            [(0, 1), (1, -1), (2, 1), (4, 1)],
            [(0, -1), (3, -1), (4, 1), (5, 1)]]
    counts = Counter()
    for x in product((-1, 1), repeat=6):
        if all(sum(sign*x[site] for site, sign in row) == 0 for row in rows):
            counts[x[0]] += 1
    ends = defaultdict(list)
    for j, row in enumerate(rows):
        for site, sign in row:
            if site:
                ends[site].append((j, sign))
    edges = []
    demand_one = []
    reservoir = 3
    for site, occ in ends.items():
        a, s = occ[0]
        if len(occ) == 1:
            edges.append((a, reservoir))
        elif s == occ[1][1]:
            edges.append((a, occ[1][0]))
        else:
            splitter = 4 + len(demand_one)
            demand_one.append(splitter)
            edges.extend([(a, splitter), (occ[1][0], splitter)])
    for x in (-1, 1):
        demand = [2-int(row[0][1]*x > 0) for row in rows]
        factors = 0
        for bits in product((0, 1), repeat=len(edges)):
            degree = Counter()
            for flag, (a, b) in zip(bits, edges, strict=True):
                degree[a] += flag
                degree[b] += flag
            factors += (all(degree[i] == demand[i] for i in range(3)) and
                        all(degree[i] == 1 for i in demand_one))
        assert factors == counts[x] > 0
    print("Both pinned factor counts matched the sign words with all three end types.")


if __name__ == '__main__':
    test_tours()
    test_equality()
    test_compiler()
    test_rank_and_rigidity()
    test_full_compiler()
    test_pinned_factor()
