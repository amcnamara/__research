"""Check quaternary critical offsets and the four-state correspondence algorithm."""
from collections import defaultdict
from itertools import combinations, permutations, product
from random import Random


MUL = ((0, 0, 0, 0), (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2))
COLORS = range(4)


def dot(a, b):
    value = 0
    for x, y in zip(a, b):
        value ^= MUL[x][y]
    return value


def projective(d):
    return [v for v in product(COLORS, repeat=d) if next((i for i in v if i), 0) == 1]


def check_plane():
    points = projective(3)
    lines = [sum(1 << i for i, p in enumerate(points) if not dot(a, p)) for a in points]
    blocked = subplanes = trials = 0
    for seven in combinations(range(21), 7):
        points_mask = sum(1 << i for i in seven)
        sizes = [(points_mask & line).bit_count() for line in lines]
        if min(sizes):
            blocked += 1
            if max(sizes) < 5:
                assert sizes.count(3) == 7 and sizes.count(1) == 14
                subplanes += 1
        trials += 1
    return trials, blocked, subplanes


def check_offsets():
    out = []
    for forms in (projective(2), list(product((0, 1), repeat=3))[1:]):
        words = [tuple(dot(a, x) for a in forms)
                 for x in product(COLORS, repeat=len(forms[0]))]
        code = set(words)
        allowed = [[sum(1 << j for j, word in enumerate(words) if word[i] != c)
                    for c in COLORS] for i in range(len(forms))]
        trials = bad = 0
        for b in product(COLORS, repeat=len(forms)):
            candidates = (1 << len(words)) - 1
            for i, c in enumerate(b):
                candidates &= allowed[i][c]
            assert (candidates == 0) == (b in code)
            bad += not candidates
            trials += 1
        out.append((trials, bad))
    return out


def find_chart(dim, maps):
    # Unknown J[i,j] is bit dim*i+j; one sign bit for each local map follows.
    pivots = {}
    size = dim**2 + len(maps)
    for site, (a, b) in enumerate(maps):
        for left, right in ((a, b), (b, a ^ b)):
            for j in range(dim):
                equation = sum(1 << (dim * i + j) for i in range(dim) if (left >> i) & 1)
                if (left >> j) & 1:
                    equation ^= 1 << (dim**2 + site)
                rhs = (right >> j) & 1
                while equation:
                    index = equation.bit_length() - 1
                    if index not in pivots:
                        pivots[index] = (equation, rhs)
                        break
                    other, sign = pivots[index]
                    equation ^= other
                    rhs ^= sign
                else:
                    if rhs:
                        return None
    solution = 0
    for index in range(size):
        if index in pivots:
            row, rhs = pivots[index]
            solution ^= (rhs ^ ((row & solution).bit_count() & 1)) << index
    rows = [(solution >> (dim * i)) & ((1 << dim) - 1) for i in range(dim)]

    def right_action(row):
        value = 0
        for i, image in enumerate(rows):
            if (row >> i) & 1:
                value ^= image
        return value

    for i, (a, b) in enumerate(maps):
        reverse = (solution >> (dim**2 + i)) & 1
        assert right_action(a) == (a ^ b if reverse else b)
        assert right_action(b) == (a if reverse else a ^ b)
    for i, row in enumerate(rows):
        assert right_action(row) ^ row == 1 << i
    return rows


def check_charts():
    rng = Random(1821)
    positive = 0
    for d in range(1, 6):
        for _ in range(30):
            columns = [tuple(int(i == j) for i in range(d)) for j in range(d)]
            columns += [rng.choice(projective(d)) for _ in range(8)]
            maps = []
            for column in columns:
                remap = (0, *rng.sample((1, 2, 3), 3))
                values = [remap[MUL[column[j]][k]] for j in range(d) for k in (1, 2)]
                maps.append(tuple(sum(((v >> b) & 1) << i for i, v in enumerate(values))
                                  for b in (0, 1)))
            # Simultaneously change source coordinates by elementary binary shears.
            for _ in range(2 * d + 3):
                i, j = rng.sample(range(2 * d), 2)
                maps = [tuple(m ^ (((m >> i) & 1) << j) for m in pair) for pair in maps]
            assert find_chart(2 * d, maps) is not None
            positive += 1
    # x, y, x+y and x+conjugate(y) supply incompatible orientations.
    assert find_chart(4, [(1, 2), (4, 8), (5, 10), (13, 10)]) is None
    return positive, 1


def blocks_and_components(vertices, adj):
    time = {}
    low = {}
    stack = []
    components = []

    def visit(u, parent, blocks, active):
        active.append(u)
        low[u] = time[u] = len(time)
        for v in adj[u]:
            if v == parent:
                continue
            if v not in time:
                stack.append((u, v))
                visit(v, u, blocks, active)
                low[u] = min(low[u], low[v])
                if low[v] >= time[u]:
                    block = set()
                    while True:
                        edge = stack.pop()
                        block.update(edge)
                        if edge == (u, v):
                            break
                    blocks.append(block)
            elif time[v] < time[u]:
                stack.append((u, v))
                low[u] = min(low[u], time[v])

    for v in vertices:
        if v not in time:
            blocks, active = [], []
            visit(v, None, blocks, active)
            components.append((active, blocks))
    return components


def solve_graph(n, edges, unary):
    # Each adjacency value records separate permutations for parallel edges.
    adj = [defaultdict(list) for _ in range(n)]
    for u, v, perm in edges:
        adj[u][v].append(perm)
        adj[v][u].append(tuple(perm.index(c) for c in COLORS))
    lists = {i: set(COLORS) for i in range(n)}
    for v, forbidden in unary:
        lists[v] -= set(forbidden)

    def permitted(u, a, v, b):
        return all(p[a] != b for p in adj[u].get(v, ()))

    def pin(v, color, remaining, initial):
        return {u: {a for a in initial[u] if permitted(v, color, u, a)}
                for u in remaining}

    guaranteed = 0

    def degree_oracle(vertices, available):
        nonlocal guaranteed
        graph = {v: set(adj[v]) & vertices for v in vertices}
        for comp, blocks in blocks_and_components(vertices, graph):
            if len(comp) == 1:
                if not available[comp[0]]:
                    return False
                continue
            memberships = defaultdict(list)
            for i, block in enumerate(blocks):
                for u in block:
                    memberships[u].append(i)
            degrees = [[len(graph[v] & block) for v in block] for block in blocks]
            if any(any(d != len(block) - 1 for d in deg) and any(d != 2 for d in deg)
                   for block, deg in zip(blocks, degrees)):
                guaranteed += 1
                continue

            def at_vertex(v, parent_block):
                colors = set(available[v])
                for i in memberships[v]:
                    if i != parent_block:
                        colors &= at_block(i, v)
                return colors

            def at_block(i, root):
                block = blocks[i]
                rest = list(block - {root})
                child = {v: at_vertex(v, i) for v in rest}
                if all(d == len(block) - 1 for d in degrees[i]):
                    good = set()
                    for colors in product(*(child[v] for v in rest)):
                        if all(permitted(u, a, v, b) for (u, a), (v, b)
                               in combinations(zip(rest, colors), 2)):
                            good.update(a for a in COLORS
                                        if all(permitted(root, a, v, b)
                                               for v, b in zip(rest, colors)))
                    return good
                # A cycle block has an ordinary cyclic ordering.
                previous = root
                current = next(iter(graph[root] & block))
                order = []
                while current != root:
                    order.append(current)
                    nxt, = (graph[current] & block) - {previous}
                    previous, current = current, nxt
                good = set()
                for color in COLORS:
                    frontier = {color}
                    prev = root
                    for v in order:
                        frontier = {b for b in child[v]
                                    if any(permitted(prev, a, v, b) for a in frontier)}
                        prev = v
                    if any(permitted(prev, a, root, color) for a in frontier):
                        good.add(color)
                return good

            if not at_vertex(comp[0], None):
                return False
        return True

    left = set(range(n))
    removed = []

    def weight(v):
        return 4 - len(lists[v]) + sum(len(perms) for u, perms in adj[v].items() if u in left)

    while True:
        v = next((u for u in left if weight(u) < 4), None)
        if v is None:
            break
        left.remove(v)
        removed.append(v)
    high = {u for u in left if weight(u) > 4}
    high_order = sorted(high)
    low = left - high
    for values in product(*(lists[u] for u in high_order)):
        assignment = dict(zip(high_order, values))
        if not all(permitted(u, a, v, b) for (u, a), (v, b) in combinations(assignment.items(), 2)):
            continue
        available = {u: lists[u] for u in low}
        for v, color in assignment.items():
            available = pin(v, color, low, available)
        if not degree_oracle(low, available):
            continue
        remaining = set(low)
        while remaining:
            v = remaining.pop()
            for color in available[v]:
                smaller = pin(v, color, remaining, available)
                if degree_oracle(remaining, smaller):
                    assignment[v] = color
                    available = smaller
                    break
            else:
                raise AssertionError('positive list instance failed its self-reduction')
        for v in reversed(removed):
            assignment[v] = next(c for c in lists[v] if all(
                permitted(v, c, u, b) for u, b in assignment.items()))
        return tuple(assignment[u] for u in range(n)), len(high), guaranteed
    return None, len(high), guaranteed


def check_graphs():
    rng = Random(701)
    perms = tuple(permutations(COLORS))
    identity = tuple(COLORS)
    cases = [(5, [(u, v, identity) for u, v in combinations(range(5), 2)], []),
             (7, [(u, (u + delta) % 7, identity) for u in range(7) for delta in (1, 2)], []),
             (2, [(0, 1, tuple(c ^ a for c in COLORS)) for a in COLORS], [])]
    for _ in range(300):
        n = rng.randrange(2, 8)
        edges = [(*rng.sample(range(n), 2), rng.choice(perms))
                 for _ in range(rng.randrange(2 * n + 4))]
        unary = [(rng.randrange(n), rng.sample(COLORS, rng.choice((1, 2))))
                 for _ in range(rng.randrange(n + 2))]
        cases.append((n, edges, unary))
    failures = uses = 0
    for n, edges, unary in cases:
        assignment, h, calls = solve_graph(n, edges, unary)
        uses += calls
        def valid(word):
            return (all(word[v] != p[word[u]] for u, v, p in edges)
                    and all(word[v] not in excluded for v, excluded in unary))
        delta = max(sum((S >> u) & (S >> v) & 1 for u, v, _ in edges)
                    + sum((S >> v) & 1 for v, _ in unary) - 2 * S.bit_count()
                    for S in range(1 << n))
        assert h <= 2 * delta
        assert (assignment is not None) == any(valid(x) for x in product(COLORS, repeat=n))
        assert assignment is None or valid(assignment)
        failures += assignment is None
    return len(cases), failures, uses


if __name__ == '__main__':
    print('PG(2,4) seven-sets, blocking, critical blocking:', check_plane())
    print('all offsets and failing offsets on line and subplane:', check_offsets())
    print('recognized hidden charts and rejected incompatible example:', check_charts())
    print('graph decisions, infeasible, degree-theorem shortcuts:', check_graphs())
