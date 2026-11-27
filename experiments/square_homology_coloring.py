"""Check exact period constraints and the uniformly Kempe-locked coloring construction."""

from collections import deque
from itertools import combinations, permutations, product


def bases(n, edges):
    adj = [[] for _ in range(n)]
    index = {edge: i for i, edge in enumerate(edges)}
    for i, (u, v) in enumerate(edges):
        adj[u].append(v)
        adj[v].append(u)

    def edge_step(u, v):
        return index[min(u, v), max(u, v)], 1 if u < v else -1

    tree = set()
    par = [-1] * n
    for r in range(n):
        if par[r] >= 0:
            continue
        par[r] = r
        q = deque([r])
        while q:
            u = q.popleft()
            for v in adj[u]:
                if par[v] < 0:
                    tree.add(edge_step(u, v)[0])
                    par[v] = u
                    q.append(v)

    chords = [i for i in range(len(edges)) if i not in tree]
    fundamental = []
    for i in chords:
        u, v = edges[i]
        up, down = [u], [v]
        while par[up[-1]] != up[-1]:
            up.append(par[up[-1]])
        while par[down[-1]] != down[-1]:
            down.append(par[down[-1]])
        while len(up) > 1 and len(down) > 1 and up[-2] == down[-2]:
            up.pop()
            down.pop()
        path = down + up[-2::-1] if len(up) > 1 else down
        assert path[0] == v and path[-1] == u
        fundamental.append([(i, 1)] + [edge_step(a, b) for a, b in zip(path, path[1:])])

    squares = []
    chord_pos = {e: j for j, e in enumerate(chords)}
    for u in range(n):
        for v, w in combinations([v for v in adj[u] if v > u], 2):
            for x in set(adj[v]) & set(adj[w]):
                if x <= u:
                    continue
                cycle = [edge_step(a, b) for a, b in [(u, v), (v, x), (x, w), (w, u)]]
                row = {chord_pos[e]: s for e, s in cycle if e in chord_pos}
                rhs = sum(s == 1 for _, s in cycle) - 2
                squares.append((row, rhs))
    return chords, fundamental, squares


def periods(n, edges, p, q, compiled):
    chords, fundamental, squares = compiled
    ranges = []
    for cycle in fundamental:
        h = sum(s == 1 for _, s in cycle)
        k = len(cycle)
        lower = h * q - (k-h) * (p-q)
        upper = h * (p-q) - (k-h) * q
        ranges.append(range(-(-lower // p), upper // p + 1))
    for w in product(*ranges):
        if any(sum(s * w[i] for i, s in row.items()) != rhs for row, rhs in squares):
            continue
        shift = dict(zip(chords, (p * a for a in w)))
        arcs = []
        for i, (u, v) in enumerate(edges):
            value = shift.get(i, 0)
            arcs.extend([(u, v, p-q-value), (v, u, value-q)])
        height = [0] * n
        for _ in range(n):
            changed = False
            for u, v, bound in arcs:
                if height[v] > height[u] + bound:
                    height[v] = height[u] + bound
                    changed = True
            if not changed:
                answer = [x % p for x in height]
                assert all(q <= (answer[v]-answer[u]) % p <= p-q for u, v in edges)
                return answer
    return None


def color_exists(n, edges, p, q):
    earlier = [[] for _ in range(n)]
    for u, v in edges:
        earlier[v].append(u)

    def search(prefix):
        v = len(prefix)
        if v == n:
            return True
        return any(search(prefix + [x]) for x in range(p)
                   if all(q <= (x-prefix[u]) % p <= p-q for u in earlier[v]))

    return search([0])


def mod_rank(rows, modulus=101):
    pivots = {}
    for row in rows:
        a = {i: x % modulus for i, x in row.items() if x % modulus}
        while a:
            i = min(a)
            if i not in pivots:
                inv = pow(a[i], -1, modulus)
                pivots[i] = {j: inv * x % modulus for j, x in a.items()}
                break
            coeff = a[i]
            for j, x in pivots[i].items():
                y = (a.get(j, 0) - coeff * x) % modulus
                if y:
                    a[j] = y
                else:
                    a.pop(j, None)
    return len(pivots)


def connected(n, edges):
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    seen, stack = {0}, [0]
    while stack:
        for v in adj[stack.pop()]:
            if v not in seen:
                seen.add(v)
                stack.append(v)
    return len(seen) == n


def test_prisms():
    tests = locks = 0
    possible = list(combinations(range(4), 2))
    perms = list(permutations(range(3)))
    for mask in range(1 << len(possible)):
        edges = [e for i, e in enumerate(possible) if mask >> i & 1]
        if not connected(4, edges):
            continue
        prism_edges = [(3 * v + i, 3 * v + j) for v in range(4)
                       for i, j in combinations(range(3), 2)]
        prism_edges += [(3*u+i, 3*v+i) for u, v in edges for i in range(3)]
        allowed = {pair for pair in product(range(6), repeat=2)
                   if all(a != b for a, b in zip(perms[pair[0]], perms[pair[1]]))}
        for perm_ids in product(range(6), repeat=4):
            if not all((perm_ids[u], perm_ids[v]) in allowed for u, v in edges):
                continue
            p = [perms[i] for i in perm_ids]
            orientation = (p[0][1] - p[0][0]) % 3
            assert all(p[v][i] == (p[v][0] + orientation*i) % 3
                       for v in range(4) for i in range(3))
            for colors in combinations(range(3), 2):
                relevant = [i for i in range(12) if p[i//3][i%3] in colors]
                ind = {v: i for i, v in enumerate(relevant)}
                both = [(ind[u], ind[v]) for u, v in prism_edges if u in ind and v in ind]
                assert connected(len(relevant), both)
                locks += 1
            tests += 1
    return tests, locks


def test_torus(k):
    coords = list(product(range(3), range(k), range(k)))
    index = {v: i for i, v in enumerate(coords)}
    edges = []
    for i, (c, x, y) in enumerate(coords):
        for adj in [((c+1)%3, x, y), (c, (x+1)%k, y), (c, x, (y+1)%k)]:
            edges.append(tuple(sorted((i, index[adj]))))
    edges = sorted(set(edges))
    chords, fundamental, squares = bases(len(coords), edges)
    b = len(chords) - mod_rank([row for row, _ in squares])
    assert b == 3
    plant = [(c+x+y) % 3 for c, x, y in coords]
    good = [(-c+x+y) % 3 for c, x, y in coords]
    u, v = index[(0,0,0)], index[(2,1,0)]
    assert plant[u] == plant[v] and good[u] != good[v]
    assert all(plant[i] != plant[j] and good[i] != good[j] for i, j in edges)
    return len(coords), b


def test_nae_gap():
    tested = boundary = 0
    for p, q in [(3, 1), (10, 3), (13, 4), (17, 5), (7, 2)]:
        allowed = [{v for v in range(p) if q <= (v-u) % p <= p-q} for u in range(p)]
        triangles = [row for row in permutations(range(p), 3)
                     if all(row[j] in allowed[row[i]] for i, j in combinations(range(3), 2))]
        for sector in [range(q, p-2*q+1), range(2*q, p-q+1)]:
            for literals in product(sector, repeat=3):
                possible = any(all(v in allowed[u] for u, v in zip(literals, triangle))
                               for triangle in triangles)
                if 2*p < 7*q:
                    assert not possible
                else:
                    boundary += possible
                tested += 1
    assert boundary > 0
    return tested, boundary


if __name__ == "__main__":
    possible = list(combinations(range(5), 2))
    count = positive = zeros = 0
    for mask in range(1 << len(possible)):
        edges = [e for i, e in enumerate(possible) if mask >> i & 1]
        core = bases(5, edges)
        for p, q in [(2,1), (5,2), (3,1), (7,2)]:
            got = periods(5, edges, p, q, core) is not None
            assert got == color_exists(5, edges, p, q)
            positive += got
            count += 1
        if len(core[0]) == mod_rank([r for r, _ in core[2]]):
            assert color_exists(5, edges, 2, 1) == color_exists(5, edges, 7, 2)
            zeros += 1
    gap, boundary = test_nae_gap()
    print(f"{gap} monochrome-sector NAE tests ({boundary} feasible at the exact boundary)")
    tests, locks = test_prisms()
    print(f"{count} period/coloring comparisons ({positive} positive), {zeros} rank-zero controls")
    print(f"{tests} prism colorings, {locks} connected bichromatic subgraphs")
    print(f"toroidal examples (vertices, square corank): {test_torus(6)}, {test_torus(9)}")
