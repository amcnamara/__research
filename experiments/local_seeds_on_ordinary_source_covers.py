"""Bounded-degree, growing-girth signed sources and two connected covers."""

from collections import deque

from girth_in_the_truth_heat_bath_barrier import ball


def sparse_scopes(sites, maximum_degree, half_girth):
    """Fill a binary hypertree until two small balls contain all unsaturated sites."""
    if sites < 3 or sites % 2 == 0 or maximum_degree < 2 or half_girth < 2:
        raise ValueError("expected odd site count >=3, degree and half-girth >=2")
    primal = [set() for _ in range(sites+1)]
    degrees = [0] * (sites+1)
    rows = []

    def insert(a, b, c):
        rows.append((a, b, c))
        for v, u, w in ((a, b, c), (b, c, a), (c, a, b)):
            primal[v].update((u, w))
            degrees[v] += 1

    for v in range(1, (sites+1)//2):
        insert(v, 2*v, 2*v+1)
    free = {v for v in range(1, sites+1) if degrees[v] < maximum_degree}
    while free:
        a = min(free)
        distant = free - ball(primal, a, half_girth-1)
        if not distant:
            break
        b = min(distant)
        remaining = distant - ball(primal, b, half_girth-1)
        if not remaining:
            break
        c = min(remaining)
        insert(a, b, c)
        free.difference_update(v for v in (a, b, c) if degrees[v] == maximum_degree)
    return rows


def sign_by_conditional_expectation(scopes):
    """Deterministic exponential-time choice minimizing the remaining 49/57 tilt."""
    sites = max(v for row in scopes for v in row)
    weights = [1] * (1 << sites)
    signed = []
    for row in scopes:
        a, b, c = [v-1 for v in row]
        masses = [0] * 8
        corners = bytearray(len(weights))
        for word, weight in enumerate(weights):
            index = (word >> a & 1) | (word >> b & 1) << 1 | (word >> c & 1) << 2
            corners[word] = index
            masses[index] += weight
        worst = max(range(8), key=masses.__getitem__)
        signed.append(tuple(-v if worst >> i & 1 else v for i, v in enumerate(row)))
        weights = [w * (49 if corner == worst else 57) for w, corner in zip(weights, corners)]
    return signed


def incidence(rows):
    n = max(abs(v) for row in rows for v in row)
    graph = [[] for _ in range(n+len(rows)+1)]
    for factor, row in enumerate(rows, n+1):
        for v in map(abs, row):
            graph[v].append(factor)
            graph[factor].append(v)
    return n, graph


def signed_double_covers(rows):
    """Return the reordered signed base, YES and NO lifts, and two named closed walks."""
    n, graph = incidence(rows)
    parent = {1: None}
    queue = deque([1])
    while queue:
        u = queue.popleft()
        for v in graph[u]:
            if v not in parent:
                parent[v] = u
                queue.append(v)
    if len(parent) != len(graph)-1:
        raise ValueError("the base must be connected and use consecutively numbered sites")
    base = list(rows)
    chords = []
    for f, row in enumerate(rows, n+1):
        for p, v in enumerate(map(abs, row)):
            if parent[v] != f and parent[f] != v:
                ordered = list(row)
                ordered[p], ordered[2] = ordered[2], ordered[p]
                base[f-n-1] = tuple(ordered)
                chords.append((v, f))
                break
        if len(chords) == 2:
            break
    if len(chords) != 2:
        raise ValueError("two distinct clause nodes need non-tree incidences")

    def ancestors(v):
        path = []
        while v is not None:
            path.append(v)
            v = parent[v]
        return path

    def loop(v, f):
        up_f, up_v = ancestors(f), ancestors(v)
        on_v = set(up_v)
        common = next(x for x in up_f if x in on_v)
        nodes = [v] + up_f[:up_f.index(common)+1] + list(reversed(up_v[:up_v.index(common)]))
        walk = []
        for i in range(1, len(nodes), 2):
            clause = nodes[i]-n-1
            ports = tuple(map(abs, base[clause]))
            walk.append((clause, ports.index(nodes[i-1]), ports.index(nodes[i+1])))
        return tuple(walk)

    walks = [loop(v, f) for v, f in chords]
    yes = [[0, 1 ^ (a < 0) ^ (b < 0), 0] for a, b, _ in base]
    no = [[0, 0, 0] for _ in base]
    for j, ((_, f), walk) in enumerate(zip(chords, walks)):
        parity = sum(yes[c][p] ^ yes[c][q] for c, p, q in walk) % 2
        yes[f-n-1][2] = parity ^ (j == 0)
        no[f-n-1][2] = int(j == 1)

    def lift(shifts):
        lifted = []
        for row, offsets in zip(base, shifts):
            for sheet in (0, 1):
                lifted.append(tuple((1 if v > 0 else -1) * (2*abs(v)-1+(sheet ^ d))
                                    for v, d in zip(row, offsets)))
        return lifted

    return base, lift(yes), lift(no), walks
