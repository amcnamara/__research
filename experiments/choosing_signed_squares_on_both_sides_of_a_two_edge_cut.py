"""Compose concrete ternary colours over the cactus of two-edge cuts.

Each table is carried by an incoming and an outgoing indexed arc. Keys
use the *left* readings on both arcs. A missing pattern can disprove an
extension only after exhausting the relevant local alternatives.
"""

from collections import defaultdict
from itertools import combinations, product

import finding_a_cover_by_one_ternary_equation_per_square as f
from reading_overlapping_squares_of_a_ternary_transport import frames, partitions


def components(n, arcs):
    # Fundamental cycles with one bit per chord.
    adjacency = [[] for _ in range(n)]
    for e, (u, v) in arcs.items():
        adjacency[u].append((v, e))
        adjacency[v].append((u, e))
    order = [0]
    parent = {0: (0, -1)}
    for v in order:
        for u, e in adjacency[v]:
            if u not in parent:
                parent[u] = (v, e)
                order.append(u)
    assert len(order) == n
    chord = set(arcs) - {e for u, e in parent.values()}
    labels = {e: 1 << i for i, e in enumerate(sorted(chord))}
    A = [0] * n
    for e, z in labels.items():
        for v in arcs[e]:
            A[v] ^= z
    for v in reversed(order[1:]):
        u, e = parent[v]
        labels[e] = A[v]
        A[u] ^= A[v]
    groups = defaultdict(list)
    for e, k in labels.items():
        assert k
        groups[k].append(e)
    # An edge class with h repetitions exposes h components around a cycle.
    signature = [[] for _ in range(n)]
    cycles = []
    for same in groups.values():
        if len(same) == 1:
            continue
        skip = set(same)
        cycles.append(same)
        unseen = set(range(n))
        while unseen:
            start = min(unseen)
            unseen.remove(start)
            queue = [start]
            for v in queue:
                signature[v].append(start)
                for u, e in adjacency[v]:
                    if u in unseen and e not in skip:
                        unseen.remove(u)
                        queue.append(u)
    ids = {}
    blocks = defaultdict(list)
    owner = []
    for i, L in enumerate(signature):
        b = ids.setdefault(tuple(L), len(ids))
        blocks[b].append(i)
        owner.append(b)

    # Each incidence of block and cycle has exactly two named crossings.
    adj = defaultdict(list)
    port = {}
    for j, same in enumerate(cycles):
        z = ~j
        enter = {owner[arcs[e][1]]: e for e in same}
        leave = {owner[arcs[e][0]]: e for e in same}
        assert set(enter) == set(leave) and len(enter) == len(same)
        for b, e in enter.items():
            adj[z].append(b)
            adj[b].append(z)
            port[b, z] = e, leave[b]
    assert sum(len(s) for s in cycles) == len(cycles) + len(blocks) - 1
    return blocks, adj, port


def around(z, p, adj, port, tables):
    # Traverse from p's outgoing arc back to p's incoming arc.
    incoming = {port[b, z][0]: b for b in adj[z]}
    first, last = port[p, z]
    e = last
    table = {(a, a): {} for a in range(3)}
    for _ in range(len(incoming) - 1):
        b = incoming[e]
        table = {
            (a, c): X | Y
            for (a, t), X in table.items()
            for (u, c), Y in tables[b].items()
            if t == u
        }
        e = port[b, z][1]
    assert e == first
    return {(x, y): v for (y, x), v in table.items()}


def fixed(e, x):
    return f.plus(f.L(e + 1), f.L(0, -x))


def require(E, cell, row, request):
    inside, ports, h = cell
    for e in ports[2:]:
        for (x, y), i in E[e][2].items():
            if i == request:
                return [[fixed(e, x)]]
    for k, e in enumerate(inside):
        for (x, y), i in E[e][2].items():
            if i == request:
                return [
                    [f.plus(r, f.L(0, -v)) for r, v in zip(row, state)]
                    for state, colours in f.STATES.items()
                    if colours[k] == h[2 + k // 2][x]
                ]
    return None


def patterns(n, limit):
    if n <= limit:
        yield from product(range(2), repeat=n)
        return
    for count in range(3):
        for D in combinations(range(n), count):
            for a in range(2):
                yield tuple(a ^ (i in D) for i in range(n))


def one(E, data, rows, edges, pin, request, limit):
    C, L = f.equations(rows)
    extra = [[]]
    if request is not None:
        for cell, row in zip(data, rows):
            Q = require(E, cell, row, request)
            if Q is not None:
                extra = Q
                break
    base = C + [fixed(e, x) for e, x in pin.items()]
    for tests in extra:
        R = base + tests
        if f.solution(R) is None:
            continue
        for pattern in patterns(len(data), limit):
            A = R + [L[2 * i + j] for i, j in enumerate(pattern)]
            s = f.solution(A)
            if s:
                return {e: f.value(f.L(e + 1), s) for e in edges}
    return None


def solve(E, data, request, log, *, limit):
    tail = {e: j for j, (_, P, _) in enumerate(data) for e in P[2:]}
    head = {e: j for j, (_, P, _) in enumerate(data) for e in P[:2]}
    arcs = {e: (tail[e], head[e]) for e in tail}
    blocks, adj, port = components(len(data), arcs)
    rows = list(f.port_rows(E, data))
    log.append(
        (
            "pieces",
            sorted(map(len, blocks.values())),
            sorted(len(A) for k, A in adj.items() if k < 0),
        )
    )
    root = max(blocks, key=lambda b: len(blocks[b]))
    parent = {root: None}
    order = [root]
    for v in order:
        for w in adj[v]:
            if w != parent[v]:
                assert w not in parent
                parent[w] = v
                order.append(w)
    assert len(order) == len(blocks) + sum(k < 0 for k in adj)
    tables = {}
    full = True
    for b in reversed(order):
        p = parent[b]
        if b < 0:
            tables[b] = around(b, p, adj, port, tables)
            continue
        children = [z for z in adj[b] if z != p]
        if len(children) > limit:
            return None
        D = [data[j] for j in blocks[b]]
        R = [rows[j] for j in blocks[b]]
        U = {e for _, P, _ in D for e in P}
        if len(D) > limit:
            full = False
        table = {}
        for key in [()] if p is None else product(range(3), repeat=2):
            fixed_parent = {} if p is None else dict(zip(port[b, p], key))
            for pattern in product(*(tables[z] for z in children)):
                assignment = fixed_parent.copy()
                for z, values in zip(children, pattern):
                    assignment.update(zip(port[b, z], values))
                candidate = one(E, D, R, U, assignment, request, limit)
                if candidate is None:
                    continue
                for z, values in zip(children, pattern):
                    other = tables[z][values]
                    assert all(
                        candidate[e] == other[e]
                        for e in candidate.keys() & other.keys()
                    )
                    candidate.update(other)
                table[key] = candidate
                break
        tables[b] = table
        log.append(("table", len(D), len(table)))
    if not tables[root]:
        return False if full else None
    X = tables[root][()]
    assert X.keys() == arcs.keys()
    sol = f.total(f.L(0), *(f.L(e + 1, x) for e, x in X.items()))
    J = f.lift(E, data, rows, sol)
    assert request is None or request in J
    return J


def search(T, request, log):
    graph = f.identify(T, parallel=True)
    if graph is None:
        return None
    sides, E = graph
    if f.slope(sides, E, request) is False:
        return False
    limit = (15 * len(E)).bit_length() - 1
    for cells in partitions(sides, E):
        count, D = frames(E, cells)
        if count:
            # Use the unrestricted witness before spending any terminal budget.
            J = f.complete(E, D, request, log)
            if J or J is False:
                return J
            return solve(E, D, request, log, limit=limit)
    return None


def read(C, literal=None, log=None):
    try:
        M = f.RainbowSource(C)
    except ValueError:
        return None
    index = {
        s.sites[b.bit_length() - 1] * (-1 if m & b else 1): i
        for i, (s, (b, m)) in enumerate(zip(M.source.cores, M.local))
    }
    if literal is not None and literal not in index:
        return None
    J = search(M.triples, index.get(literal), log if log is not None else [])
    if not J:
        return J
    W = M.old_word(J, pay=False)
    assert literal is None or W[abs(literal)] == int(literal > 0)
    assert all(any(W[abs(x)] == int(x > 0) for x in c) for c in C)
    return W
