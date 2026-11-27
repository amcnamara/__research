"""Exact Gram, clock-table, and three-port block controls for fractional-turn-clocks.md."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations, product

from oriented_route_tensors import Embedded


# Lower triangle of the signed direction Gram scaled by 300. The diagonal is 100.
# Directed edges follow Embedded.dirs insertion order: each edge, then its reverse.
LOWER = """
0
50 0
0 -50 0
18 14 50 0
14 -18 0 50 0
-18 14 18 -14 50 0
14 18 14 18 0 50 0
50 0 18 14 -18 14 -50 0
0 50 14 -18 14 18 0 50 0
-13 0 17 0 7 0 -7 0 17 0
0 -13 0 -17 0 -7 0 7 0 17 0
17 0 -13 0 17 0 7 0 7 0 50 0
0 -17 0 -13 0 17 0 7 0 -7 0 -50 0
7 0 17 0 -13 0 17 0 -7 0 18 -14 50 0
0 -7 0 17 0 -13 0 17 0 7 -14 -18 0 50 0
-7 0 7 0 17 0 -13 0 -17 0 -18 -14 18 14 50 0
0 7 0 7 0 17 0 -13 0 17 -14 18 -14 18 0 50 0
17 0 7 0 -7 0 -17 0 -13 0 50 0 18 -14 -18 -14 -50 0
0 17 0 -7 0 7 0 17 0 -13 0 50 -14 -18 -14 18 0 50 0
0 50 6 -15 0 0 -15 6 50 0 50 0 15 -6 0 0 -6 15 0 50
50 0 15 6 0 0 -6 -15 0 -50 0 -50 6 15 0 0 -15 -6 50 0 0
50 0 0 -50 6 -15 0 0 15 6 0 50 50 0 15 -6 0 0 6 15 -4 0
0 -50 50 0 15 6 0 0 6 -15 50 0 0 50 6 15 0 0 15 -6 0 -4 0
15 6 50 0 0 -50 6 -15 0 0 6 15 0 -50 50 0 15 -6 0 0 -1 0 -4 0
6 -15 0 50 50 0 15 6 0 0 15 -6 50 0 0 50 6 15 0 0 0 -1 0 -4 0
0 0 -15 6 -50 0 0 50 6 15 0 0 -6 15 0 50 -50 0 15 6 -1 0 1 0 4 0
0 0 6 15 0 50 50 0 -15 6 0 0 15 6 50 0 0 50 -6 15 0 1 0 -1 0 -4 0
6 15 0 0 -15 6 -50 0 0 50 15 6 0 0 -6 15 0 50 50 0 -4 0 -1 0 1 0 -4 0
-15 6 0 0 6 15 0 50 -50 0 -6 15 0 0 15 6 50 0 0 50 0 4 0 1 0 -1 0 -4 0
"""


def gram_certificate():
    rows = [[100]]
    for i, line in enumerate(LOWER.strip().splitlines(), start=1):
        lower = list(map(int, line.split()))
        assert len(lower) == i
        for row, value in zip(rows, lower):
            row.append(value)
        rows.append(lower + [100])
    assert len(rows) == 30
    reduced = [row.copy() for row in rows]
    for i in range(30):
        reduced[i][i] -= 1
    # Fraction-free elimination gives the leading principal minors of M-I.
    previous = 1
    for k in range(len(rows)):
        pivot = reduced[k][k]
        assert pivot > 0
        for i in range(k+1, 30):
            for j in range(k+1, 30):
                numerator = pivot*reduced[i][j] - reduced[i][k]*reduced[k][j]
                quotient, remainder = divmod(numerator, previous)
                assert remainder == 0
                reduced[i][j] = quotient
        previous = pivot
    return rows, previous


def unclocked_law(graph):
    neighbors = graph.neighbors
    colors = {}
    def color(i):
        if i == len(graph.edges):
            return True
        e = graph.edges[i]
        unavailable = {c for other, c in colors.items() if set(other).intersection(e)}
        for c in range(3):
            if c not in unavailable:
                colors[e] = c
                if color(i+1):
                    return True
                del colors[e]
        return False
    assert color(0)
    law = Counter()
    for missing in range(3):
        nb = [[] for _ in neighbors]
        for (a, b), c in colors.items():
            if c != missing:
                nb[a].append(b)
                nb[b].append(a)
        cycles = []
        seen = set()
        for v in range(len(nb)):
            if v in seen:
                continue
            cycle = []
            u, prev = v, -1
            while u not in seen:
                cycle.append(u)
                seen.add(u)
                u, prev = next(w for w in nb[u] if w != prev), u
            cycles.append(cycle)
        for directions in product((1,-1), repeat=len(cycles)):
            word = set()
            for cycle, step in zip(cycles, directions):
                path = cycle[::step]
                word.update(zip(path, path[1:]+path[:1]))
            law[frozenset(word)] += F(1, 3*2**len(cycles))
    assert sum(law.values()) == 1
    return law


def verify_prism(graph, M):
    dirs = list(graph.dirs)
    law = unclocked_law(graph)
    tests = 0
    for v, neighbors in enumerate(graph.neighbors):
        true_table = Counter()
        for i,j in permutations(range(3), 2):
            for bit in range(2):
                out = bit ^ (graph.vertex_turn(neighbors[i], v, neighbors[j]) % 2)
                labels = [0]*3
                labels[i], labels[j] = 1+bit, 3+out
                true_table[tuple(labels)] = F(1,12)
        # A symbol indicator is its ordinary occupancy part plus its signed clock part.
        basis = {}
        for i,u in enumerate(neighbors):
            arrival, departure = (u,v), (v,u)
            for state in range(5):
                if state == 0:
                    occ = [int(arrival not in word and departure not in word) for word in law]
                    basis[i,state] = occ, None, 0
                else:
                    edge = arrival if state <= 2 else departure
                    occ = [F(int(edge in word),2) for word in law]
                    sign = F(1 if state % 2 else -1, 2)
                    basis[i,state] = occ, dirs.index(edge), sign
        for (i,a),(j,b) in product(basis, repeat=2):
            x, u, sa = basis[i,a]
            y, w, sb = basis[j,b]
            gram = sum(mass*xx*yy for mass, xx, yy in zip(law.values(),x,y))
            if u is not None and w is not None:
                gram += sa*sb*F(M[u][w],300)
            target = sum(p for row,p in true_table.items() if row[i]==a and row[j]==b)
            assert gram == target
            tests += 1
    return tests


def tapped_block():
    # 0..4 index the outer prism cycle, 5..9 the inner one. Expand outer 0,1,2.
    adj = defaultdict(set)
    taps = range(3)
    def edge(a,b):
        adj[a].add(b)
        adj[b].add(a)
    def port(v,w):
        if v not in taps:
            return v,0
        label = 1 if w == (v-1)%5 else 2 if w == (v+1)%5 else 4
        return v,label
    for j in range(5):
        for a,b in [(j,(j+1)%5),(j+5,(j+1)%5+5),(j,j+5)]:
            edge(port(a,b),port(b,a))
    for v in taps:
        for a in range(1,8):
            for k in range(3):
                b = a^(1<<k)
                if a >= b:
                    continue
                if (a,b) == (1,3):
                    edge((v,1),(v,8))
                    edge((v,8),(v,3))
                else:
                    edge((v,a),(v,b))
    return adj


def spanning_routes(adj, start, end):
    stack = [([start], set(adj)-{start})]
    while stack:
        path, unused = stack.pop()
        v = path[-1]
        if not unused:
            if (start != end and v == end) or (start == end and start in adj[v] and path[1] < v):
                yield path
            continue
        if v == end and len(path) > 1:
            continue
        for w in adj[v] & unused:
            stack.append((path+[w], unused-{w}))


def capped_connectivity(adj, taps):
    cap = (-1,0)
    nb = {v: set(row) for v,row in adj.items()}
    nb[cap] = set(taps)
    for u in taps:
        nb[u].add(cap)
    assert len(nb) == 32 and all(len(row) == 3 for row in nb.values())
    cases = 0
    for deleted in combinations(nb,2):
        left = set(nb)-set(deleted)
        stack = [left.pop()]
        while stack:
            new = nb[stack.pop()] & left
            stack.extend(new)
            left.difference_update(new)
        assert not left
        cases += 1
    return cases


def block_controls():
    cube = {a:{a^(1<<k) for k in range(3)}-{0} for a in range(1,8)}
    for a,b in combinations((1,2,4),2):
        assert any(any({u,v} == {1,3} for u,v in zip(path,path[1:]))
                   for path in spanning_routes(cube,a,b))
    adj = tapped_block()
    taps = [(i,8) for i in range(3)]
    assert len(adj) == 31 and {v for v in adj if len(adj[v])!=3} == set(taps)
    mark = {(3,0),(4,0)}
    counts = []
    for a,b in [(taps[0],taps[0]), *combinations(taps,2)]:
        total = marked = 0
        for path in spanning_routes(adj,a,b):
            pairs = zip(path,path[1:]+(path[:1] if a == b else []))
            total += 1
            marked += any({u,v} == mark for u,v in pairs)
        counts.append((total,marked))
    assert counts == [(8,7),(12,10),(14,8),(14,10)]
    return counts, capped_connectivity(adj,taps)


if __name__ == "__main__":
    inner = [(4,0),(1,4),(-3,2),(-3,-2),(1,-4)]
    prism = Embedded([(3*x,3*y) for x,y in inner],inner)
    matrix, det = gram_certificate()
    print("30 positive leading minors of M-I, final determinant", det)
    print("exact five-symbol pair moments checked", verify_prism(prism,matrix))
    print("block (all, marked) cycles/paths and capped vertex-pair deletion checks", block_controls())
