"""Enumerate matching boundaries on the six-port cubic coloring example.

Run directly with Python 3.10+.  All counts are over labelled edges.
"""

from collections import Counter, deque
from fractions import Fraction
from itertools import combinations

N = 44
PORTS = (4, 16, 29, 31, 36, 40)
CHORDS = (
    (0, 17), (1, 24), (2, 20), (3, 37), (5, 28), (6, 18), (7, 14),
    (8, 43), (9, 23), (10, 35), (11, 30), (12, 41), (13, 27),
    (15, 22), (19, 39), (21, 32), (25, 38), (26, 34), (33, 42),
)
RING = tuple((i, (i + 1) % N) for i in range(N))
EDGES = RING + CHORDS
MASKS = tuple(m for m in range(64) if m.bit_count() % 2 == 0)
EXPECTED = """
71/316 39/125 49/181 40/165 35/152 36/164 21/104 29/52
32/154 43/148 35/168 44/110 39/162 37/99 24/73 24/63
37/134 35/156 49/192 38/102 43/184 32/90 23/66 29/70
36/128 32/64 48/112 19/68 38/90 31/78 23/58 18/48
""".split()


def adjacency(n, edges):
    graph = [set() for _ in range(n)]
    for a, b in edges:
        assert a != b and b not in graph[a]
        graph[a].add(b)
        graph[b].add(a)
    return graph


def girth(graph):
    """Shortest replacement path for each deleted edge, plus the edge."""
    best = len(graph) + 1
    for start, row in enumerate(graph):
        for end in row:
            if start >= end:
                continue
            queue = deque([(start, 0)])
            seen = {start}
            while queue:
                x, distance = queue.popleft()
                if x == end:
                    best = min(best, distance + 1)
                    break
                if distance + 1 >= best:
                    continue
                for y in graph[x] - seen:
                    if x != start or y != end:
                        seen.add(y)
                        queue.append((y, distance + 1))
    return best


def verify_cuts():
    # At most four ring transitions are possible below a cut of size six.
    all_bits = (1 << N) - 1
    ports = sum(1 << v for v in PORTS)
    chords = [(1 << u) | (1 << v) for u, v in CHORDS]
    tested = 0
    for r in (2, 4):
        for changes in combinations(range(N), r):
            side = 0
            for i in changes:
                side ^= (1 << i) - 1
            crossing = r + sum(0 < (side & c) < c for c in chords)
            if crossing == 2:
                small = min((side, side ^ all_bits), key=int.bit_count)
                assert small.bit_count() == 1 and small & ports
            for part in (side, side ^ all_bits):
                if crossing + (part & ports).bit_count() < 6:
                    assert part.bit_count() <= 3
                tested += 1
    assert tested == 273394
    return tested


def has_internal_odd_cycle(graph, mate):
    # Open paths ending on unused ports cannot certify a closed odd cycle.
    unseen = set(range(N))
    while unseen:
        stack = [unseen.pop()]
        closed, size = True, 0
        while stack:
            u = stack.pop()
            size += 1
            neighbors = graph[u] - {mate[u]}
            assert len(neighbors) in (1, 2)
            closed &= len(neighbors) == 2
            new = neighbors & unseen
            unseen -= new
            stack.extend(new)
        if closed and size % 2:
            return True
    return False


def census(graph):
    """Branch once on the first uncovered vertex, including its external edge."""
    port = {v: 1 << i for i, v in enumerate(PORTS)}
    mate = [None] * N
    totals, trapped = Counter(), Counter()
    witnesses = {}

    def visit(i, mask):
        while i < N and mate[i] is not None:
            i += 1
        if i == N:
            totals[mask] += 1
            if has_internal_odd_cycle(graph, mate):
                trapped[mask] += 1
                witnesses.setdefault(mask, tuple(mate))
            return
        if i in port:
            mate[i] = -1
            visit(i + 1, mask | port[i])
            mate[i] = None
        for j in sorted(graph[i]):
            if mate[j] is None:
                mate[i], mate[j] = j, i
                visit(i + 1, mask)
                mate[i] = mate[j] = None

    visit(0, 0)
    assert set(totals) == set(trapped) == set(MASKS)
    assert [f"{trapped[m]}/{totals[m]}" for m in MASKS] == EXPECTED
    assert sum(trapped.values()) == 1129 and sum(totals.values()) == 3876
    worst = min((Fraction(trapped[m], totals[m]), m) for m in MASKS)
    assert worst == (Fraction(21, 104), 12)
    return witnesses


def check_complete_graph(witnesses):
    """Realize every mask on one block in the K7 expansion, testing actual edges."""
    hosts = range(7)
    neighbors = [sorted(set(hosts) - {i}) for i in hosts]

    def site(i, j):
        return i * N + PORTS[neighbors[i].index(j)]

    external = {(i, j): (site(i, j), site(j, i)) for i, j in combinations(hosts, 2)}
    colored = [(i*N + u, i*N + v, k % 2 if k < N else 2)
               for i in hosts for k, (u, v) in enumerate(EDGES)]
    colored.extend((u, v, 2) for u, v in external.values())
    graph = adjacency(7*N, [(u, v) for u, v, _ in colored])
    assert girth(graph) >= 7
    for col in range(3):
        assert sorted(x for u, v, c in colored if c == col for x in (u, v)) == list(range(7*N))
    for m in MASKS:
        active = [j for j in neighbors[0] if m & (1 << (j - 1))]
        chosen = {(0, j) for j in active} | set(zip(active[::2], active[1::2]))
        masks = [0] * 7
        for i, j in chosen:
            masks[i] |= 1 << neighbors[i].index(j)
            masks[j] |= 1 << neighbors[j].index(i)
        assert masks[0] == m
        matched = [external[edge] for edge in chosen]
        for i, mask in enumerate(masks):
            matched.extend((i*N + u, i*N + v) for u, v in enumerate(witnesses[mask]) if u < v)
        assert sorted(x for edge in matched for x in edge) == list(range(7*N))
        remaining = [row.copy() for row in graph]
        for a, b in matched:
            remaining[a].remove(b)
            remaining[b].remove(a)
        assert all(len(row) == 2 for row in remaining)
        unseen = set(range(7*N))
        obstructed = set()
        while unseen:
            start = unseen.pop()
            prev, curr = start, min(remaining[start])
            cycle = [start]
            while curr != start:
                cycle.append(curr)
                unseen.remove(curr)
                prev, curr = curr, (remaining[curr] - {prev}).pop()
            if len(cycle) % 2 and len({v // N for v in cycle}) == 1:
                obstructed.add(start // N)
        assert len(obstructed) == 7


if __name__ == "__main__":
    graph = adjacency(N, EDGES)
    assert all(len(row) == 3 - (u in PORTS) for u, row in enumerate(graph))
    assert not any(graph[u] & set(PORTS) for u in PORTS)
    assert girth(graph) >= 7
    print("Block girth", girth(graph), "oriented cut tests", verify_cuts())
    check_complete_graph(census(graph))
    assert 2 * 187**10 < 208**10
    print("32 masks, 1129 trapped of 3876, minimum 21/104 at mask 12.")
    print("K7 expansion: three color classes and all 32 full matching controls verified.")
