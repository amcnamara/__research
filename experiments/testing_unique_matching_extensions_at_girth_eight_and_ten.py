"""Finite witnesses for the two open-port matching constructions.

The listed socket orders were found by shuffling each colour separately
and swapping two sockets of a colour to remove short cycles. The tests
use just these orders and the incidence lists, with no random search.
"""
from functools import lru_cache
from collections import deque
from itertools import combinations, product

from forcing_every_surviving_triple_in_the_twisted_colouring import triples, tests

def covers(rows, n):
    """Count exact covers enumerating only compatible completions."""
    tests = [sum(1 << i for i in t) for t in rows]
    columns = [sum(1 << r for r, t in enumerate(rows) if i in t) for i in range(n)]
    assert all(columns)
    ban = [sum(1 << i for i, a in enumerate(columns) if a & c) for c in columns]

    @lru_cache(None)
    def solve(left, live):
        if not left:
            return 1
        count = 0
        choices = min((row & live for r, row in enumerate(tests) if (left >> r) & 1),
                      key=int.bit_count)
        while choices:
            lsb = choices & -choices
            i = lsb.bit_length()-1
            assert columns[i] & left == columns[i]
            count += solve(left ^ columns[i], live & ~ban[i])
            choices ^= lsb
        return count

    return solve((1 << len(rows))-1, (1 << n)-1)


def planted_rows(assign):
    d = len(assign[0]) // 2
    for c, sockets in enumerate(assign):
        assert sorted(sockets) == [i for i in range(d, 3*d+6) if (i-d)//6 != c]
    return [[(i, sockets[2*i], sockets[2*i+1]) for i in range(d)] for sockets in assign]


def graph(n, rows):
    adj = [set() for _ in range(n + len(rows))]
    for r, row in enumerate(rows, n):
        for i in row:
            assert 0 <= i < n
            adj[r].add(i)
            adj[i].add(r)
    return adj


def girth(adj):
    best = len(adj)+1
    for v in range(len(adj)):
        dist = {v: 0}
        queue = deque([v])
        while queue:
            a = queue.popleft()
            if 2*dist[a] >= best:
                continue
            for b in adj[a]:
                if b not in dist:
                    dist[b] = dist[a]+1
                    queue.append(b)
                elif dist[b] >= dist[a]:
                    best = min(best, dist[a]+dist[b]+1)
    return best


def check_cuts(adj):
    assert all(len(neighbors) == 3 for neighbors in adj)
    for i, j in combinations(range(len(adj)), 2):
        seen = {i, j}
        queue = [next(k for k in range(3) if k not in seen)]
        seen.add(queue[0])
        for v in queue:
            for x in adj[v] - seen:
                seen.add(x)
                queue.append(x)
        assert len(seen) == len(adj)


SOCKETS = {
    8: (
        (26, 34, 32, 30, 16, 33, 27, 31, 24, 20, 21, 23, 25, 35, 22, 18, 19, 17, 29, 28),
        (29, 14, 24, 10, 25, 27, 30, 35, 28, 23, 34, 22, 15, 11, 32, 31, 26, 12, 13, 33),
        (33, 35, 34, 17, 14, 32, 16, 15, 19, 30, 20, 29, 12, 28, 13, 11, 31, 10, 21, 18),
    ),
    10: (
        (89, 75, 40, 84, 70, 94, 64, 42, 44, 80, 86, 65, 60, 81, 82, 49, 95, 37, 66, 71, 79, 77, 51, 52, 54, 90, 98, 73, 47, 91, 48, 72, 96, 69, 46, 78, 88, 41, 38, 92, 76, 43, 97, 55, 45, 57, 50, 74, 59, 67, 56, 87, 62, 68, 58, 53, 39, 63, 93, 85, 61, 83),
        (60, 54, 64, 83, 47, 61, 51, 49, 96, 34, 46, 95, 31, 48, 78, 66, 93, 73, 62, 35, 81, 33, 89, 45, 80, 86, 32, 67, 63, 87, 76, 77, 98, 90, 53, 91, 70, 82, 74, 79, 75, 50, 94, 58, 85, 44, 84, 55, 72, 56, 43, 68, 69, 57, 92, 36, 59, 71, 97, 65, 88, 52),
        (71, 58, 72, 89, 75, 62, 96, 59, 74, 39, 50, 81, 97, 66, 61, 80, 69, 84, 98, 92, 52, 63, 70, 65, 42, 93, 94, 78, 55, 67, 51, 90, 53, 88, 35, 79, 73, 33, 87, 40, 91, 34, 64, 37, 41, 60, 56, 82, 95, 54, 83, 32, 31, 49, 86, 77, 85, 68, 38, 76, 57, 36),
    ),
}


def cap(slots):
    """Heawood graph with one missing right vertex. Attach the rigid part."""
    d = len(slots[0]) // 2
    start = 3*d+6
    ports = []
    layers = planted_rows(slots)
    assert covers(sum(layers, []), start) == 1
    for c, step in enumerate((0, 1, 3)):
        ports.append(start + (-step) % 7)
        for b in range(1, 7):
            layers[c].append((start+(b-step) % 7, start+6+b, d+6*c+b-1))
    # 1,0 for constant points. 2 and 3 refer to x and its complement.
    code = [1]*d + [0]*(start-d) + [2]*7 + [3]*6
    n = len(code)
    for c, layer in enumerate(layers):
        assert sorted(i for row in layer for i in row) == [i for i in range(n) if i != ports[c]]
    rows = sum(layers, [])
    for bits in product((0, 1), repeat=3):
        # The unique planted solution fixes all special variables to zero.
        # Independently count legal occupations of the other 13 positions.
        allowed = []
        for word in range(1 << 13):
            labels = [int(i < d) for i in range(start)] + [(word >> i) & 1 for i in range(13)]
            if tuple(labels[i] for i in ports) != bits:
                continue
            if all(sum(labels[i] for i in row) == 1 for row in rows):
                allowed.append(labels)
        expected = [[(0, 1, bits[0], 1-bits[0])[b] for b in code]] if len(set(bits)) == 1 else []
        assert allowed == expected
    return code, ports, layers


def expand(code, ports, layers):
    """Actual 42-per-shore controls. Check the literal projection on every row."""
    source = tests(triples())
    count = len(source)
    n = len(code)
    rows = []
    for c, layer in enumerate(layers):
        here = [tuple(n*i+k for k in row) for i in range(count) for row in layer]
        for row in here:
            tags = sorted(code[v % n] for v in row)
            assert tags == [0, 0, 1] or (tags == [0, 2, 3] and len({v//n for v in row}) == 1)
        for old in source[c*42:(c+1)*42]:
            external = [n*i+ports[c] for i in old]
            assert [v//n for v in external] == old and all(code[v % n] == 2 for v in external)
            here.append(external)
        assert sorted(x for row in here for x in row) == list(range(n*count))
        rows.extend(here)
    return graph(n*count, rows)


def main():
    for goal, slots in SOCKETS.items():
        code, ports, layers = cap(slots)
        n = len(code)
        capped = graph(n, sum(layers, []) + [ports])
        assert girth(capped) == goal
        check_cuts(capped)
        rows = graph(n, sum(layers, []))
        assert girth(rows) == goal
        full = expand(code, ports, layers)
        assert girth(full) == goal
        print(f"girth {goal}, {n} variables per copy, {len(capped)*(len(capped)-1)//2} cuts,"
              f" two boundary extensions, {len(full)//2} triples")


if __name__ == "__main__":
    main()
