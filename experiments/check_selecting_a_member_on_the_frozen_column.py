"""Local pressure on the two tests from the frozen-column argument.

The execution below uses short tags in place of compiled programs.
The finite graphs test movement and local data dependence. Graph sizes
in the asymptotic width comparison are checked separately in integers.
"""

from collections import Counter, deque
from itertools import combinations, product
from random import Random

from check_padded_clock_diagonals import enc, head, integer, parse, take

P, K = "10010111", 3
G, F = "111011", "1101110"
HEADER = head(P, K)


def network(n):
    assert n >= 3
    vertices = list(product(range(n), repeat=3))
    where = {x: i for i, x in enumerate(vertices)}
    edges = []
    for u, x in enumerate(vertices):
        for j in range(3):
            y = list(x)
            y[j] = (y[j] + 1) % n
            edges.append((u, where[tuple(y)]))
    # Give positions zero through five to the charged vertex.
    edges.sort(key=lambda z: 0 not in z)
    adj = [[] for _ in vertices]
    for e, (v, w) in enumerate(edges):
        adj[v].append((e, w))
        adj[w].append((e, v))
    assert len(edges) == len(set(edges)) == 3 * n**3
    assert all(len(t) == 6 for t in adj) and [e for e, _ in adj[0]] == list(range(6))
    return adj


def loads(n, adj):
    """Route every ordered pair, incrementing dimensions 0,1,2."""
    counts = Counter()
    for start in range(n**3):
        for stop in range(n**3):
            v = start
            for jump in (n * n, n, 1):
                while (v // jump) % n != (stop // jump) % n:
                    w = v + jump if v // jump % n < n - 1 else v - (n - 1) * jump
                    edge, = (e for e, end in adj[v] if end == w)
                    counts[edge] += 1
                    v = w
            assert v == stop
    assert len(counts) == 3 * n**3
    assert set(counts.values()) == {n**3 * (n - 1) // 2}
    assert max(counts.values()) <= n**4


def reached(adj, visible, start):
    route = {start: 0}
    todo = deque([start])
    while todo:
        u = todo.popleft()
        for e, v in adj[u]:
            bit = 1 << e
            if visible & bit or v in route:
                continue
            route[v] = route[u] ^ bit
            todo.append(v)
    return route


def big(adj, visible):
    todo = set(range(len(adj)))
    while todo:
        part = set(reached(adj, visible, next(iter(todo))))
        if len(part) * 2 > len(adj):
            return part
        todo.difference_update(part)
    raise AssertionError("no giant")


def failure(adj, data):
    return [i for i, edges in enumerate(adj) if (
        sum((data >> e) & 1 for e, _ in edges) % 2 != int(i == 0))]


def extension():
    rng = Random(120616)
    moved = local = 0
    for n in (3, 4, 5, 7, 9):
        adj = network(n)
        if n <= 4:
            loads(n, adj)
        names = range(3 * n**3)
        initial = reached(adj, 0, 0)
        assert len(initial) == n**3
        for v, path in initial.items():
            assert failure(adj, path) == [v]
        for _ in range(56):
            # Remove the six edges of an entire local check when possible.
            tested = rng.randrange(len(adj))
            narrow = (n * n - 1) // 2
            used = {e for e, _ in adj[tested]} if narrow >= 6 else set()
            fill = rng.sample([e for e in names if e not in used], narrow - len(used))
            large = sum(1 << e for e in used.union(fill))
            small = sum(1 << e for e in fill[:rng.randrange(len(fill) + 1)])
            all_free, some_free = big(adj, small), big(adj, large)
            assert some_free <= all_free
            bad = tested if tested in all_free else min(all_free)
            live = min(some_free)
            if used:
                assert tested not in some_free
            old = initial[bad]
            new = old ^ reached(adj, small, bad)[live]
            assert small & (old ^ new) == 0 and failure(adj, new) == [live]
            moved += int(bad != live)
            # Every fully visible vertex has its real transition to success.
            for v, edges in enumerate(adj):
                if all(large & 1 << e for e, _ in edges):
                    parity = sum((new >> e) & 1 for e, _ in edges) % 2
                    assert parity == int(v == 0)
                    local += 1
    print("extension pairs", 5 * 56, "actual moves", moved, "completed checks", local)


def cube_movement():
    """Exhaust small visible sets on a three-dimensional two-point cube."""
    adj = [[] for _ in range(8)]
    n_edges = 0
    for v in range(8):
        for bit in (1, 2, 4):
            if not v & bit:
                adj[v].append((n_edges, v ^ bit))
                adj[v ^ bit].append((n_edges, v))
                n_edges += 1
    errors = Counter()
    data = []
    for x in range(1 << n_edges):
        bad = failure(adj, x)
        errors[len(bad)] += 1
        if len(bad) == 1:
            data.append((x, bad[0]))
    assert not errors[0] and sum(errors.values()) == 4096
    feasible = {}
    extensions = 0
    for k in range(4):
        for cut in combinations(range(n_edges), k):
            mask = sum(1 << e for e in cut)
            giant = big(adj, mask)
            allowed = {x & mask for x, v in data if v in giant}
            assert allowed
            for e in cut:
                prev = mask ^ (1 << e)
                assert {x & prev for x in allowed} == feasible[prev]
                extensions += 1
            feasible[mask] = allowed
    assert any(len(s) < (1 << m.bit_count()) for m, s in feasible.items())
    print("cube", dict(errors), "views", len(feasible), "extensions", extensions)


def payload(code, z, m):
    contents = enc(code) + enc(z)
    assert len(contents) < m
    return contents + "1" * (m - len(contents))


def raw_branch(word):
    """Bit-level decision of P after the padding scan."""
    if word.startswith(HEADER):
        _, _, body = parse(word)
        code, tail = take(body.lstrip("0"))
        z, unused = take(tail)
        assert code in (G, F) and set(unused) == {"1"}
        if z[0] == "1":
            return 1, "short"
        if z[1:7].count("1") % 2 == 0:
            return 0, "early"
        # The reversed field at the end is recovered without reading a
        # data-dependent address. The unused copy does not enter the test.
        width, _ = take(z[::-1])
        adj = network(int(width, 2))
        data = int(z[1:1 + 3 * len(adj)][::-1], 2)
        for i, edges in enumerate(adj):
            if sum((data >> e) & 1 for e, _ in edges) % 2 != int(i == 0):
                return 0, "late"
        return 1, "end"
    raise ValueError("wrong header")


def tags():
    def full(y):
        # Reduced exponent only, for an independent literal padding scan.
        return HEADER + "0" * (len(y)**2 - len(HEADER) - len(y)) + y

    m, n = 768, 3
    adj = network(n)
    starts = reached(adj, 0, 0)
    exits = Counter()
    for i, data in starts.items():
        rho = format(data, "081b")[::-1]
        for select in (0, 1):
            details = str(select) + enc(G) + integer(m) + integer(n)[::-1]
            z = "0" + rho + rho + details
            main = full(payload(G, z, m))
            ans, reason = raw_branch(main)
            assert not ans and (reason == "early") == (i == 0)
            exits[reason] += 1
            lower = full(payload(F, "1" + details + integer(i + 1), 128))
            low, arm = raw_branch(lower)
            assert len(lower) < len(main) and low == 1 and arm == "short"
            # Same short answer, opposite status on the extra valid proof.
            assert raw_branch(full(payload(G, "0" + "0" * 162 + details, m))) == (
                0, "early")
    print("main tags", dict(exits), "lower acceptances", sum(exits.values()))


def width():
    # Each of 4 bounded-antecedent lines sees at most b atoms, with
    # six edges per atom, plus a single exceptional local check.
    for log_b in range(18, 769, 3):
        b = 1 << log_b
        n = 1 << (2 * log_b // 3)
        assert 3 * n**3 <= 8 * b * b
        assert 2 * (4 * b * 6 + 6) < n * n
    print("large width scales", len(range(18, 769, 3)))


if __name__ == "__main__":
    cube_movement()
    extension()
    tags()
    width()
