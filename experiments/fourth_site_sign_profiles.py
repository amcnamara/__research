"""Exact boundary tables and global sign synchronization. No third-party packages."""

from collections import Counter, defaultdict
from itertools import product
from random import Random


def literal(entry, spins):
    return (1 if entry > 0 else -1) * spins[abs(entry) - 1]


def face_loss(values):
    return (values.count(1) - 2) ** 2


def boundary_table(body):
    table = {}
    for word in product((-1, 1), repeat=4):
        sums = [sum(literal(a, word) for a in row) for row in body]
        if all(abs(value) == 1 for value in sums):
            table[tuple(-value for value in sums)] = word
    return table


def solve_profiles(components):
    graph = defaultdict(list)
    for ports, table in components:
        reps = sorted(row for row in table if row[0] == 1)
        assert len(table) == 2 * len(reps)
        assert len(reps) in (1, 2)
        base = reps[0]
        roots = {}
        for j, site in enumerate(ports):
            group = base[j] * reps[-1][j]
            ref = roots.setdefault(group, j)
            other = ports[ref]
            relative = base[j] * base[ref] * (1 if site * other > 0 else -1)
            graph[abs(site)].append((abs(other), relative))
            graph[abs(other)].append((abs(site), relative))
    spins = [0] * max(graph)
    for site in graph:
        if spins[site - 1]:
            continue
        spins[site - 1] = 1
        stack = [site]
        while stack:
            current = stack.pop()
            for neighbor, relative in graph[current]:
                value = relative * spins[current - 1]
                if spins[neighbor - 1] == -value:
                    return None
                if not spins[neighbor - 1]:
                    spins[neighbor - 1] = value
                    stack.append(neighbor)
    return spins


def check_coupled_control(body, table):
    rng = Random(1010)
    checked = 0
    for n in (8, 12, 64):
        cycle = [(i + 1, (i + 1) % n + 1) for i in range(n)]
        chords = [(i + 1, i + n // 2 + 1) for i in range(n // 2)]
        pairs = list(zip(cycle[:n // 2], cycle[n // 2:])) + list(zip(chords[::2], chords[1::2]))
        for _ in range(20):
            planted = [rng.choice((-1, 1)) for _ in range(n)]
            modules = []
            for edges in pairs:
                ports = []
                for a, b in edges:
                    phase = rng.choice((-1, 1))
                    ports.extend((a * phase * planted[a - 1], -b * phase * planted[b - 1]))
                modules.append((ports, table))
            degree = Counter(abs(a) for ports, _ in modules for a in ports)
            assert set(degree.values()) == {3}
            assert all(len(set(map(abs, ports))) == 4 for ports, _ in modules)
            answer = solve_profiles(modules)
            assert answer is not None
            for ports, _ in modules:
                y = tuple(literal(a, answer) for a in ports)
                x = table[y]
                assert all(face_loss([literal(a, x) for a in row] + [out]) == 0
                           for row, out in zip(body, y))
            # The first edge is in the original cycle. One reversal frustrates it.
            modules[0][0][0] *= -1
            assert solve_profiles(modules) is None
            if n == 8:
                assert not any(all(tuple(literal(a, trial) for a in ports) in table
                                   for ports, _ in modules)
                               for trial in product((-1, 1), repeat=n))
            checked += 2
    return checked


def check():
    exact_two = [tuple(j for j in range(1, 5) if j != i) for i in range(1, 5)]
    table = boundary_table(exact_two)
    assert set(table) == {y for y in product((-1, 1), repeat=4) if sum(y) == 0}
    counts = Counter()
    for y in product((-1, 1), repeat=4):
        raw = face_loss(list(y))
        costs = [sum(face_loss([literal(a, x) for a in row] + [out])
                     for row, out in zip(exact_two, y))
                 for x in product((-1, 1), repeat=4)]
        best = min(costs)
        assert raw <= 4 * best and best <= raw
        assert best == int(raw > 0)
        if not best:
            assert costs.count(0) == 1 and table[y] == y
        counts[y.count(1), best] += 1
    assert len(counts) == 5

    two_pairs = [(2, 3, 4), (1, 3, 4), (1, 2, -4), (1, 2, -3)]
    available = boundary_table(two_pairs)
    assert set(available) == {y for y in product((-1, 1), repeat=4)
                              if y[0] == -y[1] and y[2] == -y[3]}
    tests = check_coupled_control(two_pairs, available)
    print(f"{tests} cubic signed controls verified. Two-pair and three-pair bodies have "
          f"{len(available)} and {len(table)} profiles. All 256 internal/boundary words "
          "give optimized losses 1, 1, 0, 1, 1 by boundary weight.")


if __name__ == "__main__":
    check()
