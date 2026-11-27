"""Finite checks for rigid signed-switch pins and interleaved stretched cycles."""

from collections import Counter, deque
from itertools import combinations, product


def cyclic_core():
    # Ordered (positive difference, negative (start,difference) pairs) on Z/13.
    templates = [(1, ((12, 3), (6, 4))), (2, ((4, 5), (8, 6)))]
    sites = 13
    guards = []
    for step, pairs in templates:
        for j in range(sites):
            positive = (j, (j+step) % sites)
            negative = [((j+s) % sites, (j+s+d) % sites) for s, d in pairs]
            guards.append((positive, negative))
    return sites, guards


def incidence_girth(sites, guards):
    adjacency = [[] for _ in range(sites+len(guards))]
    for i, (positive, negative) in enumerate(guards):
        for u, v in [positive]+negative:
            b = len(adjacency)
            endpoints = [sites+i, u, v]
            adjacency.append(endpoints)
            for endpoint in endpoints:
                adjacency[endpoint].append(b)
    best = len(adjacency)+1
    for start in range(len(adjacency)):
        queue = deque([start])
        distance = {start: 0}
        parent = {start: None}
        while queue:
            v = queue.popleft()
            for w in adjacency[v]:
                if w not in distance:
                    distance[w] = distance[v]+1
                    parent[w] = v
                    queue.append(w)
                elif parent[v] != w and parent[w] != v:
                    best = min(best, 1+distance[v]+distance[w])
    return best


def check_core():
    sites, guards = cyclic_core()
    edges = set()
    degrees = Counter()
    for positive, negative in guards:
        rows = [positive]+negative
        assert len(set(v for row in rows for v in row)) == 2*len(rows)
        for u, v in rows:
            assert tuple(sorted((u, v))) not in edges
            edges.add(tuple(sorted((u, v))))
            degrees.update((u, v))
    assert set(degrees.values()) == {12}
    feasible = []
    planted_raw_tests = 0
    for word in range(1 << sites):
        required_poles = []
        for (u, v), negative in guards:
            right = lambda i: (word >> i) & 1
            can_correct = right(u) == right(v)
            can_wrong = all(right(x) != right(y) for x, y in negative)
            if not can_correct and not can_wrong:
                break
            required_poles.append((can_correct, can_wrong))
        else:
            assert all(pair == (True, False) for pair in required_poles)
            feasible.append(word)
            for (u, v), negative in guards:
                assert 1 + right(u) + right(v) != 2
                for x, y in negative:
                    assert right(x) + (right(y) ^ 1) != 2
                planted_raw_tests += 1 + len(negative)
    assert feasible == [0, (1 << sites)-1]
    return sites, len(guards), incidence_girth(sites, guards), planted_raw_tests


def stretched_cycle_checks():
    # Three main positions alternate with three spacers, each of which has its
    # own copy of the rigid core. The right sites of those pins are disjoint.
    size = 6
    main = tuple(range(0, size, 2))
    spacers = tuple(range(1, size, 2))
    syndromes = []
    for y in product(range(2), repeat=size):
        syndromes.append(tuple(y[j] ^ y[(j+1) % size] for j in range(size)))
    probe_count = 0
    for p_size in (1, 2):
        for p_main in combinations(main, p_size):
            for s_size in range(len(spacers)+1):
                for p_spacers in combinations(spacers, s_size):
                    past = p_main + p_spacers
                    future = [j for j in range(size) if j not in past]
                    for z in syndromes:
                        assert sum(z[j] for j in past) % 2 == sum(z[j] for j in future) % 2
                    for expected in product(range(2), repeat=p_size):
                        for actual in product(range(2), repeat=p_size):
                            active = list(p_spacers) + [pos for pos, x, y in
                                                       zip(p_main, expected, actual) if x == y]
                            # One negative right sign imposes parity one on edge 0.
                            coeff = sum((-1)**sum(z[j] for j in past) for z in syndromes
                                        if all(z[j] == (j == 0) for j in active))
                            assert (coeff != 0) == (expected == actual)
                            probe_count += 1

    raw_count = 0
    for signs in product(range(2), repeat=size):
        if sum(signs) % 2 != 1:
            continue
        for active_main in product(range(2), repeat=len(main)):
            active = dict(zip(main, active_main))
            active.update(dict.fromkeys(spacers, True))
            raw_exists = False
            gates = 0
            for y in product(range(2), repeat=size):
                pairs = [(y[i], y[(i+1) % size] ^ signs[i]) for i in range(size)]
                gates += all(not active[i] or x == z for i, (x, z) in enumerate(pairs))
                raw_exists |= all(active[i]+x+z != 2 for i, (x, z) in enumerate(pairs))
            assert bool(gates) == raw_exists == (not all(active_main))
            raw_count += 1
    return probe_count, raw_count


if __name__ == '__main__':
    n, guards, girth, planted = check_core()
    probes, raw = stretched_cycle_checks()
    print(f'Rigid core: 2/{2**n} compatible right words, uniquely fixed {guards} guards, girth {girth}')
    print(f'{planted} raw planted block tests across both orientations')
    print(f'{probes} interleaved Fourier selectors and {raw} sign/activation raw-extension checks')
