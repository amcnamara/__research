"""Exact finite checks for signed-cycle projection of left activation gates."""
from collections import Counter, defaultdict, deque
from itertools import combinations, product


def negative_cycles(edges, maximum):
    result = []
    for size in range(2, min(len(edges), maximum) + 1):
        for ids in combinations(range(len(edges)), size):
            graph = defaultdict(list)
            parity = 0
            for index in ids:
                u, v, negative, _, _ = edges[index]
                graph[u].append(v)
                graph[v].append(u)
                parity ^= negative
            if not parity or any(len(adj) != 2 for adj in graph.values()):
                continue
            seen = set()
            todo = [next(iter(graph))]
            while todo:
                u = todo.pop()
                if u not in seen:
                    seen.add(u)
                    todo.extend(graph[u])
            if len(seen) == len(graph):
                result.append(ids)
    return result


def activators(edges, cycle):
    need = {}
    for i in cycle:
        _, _, _, var, val = edges[i]
        if var in need and need[var] != val:
            return None
        need[var] = val
    return need


def propagate(edges, remaining, n):
    graph = defaultdict(list)
    for i in remaining:
        u, v, sign, _, _ = edges[i]
        graph[u].append((v, sign))
        graph[v].append((u, sign))
    word = {}
    for root in range(n):
        if root in word:
            continue
        word[root] = 0
        todo = deque([root])
        while todo:
            u = todo.popleft()
            for v, s in graph[u]:
                if v not in word:
                    word[v] = word[u] ^ s
                    todo.append(v)
    return word


def check_family():
    # The two parallel ports give both a repeated-literal cycle and, after
    # changing the second pole, an impossible activation condition.
    ports = [(0, 1, 0, 0), (0, 1, 0, 0), (1, 2, 1, 0),
             (2, 0, 2, 1), (1, 3, 2, 0), (3, 0, 1, 1)]
    comparisons = discarded = repeated = packed = 0
    for signs in product(range(2), repeat=len(ports)):
        for second in range(2):
            edges = [(u, v, s, var, second if i == 1 else val)
                     for i, ((u, v, var, val), s) in enumerate(zip(ports, signs))]
            listed = []
            for cycle in negative_cycles(edges, 4):
                clause = activators(edges, cycle)
                if clause is None:
                    discarded += 1
                else:
                    repeated += len(clause) < len(cycle)
                    listed.append((set(cycle), clause))
            for left in product(range(2), repeat=3):
                active = {i for i, (_, _, _, var, val) in enumerate(edges)
                          if left[var] == val}
                bad = [cycle for cycle, need in listed
                       if all(left[var] == val for var, val in need.items())]
                assert all(cycle <= active for cycle in bad)
                def loss(word):
                    return sum((word[u] ^ word[v]) != s for i in active
                               for u, v, s, _, _ in [edges[i]])
                optimum = min(loss(word) for word in product(range(2), repeat=4))
                assert (optimum == 0) == (not bad)
                for whole in (False, True):
                    removed = set()
                    count = 0
                    for cycle in bad:
                        if removed.isdisjoint(cycle):
                            removed.update(cycle if whole else [min(cycle)])
                            count += 1
                    word = propagate(edges, active - removed, 4)
                    assert optimum <= loss(word) <= len(removed)
                    assert len(removed) <= (4 if whole else 1) * count
                    packed += whole and count > 0
                comparisons += 1
    assert discarded and repeated and packed
    return comparisons, discarded, repeated, packed


def check_balls():
    # Independent finite test of the radius and the sum of edge boundaries.
    from math import ceil, log
    n = 128
    graph = {u: {(u+a) % n for a in (-3, -1, 1, 3)} for u in range(n)}
    remaining = set(graph)
    cuts = pieces = 0
    beta = 1/8
    while remaining:
        ball = {min(remaining)}
        radius = 0
        while True:
            boundary = Counter(v for u in ball for v in graph[u] & (remaining-ball))
            if sum(boundary.values()) <= beta * 4 * len(ball):
                break
            ball.update(boundary)
            radius += 1
        assert radius <= 1 + ceil(log(n, 1+beta))
        cuts += sum(boundary.values())
        remaining -= ball
        pieces += 1
    assert 0 < cuts <= beta * 4 * n and pieces > 1
    return pieces, cuts


if __name__ == "__main__":
    checks, discarded, repeated, packed = check_family()
    pieces, cuts = check_balls()
    # A single negative 9-cycle saturates the oblivious testing bound.
    ring = [(i, (i+1) % 9, int(i == 0), i, i % 2) for i in range(9)]
    [cycle] = negative_cycles(ring, 9)
    clause = activators(ring, cycle)
    hits = sum(all(word[i] == v for i, v in clause.items())
               for word in product(range(2), repeat=9))
    assert hits == 1
    print(f"{checks} exhaustive word comparisons, {discarded} inconsistent cycles, "
          f"{repeated} repeated-activator cycles, {packed} positive packings, "
          f"{pieces} balls with {cuts} cut edges, {hits}/512 long-cycle hits")
