"""Construct and verify an exterior cut for a prescribed balanced pivot orientation."""

from collections import defaultdict, deque

from choosing_pivot_polarities_before_exterior_pairs import matching_sides
from gaussian_witnesses_on_signed_ordinary_triples import loss


def signed_components(edges):
    graph = defaultdict(list)
    pairs = set()
    for u, v, label in edges:
        pair = frozenset((u, v))
        if len(pair) != 2 or pair in pairs or label not in (0, 1):
            raise ValueError("expected a simple binary-labelled graph")
        pairs.add(pair)
        graph[u].append((v, label))
        graph[v].append((u, label))
    unseen = set(graph)
    while unseen:
        root = min(unseen)
        reached = {root}
        queue = deque([root])
        while queue:
            for w, _ in graph[queue.popleft()]:
                if w not in reached:
                    reached.add(w)
                    queue.append(w)
        unseen -= reached
        yield {u: graph[u] for u in sorted(reached)}


def shortest_unbalanced(graph):
    """Return the shortest parity-inconsistent cycle length, or None."""
    shortest = None
    for root in graph:
        distance = {(root, 0): 0}
        queue = deque(distance)
        while queue:
            u, parity = queue.popleft()
            if (u, parity) == (root, 1):
                length = distance[u, parity]
                shortest = length if shortest is None else min(shortest, length)
                break
            for v, label in graph[u]:
                state = v, parity ^ label
                if state not in distance:
                    distance[state] = distance[u, parity] + 1
                    queue.append(state)
    return shortest


def propagate(nodes, edge_bits):
    graph = {u: [] for u in nodes}
    for u, v, bit in edge_bits:
        graph[u].append((v, bit))
        graph[v].append((u, bit))
    word = {min(graph): 0}
    queue = deque(word)
    while queue:
        u = queue.popleft()
        for v, label in graph[u]:
            value = word[u] ^ label
            if v in word:
                if word[v] != value:
                    return None
            else:
                word[v] = value
                queue.append(v)
    return word


def component_cut(graph):
    """Find a cut within the cycle budget, or return None. Uses exact rational LP."""
    import z3

    edges = [(u, v, bit) for u in graph for v, bit in graph[u] if u < v]
    consistent = propagate(graph, edges)
    if consistent is not None:
        return consistent
    girth = shortest_unbalanced(graph)
    budget = len(edges) // girth
    solver = z3.SolverFor("QF_LRA")
    values = [z3.Real(f"cut_{i}") for i in range(len(edges))]
    for y in values:
        solver.add(y >= 0, y <= 1)
    for r, root in enumerate(graph):
        d = {(v, p): z3.Real(f"d_{r}_{j}_{p}")
             for j, v in enumerate(graph) for p in (0, 1)}
        solver.add(d[root, 0] == 0, d[root, 1] >= 1)
        for (u, v, _), y in zip(edges, values):
            for p in (0, 1):
                for flip, cost in ((0, y), (1, 1-y)):
                    difference = d[u, p] - d[v, p ^ flip]
                    solver.add(difference <= cost, -difference <= cost)
    solver.add(z3.Sum([1-y if label else y
                       for (_, _, label), y in zip(edges, values)]) <= budget)
    fixed = []
    for (u, v, _), y in zip(edges, values):
        solver.push()
        solver.add(y == 0)
        status = solver.check()
        solver.pop()
        if status not in (z3.sat, z3.unsat):
            raise RuntimeError("rational feasibility test did not finish")
        bit = int(status == z3.unsat)
        solver.add(y == bit)
        fixed.append((u, v, bit))
    status = solver.check()
    if status == z3.unsat:
        return None
    if status != z3.sat:
        raise RuntimeError("rational feasibility test did not finish")
    word = propagate(graph, fixed)
    assert word is not None and sum(word[u] ^ word[v] ^ b for u, v, b in edges) <= budget
    return word


def complete(rows, orientation, deleted=()):
    sides = matching_sides(rows, orientation)
    edges = [(abs(a), abs(b), 1 ^ int(a < 0) ^ int(b < 0))
             for p, bit in orientation.items() for a, b in sides[p, bit]]
    deleted = set(deleted)
    if not deleted.issubset(range(len(edges))):
        raise ValueError("deleted edge index out of range")
    exterior = {abs(v): 0 for group in sides.values() for pair in group for v in pair}
    kept = [e for i, e in enumerate(edges) if i not in deleted]
    for graph in signed_components(kept):
        bits = component_cut(graph)
        if bits is None:
            return None
        exterior.update(bits)
    candidates = [{**orientation, **{u: b ^ flip for u, b in exterior.items()}}
                  for flip in (0, 1)]
    scores = [loss(rows, word) for word in candidates]
    errors = sum(exterior[u] ^ exterior[v] ^ label for u, v, label in edges)
    assert sum(scores) == errors
    return candidates[scores.index(min(scores))], min(scores), errors
