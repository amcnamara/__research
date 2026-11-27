"""Exact controls for hidden commuting clique completions and square-block repairs."""

from collections import defaultdict
from fractions import Fraction
from heapq import heappop, heappush
from itertools import combinations, permutations, product

import contextual_plane_relaxation as guarded


def pair(a, b):
    return tuple(sorted((a, b)))


def subsets(values):
    for count in range(len(values) + 1):
        yield from combinations(values, count)


def lifted(types, edges, clique_for_pair):
    graph = defaultdict(list)
    for a, b in edges:
        graph[a].append(b)
        graph[b].append(a)

    def move(walk, vertex):
        if len(walk) >= 2 and walk[-2] == vertex:
            return walk[:-1]
        return (*walk, vertex)

    paths = {}
    for root in range(len(types)):
        if root in paths:
            continue
        paths[root] = (('type', types[root]),)
        todo = [root]
        while todo:
            a = todo.pop()
            for b in graph[a]:
                walk = paths[a]
                if types[a] != types[b]:
                    clique = clique_for_pair[pair(types[a], types[b])]
                    walk = move(move(walk, ('clique', clique)), ('type', types[b]))
                if b in paths:
                    if paths[b] != walk:
                        return False
                else:
                    paths[b] = walk
                    todo.append(b)
    return True


def chordal(n, edges):
    left = set(range(n))
    while left:
        for a in left:
            neighbors = [b for b in left if pair(a, b) in edges]
            if all(pair(b, c) in edges for b, c in combinations(neighbors, 2)):
                left.remove(a)
                break
        else:
            return False
    return True


def compare_sandwiches():
    cases = 0
    # A four-cycle of cliques, with two distinct native sites carrying type zero.
    for cliques, types in [
        ([(0, 1), (1, 2), (2, 3), (3, 0)], [0, 1, 2, 3, 0]),
        ([(0, 1, 2), (2, 3), (3, 4), (4, 0)], [0, 1, 2, 3, 4, 0]),
    ]:
        clique_for_pair = {pair(a, b): i for i, scope in enumerate(cliques)
                           for a, b in combinations(scope, 2)}
        permitted = [pair(i, j) for i, j in combinations(range(len(types)), 2)
                     if types[i] == types[j] or pair(types[i], types[j]) in clique_for_pair]
        completions = {frozenset(edges) for edges in subsets(permitted)
                       if chordal(len(types), frozenset(edges))}
        for edges in subsets(permitted):
            assert lifted(types, edges, clique_for_pair) == any(
                set(edges) <= c for c in completions)
            cases += 1
    return cases


NAMES = (('a', 'b', 'u0'), ('u0', 'p0', 'r'), ('p0', 'c', 'u1'), ('u1', 'p1', 'r'),
         ('p1', 0, 'u2'), ('u2', 'p2', 'r'), ('p2', 1, 'u3'), ('u3', 2, 'r'))


def matrix_class(a):
    return min(a, guarded.scale(-1, a))


def local_scopes(old, forbidden, projectors):
    rows = [guarded.compiled_rows((*old, *(x ^ f for x, f in zip(word, forbidden))))
            for word in guarded.BITS3]
    scalar = matrix_class(guarded.scale(8, guarded.I4))
    scopes = []
    for k, names in enumerate(NAMES):
        scopes.append(tuple(site for i, site in enumerate(names)
                            if matrix_class(guarded.observable(projectors, [r[k][i] for r in rows])) != scalar))
    return tuple(scopes)


def port_partition(scopes):
    parent = {}
    def root(k):
        parent.setdefault(k, k)
        while parent[k] != k:
            k = parent[k]
        return k
    for scope in scopes:
        for v in scope[1:]:
            parent[root(v)] = root(scope[0])
    return tuple(min(j for j in range(3) if root(i) == root(j)) for i in range(3))


def partition_scopes(partition):
    return [tuple(i for i, root in enumerate(partition) if root == j)
            for j in set(partition)]


def context_costs(scopes_list):
    common = {(0, 1, 2): 0}
    for scopes in scopes_list:
        costs = {}
        for kept in subsets(range(8)):
            p = port_partition([scopes[k] for k in kept])
            costs[p] = min(costs.get(p, 9), 8 - len(kept))
        updated = {}
        for p, c in common.items():
            for q, d in costs.items():
                joined = port_partition(partition_scopes(p) + partition_scopes(q))
                updated[joined] = min(updated.get(joined, 33), c + d)
        common = updated
    return common


def split_incidence_is_forest(scopes, partitions):
    # Splitting a context by a partition separates precisely these physical ports.
    # Contract its component stars, rejecting the first cycle.
    parent = list(range(9))
    def root(i):
        while i != parent[i]:
            i = parent[i]
        return i
    for indices, part in zip(scopes, partitions):
        for group in partition_scopes(part):
            for j in group[1:]:
                a, b = root(indices[group[0]]), root(indices[j])
                if a == b:
                    return False
                parent[a] = b
    return True


def check_square():
    contexts = guarded.square_contexts()
    type_sets = []
    for _, _, _, projectors in contexts:
        atoms = [p for p in projectors if guarded.trace(p) != 0]
        types = set()
        for signs in product((-1, 1), repeat=4):
            matrix = tuple(sum(s * a for s, a in zip(signs, col)) for col in zip(*atoms))
            types.add(matrix_class(matrix))
        types.remove(matrix_class(guarded.scale(8, guarded.I4)))
        type_sets.append(types)
    assert all(len(c) == 7 for c in type_sets)
    assert all(len(a & b) <= 1 for a, b in combinations(type_sets, 2))
    united = set().union(*type_sets)
    assert len(united) == 33
    allowed = {pair(a, b) for scope in type_sets for a, b in combinations(scope, 2)}
    for triangle in combinations(united, 3):
        if all(pair(a, b) in allowed for a, b in combinations(triangle, 2)):
            assert any(set(triangle) <= scope for scope in type_sets)
    gadgets = profiles = 0
    for old in guarded.BITS3:
        group_costs = []
        for _, parity, _, projectors in contexts:
            local = [local_scopes(old, f, projectors) for f in guarded.BITS3 if sum(f) % 2 != parity]
            gadgets += len(local)
            if any(old):
                assert all(len(scope) <= 1 for gadget in local for scope in gadget)
            else:
                for gadget in local:
                    assert port_partition(gadget) == (0, 0, 0)
                    assert port_partition(gadget[:6] + gadget[7:]) == (0, 1, 2)
                group_costs.append(context_costs(local))
        if group_costs:
            best = 193
            for parts in product(*group_costs):
                profiles += 1
                if split_incidence_is_forest([c[0] for c in contexts], parts):
                    best = min(best, sum(cost[p] for cost, p in zip(group_costs, parts)))
            assert best == 8
    return gadgets, profiles


def check_cycle_separation():
    # Compare the shortest-tree oracle with explicit unbalanced cycles for integer gains.
    edges = ((0, 1), (0, 2), (1, 2), (1, 3), (2, 3))
    cycles = ((0, 1, 2), (1, 2, 3), (0, 1, 3, 2))
    checks = 0
    for lengths in product((0, 1), repeat=len(edges)):
        for gains in product((0, 1), repeat=len(edges)):
            table = dict(zip(edges, zip(lengths, gains)))
            exact = None
            for cycle in cycles:
                walk = list(zip(cycle, cycle[1:] + cycle[:1]))
                if sum(table[pair(a, b)][1] * (1 if a < b else -1) for a, b in walk):
                    cost = sum(table[pair(a, b)][0] for a, b in walk)
                    exact = cost if exact is None else min(exact, cost)
            candidates = []
            for root in range(4):
                queue = [(0, root, 0)]
                placed = {}
                while queue:
                    distance, a, location = heappop(queue)
                    if a in placed:
                        continue
                    placed[a] = (distance, location)
                    for b in range(4):
                        if b not in placed and pair(a, b) in table:
                            length, gain = table[pair(a, b)]
                            heappush(queue, (distance + length, b, location + (gain if a < b else -gain)))
                for (a, b), (length, gain) in table.items():
                    if placed[a][1] + gain != placed[b][1]:
                        candidates.append(placed[a][0] + length + placed[b][0])
            assert min(candidates, default=None) == exact
            checks += 1
    # Symmetric-difference ratio for random center priority, including ties in the metric.
    centers = set(range(5))
    orders = list(permutations(centers))
    priority_checks = 0
    for a in map(set, subsets(sorted(centers))):
        for b in map(set, subsets(sorted(centers))):
            if not a or not b:
                continue
            split = sum(next(v for v in p if v in a) != next(v for v in p if v in b) for p in orders)
            assert Fraction(split, len(orders)) == Fraction(len(a ^ b), len(a | b))
            priority_checks += 1
    return checks, priority_checks


if __name__ == '__main__':
    cases = compare_sandwiches()
    gadgets, profiles = check_square()
    separations, priorities = check_cycle_separation()
    print(f'{cases} hidden-completion comparisons, {gadgets} guarded gadgets, '
          f'{profiles} context-partition profiles; exact failed-block repair = 8')
    print(f'{separations} shortest-cycle separations and {priorities} priority ratios passed')
