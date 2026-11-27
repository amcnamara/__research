"""Rooted successor determinants, shared orientation messages and Boolean clause rings."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from random import Random

from paired_forest_states import determinant


def bits(count):
    return product((0, 1), repeat=count)


def rotor_rows(cycles):
    rows = {}
    for group, (vertices, tips) in enumerate(cycles):
        assert len(vertices) == len(tips)
        for i, v in enumerate(vertices):
            assert v not in rows
            rows[v] = group, (tips[i], tips[i - 1])
    return rows


def strongly_connected(rows):
    graph = {v: {w for w in heads if w in rows} for v, (_, heads) in rows.items()}
    def reachable(v):
        reached = {v}
        stack = [v]
        while stack:
            new = graph[stack.pop()] - reached
            reached.update(new)
            stack.extend(new)
        return reached
    reach = {v: reachable(v) for v in rows}
    remaining = set(rows)
    blocks = []
    while remaining:
        v = min(remaining)
        block = tuple(sorted(w for w in reach[v] if v in reach[w]))
        blocks.append(block)
        remaining.difference_update(block)
    return blocks


def block_value(rows, block, probabilities):
    index = {v: i for i, v in enumerate(block)}
    matrix = [[Fraction(i == j) for j in range(len(block))] for i in range(len(block))]
    for i, v in enumerate(block):
        phase, heads = rows[v]
        p = probabilities.get(phase, 0)
        for w, weight in zip(heads, (1 - p, p)):
            if w in index:
                matrix[i][index[w]] -= weight
    return determinant(matrix)


def block_tools(rows, block):
    # A change on a row is a difference of coordinate vectors; the
    # incidence rank is the number of joins in its graph of head pairs.
    parent = defaultdict(dict)
    for v in block:
        i, hs = rows[v]
        a, b = (w if w in block else None for w in hs)
        if a != b:
            parent[i].setdefault(a, a)
            parent[i].setdefault(b, b)
    ranks = Counter()
    for v in block:
        i, hs = rows[v]
        a, b = (w if w in block else None for w in hs)
        if a == b:
            continue
        while parent[i][a] != a:
            a = parent[i][a]
        while parent[i][b] != b:
            b = parent[i][b]
        if a != b:
            parent[i][a] = b
            ranks[i] += 1
    return ranks


def weighted_count(rows, weights, pinned=None):
    """Sum block determinants on a forest of unpinned phase incidences."""
    pinned = pinned or {}
    blocks = strongly_connected(rows)
    ranks = [block_tools(rows, block) for block in blocks]
    graph = {('phase', i): [] for i in weights if i not in pinned}
    for b, rank in enumerate(ranks):
        node = ('block', b)
        graph[node] = []
        for i in rank.keys() - pinned.keys():
            graph[node].append(('phase', i))
            graph['phase', i].append(node)
    seen = set()

    def visit(node, predecessor):
        if node in seen:
            raise ValueError("phase incidence cycle needs conditioning")
        seen.add(node)
        child = {v[1]: visit(v, node) for v in graph[node] if v != predecessor}
        kind, idx = node
        if kind == 'phase':
            result = list(weights[idx])
            for msg in child.values():
                result = [a * b for a, b in zip(result, msg)]
            return sum(result) if predecessor is None else result
        factor = Fraction(1)
        probabilities = dict(pinned)
        for i, msg in child.items():
            total = sum(msg)
            if not total:
                return 0 if predecessor is None else [0, 0]
            factor *= total
            probabilities[i] = Fraction(msg[1], total)
        high = [i for i in child if ranks[idx][i] > 1]
        def fixed(parent_value):
            values = probabilities.copy()
            if predecessor is not None:
                values[predecessor[1]] = parent_value
            total = 0
            for setting in bits(len(high)):
                weight = factor
                for i, val in zip(high, setting):
                    p = probabilities[i]
                    weight *= p if val else 1 - p
                    values[i] = val
                total += weight * block_value(rows, blocks[idx], values)
            return total
        return fixed(None) if predecessor is None else [fixed(0), fixed(1)]

    total = 1
    for i, val in pinned.items():
        total *= weights[i][val]
    for node in graph:
        if node not in seen:
            total *= visit(node, None)
    return total


def failing_cycles(rows, setting):
    unseen = set(rows)
    traps = 0
    while unseen:
        v = next(iter(unseen))
        path = set()
        while v in unseen:
            unseen.remove(v)
            path.add(v)
            i, heads = rows[v]
            v = heads[setting[i]]
        traps += v in path
    return traps


def formula_cycles(clauses):
    occurrences = defaultdict(list)
    for c, clause in enumerate(clauses):
        assert len({abs(lit) for lit in clause}) == len(clause)
        for j, lit in enumerate(clause):
            occurrences[abs(lit) - 1].append((c, j, lit > 0))
    cycles = []
    vertices = {(c, j): sum(map(len, clauses[:c])) + j for c, row in enumerate(clauses)
                for j in range(len(row))}
    dummy = len(vertices)
    for i in range(len(occurrences)):
        seq = []
        next_tips = []
        for c, j, positive in occurrences[i]:
            seq.extend([vertices[c, j], dummy])
            dummy += 1
            nxt = vertices[c, (j + 1) % len(clauses[c])]
            next_tips.append((nxt, -1) if positive else (-1, nxt))
        tips = [entry for j in range(len(next_tips))
                for entry in (next_tips[j][0], next_tips[(j + 1) % len(next_tips)][1])]
        cycles.append((seq, tips))
    return cycles


def brute(rows, weights, pinned):
    value = 0
    for setting in bits(len(weights)):
        if any(setting[i] != v for i, v in pinned.items()) or failing_cycles(rows, setting):
            continue
        weight = 1
        for i, v in enumerate(setting):
            weight *= weights[i][v]
        value += weight
    return value


def checks():
    rng = Random(43)
    trials = 0
    # A clause chain and a high-rank single rotor have tree incidences.
    for clauses in ([[1, -2, 3], [-3, 4], [4, -5, 6]], [[-1, 2], [-2, 3], [-3, -4]]):
        rows = rotor_rows(formula_cycles(clauses))
        count = max(i for i, _ in rows.values()) + 1
        for _ in range(40):
            weights = {i: (rng.randint(1, 5), rng.randint(1, 5)) for i in range(count)}
            pins = {i: rng.randrange(2) for i in weights if rng.randrange(4) == 0}
            assert weighted_count(rows, weights, pins) == brute(rows, weights, pins)
            trials += 1
    rows = rotor_rows([([0, 1, 2, 3], [-1, 0, -1, 2])])
    assert max(max(block_tools(rows, b).values(), default=0) for b in strongly_connected(rows)) == 2
    for _ in range(40):
        w = {0: (rng.randint(1, 8), rng.randint(1, 8))}
        assert weighted_count(rows, w) == brute(rows, w, {})
        trials += 1
    # A size-3 SCC with independent rank-one updates is an OR condition.
    # Reusing variables across SCCs produces an arbitrary CNF.
    old = [[1, -2, 3], [-1, 2, 3], [-1, -2, -3], [1, 2, -3]]
    copies = defaultdict(list)
    split = []
    n = 0
    for clause in old:
        new = []
        for lit in clause:
            n += 1
            copies[abs(lit)].append(n)
            new.append(n if lit > 0 else -n)
        split.append(new)
    split.extend([-u, seq[(j + 1) % len(seq)]] for seq in copies.values() for j, u in enumerate(seq))
    cycles = formula_cycles(split)
    assert all(len(seq) == 6 for seq, _ in cycles)
    rows = rotor_rows(cycles)
    assert all(max(block_tools(rows, b).values(), default=0) <= 1 for b in strongly_connected(rows))
    success = 0
    for setting in bits(n):
        failures = sum(not any(bool(setting[abs(lit)-1]) == (lit > 0) for lit in clause)
                       for clause in split)
        assert failures == failing_cycles(rows, setting)
        success += not failures
    assert success == sum(all(any(bool(v[abs(l)-1]) == (l > 0) for l in c) for c in old)
                          for v in bits(3))
    cyclic = rotor_rows(formula_cycles([[1, 2], [-1, -2]]))
    w = {0: (2, 7), 1: (3, 5)}
    try:
        weighted_count(cyclic, w)
    except ValueError:
        pass
    else:
        raise AssertionError("expected nonforest phase incidence")
    assert sum(weighted_count(cyclic, w, {0: val}) for val in (0, 1)) == brute(cyclic, w, {})
    print(trials, "weighted pinned counts and one cutset compared;",
          2**n, "clause settings;", success, "rooted orientations")


if __name__ == '__main__':
    checks()
