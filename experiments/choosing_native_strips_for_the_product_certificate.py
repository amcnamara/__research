"""Minimize on two BFS layerings and check the strip/orientation dynamic programs."""
from collections import deque
from itertools import combinations, product
from random import Random
from thermal_parity_at_exact_interaction_order import loss

def graph_for(n, rows):
    neighbors = [set() for _ in range(n)]
    for row in rows:
        for u, v in combinations([abs(x)-1 for x in row], 2):
            neighbors[u].add(v)
            neighbors[v].add(u)
    return neighbors

def distances(neighbors, root):
    levels = [-1]*len(neighbors)
    levels[root] = 0
    queue = deque([root])
    while queue:
        u = queue.popleft()
        for v in neighbors[u]:
            if levels[v] < 0:
                levels[v] = levels[u]+1
                queue.append(v)
    assert min(levels) >= 0
    return levels

def optimal_strip(rows, r, q, lo, hi, width):
    sites = [v for v, level in enumerate(r) if lo <= level <= hi]
    internal = [row for row in rows if all(lo <= r[abs(x)-1] <= hi for x in row)]
    table = {0: (0, 0)}
    previous = []
    for level in range(max(q)+1):
        current = [v for v in sites if q[v] == level]
        if len(previous) + len(current) > width:
            return None
        due = [row for row in internal if max(q[abs(x)-1] for x in row) == level]
        new = {}
        for mask in range(1 << len(current)):
            bits = sum((mask >> j & 1) << v for j, v in enumerate(current))
            new[bits] = min((cost + loss(boundary | bits, due), word | bits)
                            for boundary, (cost, word) in table.items())
        table = new
        previous = current
    optimum, word = min(table.values())
    assert loss(word, internal) == optimum
    return optimum, word, sum(1 << v for v in sites)

def search(rows, r, q, width):
    last = max(r)
    states = {}
    intervals = {}
    for lo in range(last+1):
        cross = [row for row in rows
                 if min(r[abs(x)-1] for x in row) < lo <= max(r[abs(x)-1] for x in row)]
        for hi in range(lo, last+1):
            strip = optimal_strip(rows, r, q, lo, hi, width)
            if strip is None:
                break
            intervals[lo, hi] = strip
            internal, word, bits = strip
            for flip, candidate in enumerate((word, word ^ bits)):
                if lo == 0:
                    states[lo, hi, flip] = internal, candidate
                else:
                    choices = [(internal + prev_cost + loss(prev_word | candidate, cross),
                                prev_word | candidate)
                               for (_, end, _), (prev_cost, prev_word) in states.items()
                               if end+1 == lo]
                    if choices:
                        states[lo, hi, flip] = min(choices)
    finals = [pair for (_, hi, _), pair in states.items() if hi == last]
    return min(finals) if finals else None, intervals

def exhaustive_partitions(rows, r, intervals):
    values = []
    last = max(r)
    for cuts in product((0, 1), repeat=last):
        stops = [-1] + [j for j, flag in enumerate(cuts) if flag] + [last]
        strips = [intervals.get((a+1, b)) for a, b in zip(stops, stops[1:])]
        if any(s is None for s in strips):
            continue
        for flips in product((0, 1), repeat=len(strips)):
            word = sum(s[1] ^ (s[2] if flag else 0) for s, flag in zip(strips, flips))
            values.append(loss(word, rows))
    return min(values) if values else None

def small_checks():
    rng = Random(47)
    cases = 0
    for _ in range(8):
        n = 9
        rows = [tuple(x*rng.choice((-1, 1)) for x in (i, i+1, i+2)) for i in range(1, n-1)]
        rows += [tuple(rng.choice((-1, 1))*x for x in rng.sample(range(1, n+1), 3))]
        neighbors = graph_for(n, rows)
        r, q = distances(neighbors, 0), distances(neighbors, n-1)
        exact = min(loss(x, rows) for x in range(1 << n))
        for width in range(2, n+1):
            result, intervals = search(rows, r, q, width)
            brute = exhaustive_partitions(rows, r, intervals)
            assert (result[0] if result else None) == brute
            if result:
                assert loss(result[1], rows) == result[0] >= exact
            if width == n:
                assert result[0] == exact
            cases += 1
    return cases

def grid_check():
    side, per_cell = 8, 5
    def cell(i, j):
        start = (side*i+j)*per_cell+1
        return list(range(start, start+per_cell))
    rows = []
    for i, j in product(range(side), repeat=2):
        current = cell(i, j)
        rows.extend(combinations(current, 3))
        for x, y in ((i+1, j), (i, j+1)):
            if x >= side or y >= side:
                continue
            other = cell(x, y)
            for left, right in ((current, other), (other, current)):
                rows.extend((u, v, w) for u, v in combinations(left, 2) for w in right)
    n = side*side*per_cell
    graph = graph_for(n, rows)
    r = distances(graph, cell(0, 0)[0]-1)
    q = distances(graph, cell(side-1, 0)[0]-1)
    for t in range(1, side+1):
        cutoff = [sum(min(r[abs(x)-1] for x in row) < max(r[abs(x)-1] for x in row)
                      and max(r[abs(x)-1] for x in row) % t == residue for row in rows)
                  for residue in range(t)]
        assert t*min(cutoff) <= len(rows)
        for lo, level in product(range(max(r)+1), range(max(q)+1)):
            bag = sum(lo <= rv < lo+t and level <= qv <= level+1 for rv, qv in zip(r, q))
            assert bag <= 5*(2*t+2)
    return n, len(rows)

if __name__ == '__main__':
    print('Strip search and exhaustive partition optima:', small_checks(), 'cases.')
    print('All layer-width and cut-residue bounds on (sites, clauses):', grid_check())
