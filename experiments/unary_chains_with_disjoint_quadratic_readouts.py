"""Monotone threshold encoding and sparse chain witnesses.

The reversal puts every guard in the order used by the interpolation routine.
Positions in local lists are in activation order, starting at the free root.
"""

from itertools import combinations
from one_guard_readouts_by_binary_group_products import accepts


def values(tests, word):
    return sum((sum(word >> i & word >> j & 1 for i, j in edges) % 2) << h
               for h, (_, _, edges) in enumerate(tests))


class Chains:
    def __init__(self, sizes, allowed):
        if len(sizes) < 2 or min(sizes) < 1:
            raise ValueError('at least two nonempty classes')
        positions = [[] for _ in sizes]
        stops = [[] for _ in sizes]
        requests = [[[] for _ in range(n)] for n in sizes]
        pair_tests = []
        for i, j in combinations(range(len(sizes)), 2):
            relation = set(allowed[i, j])
            if any(not (0 <= x < sizes[i] and 0 <= y < sizes[j]) for x, y in relation):
                raise ValueError('unknown endpoint')
            entries = [(x, y) for x in range(sizes[i]) for y in range(sizes[j])
                       if sum((x-d, y-e) in relation for d in (0, 1) for e in (0, 1)) % 2]
            # Two separate copies of the same pair contribute zero on every legal stop.
            if not entries:
                entries = [(0, 0), (0, 0)]
            for h, (x, y) in enumerate(entries):
                requests[i][x].append((i, j, h, 0))
                requests[j][y].append((i, j, h, 1))
            pair_tests.append((i, j, len(entries)))

        guards = []
        markers = []
        wires = {}
        for i, requests_i in enumerate(requests):
            first = len(guards)
            local = []
            for requests_x in requests_i:
                for key in requests_x:
                    wires[key] = len(guards)
                    guards.append(first)
                a = len(guards)
                guards.extend([first]*4)
                local.extend([(a, a+2), (a+1, a+3)])
                stops[i].append(len(guards)-first-1)
            positions[i].extend(range(first, len(guards)))
            markers.append(local)
        cross = [[(wires[i, j, h, 0], wires[i, j, h, 1]) for h in range(width)]
                 for i, j, width in pair_tests]
        n = len(guards)
        rev = lambda x: n-1-x
        self.guards = [(0, 1) if j == guards[j] else (1 << rev(j-1), 0)
                       for j in reversed(range(n))]
        self.tests = [(0, 0, [(rev(i), rev(j)) for i, j in es])
                      for es in markers+cross]
        self.stops = stops
        self.positions = [list(map(rev, p)) for p in positions]
        self.allowed = allowed
        assert sorted(i for _, _, pairs in self.tests for p in pairs for i in p) == list(range(n))

    def at(self, counts):
        return sum(1 << i for row, t in zip(self.positions, counts) for i in row[:t])

    def encode(self, labels):
        return self.at([lst[j] for lst, j in zip(self.stops, labels)])

    def decode(self, x):
        if not (accepts(self.guards, [], x) and values(self.tests, x) == (1 << len(self.tests))-1):
            raise ValueError('not a satisfying threshold word')
        z = tuple(lst.index(sum(x >> i & 1 for i in p)) for p, lst in zip(self.positions, self.stops))
        assert all((z[i], z[j]) in self.allowed[i, j] for i, j in combinations(range(len(z)), 2))
        return z


def unary_paths(guards):
    children = [[] for _ in guards]
    roots, paths = [], [0]*len(guards)
    for i in reversed(range(len(guards))):
        m, c = guards[i]
        assert m.bit_count() <= 1 and (not m or m > 1 << i)
        paths[i] = 1 << i
        if m and not c:
            j = m.bit_length()-1
            children[j].append(i)
            paths[i] |= paths[j]
        else:
            roots.append(i)
    def walk(i):
        yield i
        for j in children[i]:
            yield from walk(j)
    order = [i for root in roots for i in walk(root)]
    return children, order, paths


def compress_leaves(guards, value, x, k):
    children, order, paths = unary_paths(guards)
    target = (1 << k)-1
    assert value(x) == target and accepts(guards, [], x)
    while True:
        active = [i for i in order if (x >> i) & 1
                  and all(not (x >> j) & 1 for j in children[i])]
        if len(active) <= 2*k:
            break
        experiment = active[:2*k+1]
        for mask in range(1, 1 << len(experiment)):
            y = x ^ sum(1 << i for h, i in enumerate(experiment) if mask >> h & 1)
            assert accepts(guards, [], y)
            if value(y) == target:
                x = y
                break
        else:
            raise AssertionError('degree bound violated')
    return x, active, paths


def pair_contributions(guards, value, x, k):
    """Produce all local consistency witnesses for the threshold-slot reduction."""
    y, ends, paths = compress_leaves(guards, value, x, k)
    chosen = [paths[i] for i in ends]
    assert all(accepts(guards, [], p) for p in chosen)
    assert all(accepts(guards, [], p | q) for p, q in combinations(chosen, 2))
    slots = chosen + [p & q for p, q in zip(chosen, chosen[1:])]
    assembled, state = 0, value(0)
    for h, p in enumerate(slots):
        assembled ^= p
        state ^= value(p) ^ value(0)
        for q in slots[:h]:
            state ^= value(p ^ q) ^ value(p) ^ value(q) ^ value(0)
    assert y == assembled and value(y) == state == (1 << k)-1
    return y, ends
