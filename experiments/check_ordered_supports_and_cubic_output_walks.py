"""Replay first controls, legal-word paths and robust distinct-support counting."""

from collections import Counter
from itertools import combinations, product
from math import comb
from random import Random

from first_control_lists_for_ordered_affine_outputs import (
    First, bound, parity_map, priority)
from sidon_interfaces import multiply, multiplicity, rank


def physical(p, guards, i, a):
    x = 0
    for j in reversed(range(i)):
        if (p >> j & 1) and ((a >> j) ^ (guards[j] & x).bit_count()) & 1:
            x |= 1 << j
    return x


def small():
    boundaries = walks = 0
    rand = Random(1452)
    for n, k in [(3, 1), (3, 2), (4, 1)]:
        largest = maxrank = count = 0
        for guards in product(*(range(0, 1 << n, 2 << i) for i in range(n))):
            for tests in product(range(1 << n), repeat=k):
                count += 1
                atlas = First(guards, tests)
                output = [rand.randrange(1 << n) for _ in range(n+1)]
                moves = atlas.moves(output)
                seen, response = set(), [0]*(1 << n)
                for a in range(1 << n):
                    raw, actual, all_words = {}, {}, []
                    for z in sorted(range(1 << n), key=priority):
                        x = physical(z, guards, n, a)
                        t = parity_map(tests, x)
                        response[z] |= 1 << ((a << k) | t)
                        raw.setdefault(t, z)
                        if x == z:
                            all_words.append(z)
                            actual.setdefault(t, z)
                    assert raw == actual
                    for t in range(1 << k):
                        boundaries += 1
                        assert atlas.solve(n, a, t) == actual.get(t)
                    seen.update(actual.values())
                    for x in all_words:
                        walks += 1
                        t = parity_map(tests, x)
                        path = list(atlas.walk(x, a, t))
                        assert path[-1] == actual[t]
                        for i, w in enumerate(path):
                            assert x >> i == w >> i and parity_map(tests, w) == t
                            assert w == physical(w, guards, n, a)
                            short = sorted(range(1 << i), key=priority)
                            suffix = x & -(1 << i)
                            assert w == next(z | suffix for z in short
                                             if physical(z | suffix, guards, n, a) == z | suffix
                                             and parity_map(tests, z | suffix) == t)
                            if i:
                                d = parity_map(output, path[i-1] ^ w)
                                assert not d or d in moves
                first, basis = [], []
                for z in sorted(range(1 << n), key=priority):
                    if rank(first+[response[z]]) > len(first):
                        first.append(response[z])
                        basis.append(z)
                assert basis == [z for z, _ in atlas.levels[-1]]
                assert seen.issubset(basis) and len(basis) <= bound(n, k)
                largest = max(largest, len(seen))
                maxrank = max(maxrank, len(basis))
        print('n,k,systems,max leaders,max rank', n, k, count, largest, maxrank)
    print('top boundary calls and full walks', boundaries, walks)


def many_steps(s=4, k=3):
    m = k*(s+1)
    n = m+1+k*s
    guards = [1 << m]*k+[1 << (m+1+i) for i in range(k*s)]+[0]*(k*s+1)
    constants = ((1 << (k*s+1))-1) << m
    tests = [1 << i | ((1 << s)-1) << (k+i*s) for i in range(k)]
    t = (1 << k)-1
    atlas = First(guards, tests)
    differences = set()
    for names in product(range(s), repeat=k):
        mask = sum(1 << (s*i+j) for i, j in enumerate(names))
        x = t | (1 << m) | (mask << (m+1))
        path = list(atlas.walk(x, constants, t))
        assert path[m] == x
        assert path[m+1] == ((mask << k) | (mask << (m+1)))
        differences.add(path[m] ^ path[m+1])
    assert len(differences) == s**k
    print('anchor competition, flags, tests, cut rank, cut steps',
          n, k, len(atlas.levels[m]), len(differences))


def graph(k, f):
    return {x | (multiply(x, multiply(x, x, k, f), k, f) << k)
            for x in range(1 << k)}


def spanning_tour(adjacency, good):
    # Walk both directions on a spanning tree and keep only valid first visits.
    vertices = set(adjacency)
    assert good <= vertices and multiplicity(good) <= 2
    edges = {a ^ b for a in vertices for b in adjacency[a]}
    assert not (0 in edges)
    start = min(good)
    parent = {start: None}
    stack = [(start, iter(adjacency[start]))]
    visit = [(start, 0)]
    time = 0
    while stack:
        a, choices = stack[-1]
        b = next(choices, None)
        if b is None:
            stack.pop()
            time += bool(stack)
        elif b not in parent:
            parent[b] = a
            stack.append((b, iter(adjacency[b])))
            time += 1
            if b in good:
                visit.append((b, time))
    assert set(parent) == vertices and time == 2*(len(vertices)-1)
    assert len(visit) == len(good)
    delta = {x ^ y: j-i for (x, i), (y, j) in zip(visit, visit[1:])}
    assert len(delta) == len(good)-1 and sum(delta.values()) <= time
    false = len(vertices)-len(good)
    bins = Counter(parent[x] for x in good-{start} if parent[x] not in good)
    assert sum(comb(b, 2) for b in bins.values()) <= comb(len(edges), 2)
    assert len(good)-1-sum(bins.values()) <= len(edges)
    for length in range(1, 9):
        volume = sum(comb(len(edges), j) for j in range(1, length+1))
        assert sum(v <= length for v in delta.values()) <= volume
        assert (length-1)*(len(good)-1) <= 2*false+(length+1)*volume
    return len(edges), false


def add_path(a, path):
    for x, y in zip(path, path[1:]):
        a.setdefault(x, set())
        a.setdefault(y, set())
        if x != y:
            a[x].add(y)
            a[y].add(x)


def columns(values, width):
    return [sum(((x >> j) & 1) << i for i, x in enumerate(values)) for j in range(width)]


def cubic():
    target = graph(4, 19)
    bad = sorted(set(range(256))-target)[:24]
    # Repeated encodings, private bits, a rank-preserving output change and offset.
    values = sorted(target)+bad+sorted(target)+[bad[0]]*3
    m = len(values)
    guards = [((1 << m)-1) & -(2 << j) for j in range(m)]+[0]*2
    b = [(1 << m)-1]
    first = First(guards, b)
    output = columns(values, 8)
    output[0] ^= output[3]
    output[2] ^= output[6]
    def perm(x):
        return x ^ ((x >> 3) & 1) ^ ((x >> 4) & 4) ^ 171
    assert len(set(map(perm, range(256)))) == 256
    legal = [1 << i | extra << m for i in range(m) for extra in range(4)]
    a = {}
    for x in legal:
        add_path(a, [171 ^ parity_map(output, z) for z in first.walk(x, (1 << (m+2))-1, 1)])
    assert set(a) == set(map(perm, values))
    print('repeated cubic test, physical words, distinct, tree data',
          len(legal), len(a), spanning_tour(a, set(map(perm, target))))
    # Cheap movement alone can accommodate many wrong outputs.
    for k, f in enumerate((7, 11, 19, 37, 67, 131, 283), 2):
        good = graph(k, f)
        table = sorted(good)
        a = {}
        width = k.bit_length()-1
        mask = (1 << width)-1
        for x, y in zip(table, table[1:]):
            path = [x]
            for i in range(0, 2*k, width):
                path.append(path[-1] ^ ((x ^ y) & (mask << i)))
            assert path[-1] == y
            add_path(a, path)
        size, false = spanning_tour(a, good)
        print('cubic path: bits, steps, spurious', k, size, false)


if __name__ == '__main__':
    small()
    many_steps()
    cubic()
