"""Exact small controls for synchronized cuts, repaired matchings and the leaf law."""
from collections import Counter, deque
from fractions import Fraction
from itertools import combinations, product
from math import inf
from random import Random


def cut(bits, edges):
    return sum(bits[a] != bits[b] for a, b in edges)


def literal_graph(clauses, weight):
    ports, edges, triangles = {}, [], []
    for clause in clauses:
        sites = []
        for literal in clause:
            j = sum(len(p) for p in ports.values()) * 2
            ports.setdefault(abs(literal), []).append((j, j + 1))
            sites.append(j + int(literal < 0))
        for flip in (0, 1):
            triangles.extend(combinations([s ^ flip for s in sites], 2))
    for pairs in ports.values():
        assert weight % len(pairs) == 0
        edges.extend((p, n) for p, _ in pairs for _, n in pairs
                     for _ in range(weight // len(pairs)))
    return ports, edges + triangles


def fold(bits, ports):
    result = list(bits)
    for pairs in ports.values():
        votes = sum(bits[p] + 1 - bits[n] for p, n in pairs)
        value = int(votes >= len(pairs))
        for p, n in pairs:
            result[p], result[n] = value, 1 - value
    return result


def logical_controls():
    words = 0
    for signs in product((1, -1), repeat=3):
        clauses = [[1, 2, 3], [s * v for s, v in zip(signs, (1, 2, 4))]]
        ports, edges = literal_graph(clauses, 4)
        assert set(Counter(v for edge in edges for v in edge).values()) == {6}
        for bits in product((0, 1), repeat=12):
            result = fold(bits, ports)
            vals = {i: result[pairs[0][0]] for i, pairs in ports.items()}
            failures = sum(len({vals[abs(l)] ^ (l < 0) for l in row}) == 1 for row in clauses)
            assert cut(bits, edges) <= cut(result, edges) == 32 - 4 * failures
            words += 1
    return words


def distances(graph, start):
    seen = {start: 0}
    work = deque([start])
    while work:
        src = work.popleft()
        for dst in graph[src]:
            if dst not in seen:
                seen[dst] = seen[src] + 1
                work.append(dst)
    return seen


def connect(graph, a, b):
    assert a != b and a not in graph[b]
    graph[a].add(b)
    graph[b].add(a)


def remove(graph, a, b):
    graph[a].remove(b)
    graph[b].remove(a)


def repair_controls():
    # Multiple batches on the very same pair of clouds force parallel and short-cycle skips.
    rng = Random(2811)
    k, girth = 384, 5
    graph = [set() for _ in range(2*k)]
    repairs = skips = rectangles = 0
    for degree in range(1, 5):
        right = list(range(k, 2*k))
        rng.shuffle(right)
        original = list(enumerate(right))
        matching, missing = set(), []
        for a, b in original:
            if distances(graph, a).get(b, inf) < girth-1:
                missing.append((a, b))
            else:
                connect(graph, a, b)
                matching.add((a, b))
        skips += len(missing)
        for a, b in missing:
            left_dist, right_dist = distances(graph, a), distances(graph, b)
            if left_dist.get(b, inf) >= girth-1:
                connect(graph, a, b)
                matching.add((a, b))
                continue
            c, d = next((c, d) for c, d in sorted(matching) if all(
                dist.get(v, inf) > girth for v in (c, d) for dist in (left_dist, right_dist)))
            remove(graph, c, d)
            matching.remove((c, d))
            for edge in [(a, d), (c, b)]:
                connect(graph, *edge)
                matching.add(edge)
            repairs += 1
        assert len(matching) == len({a for a, b in matching}) == len({b for a, b in matching}) == k
        assert all(len(adj) == degree for adj in graph)
        for a, b in matching:
            remove(graph, a, b)
            assert distances(graph, a).get(b, inf) >= girth-1
            connect(graph, a, b)
        for _ in range(200):
            x = {a for a in range(k) if rng.getrandbits(1)}
            y = {b for b in range(k, 2*k) if rng.getrandbits(1)}
            def count(edges):
                return sum(a in x and b in y for a, b in edges)
            assert abs(count(original)-count(matching)) <= 2*len(missing)
            rectangles += 1
    assert repairs and skips
    return skips, repairs, rectangles


def cut_bounds():
    # A two-regular triangle lift on six sites. Enumerate every clone cut and every
    # cut rectangle to check rounding against the batch discrepancy actually present.
    base = [(0, 1), (1, 2), (2, 0)]
    physical = [(2*a+i, 2*b+(i ^ (j == 2))) for j, (a, b) in enumerate(base) for i in (0, 1)]
    delta = max(abs(Fraction(sum(a in x and b in y for a, b in [(0, 0), (1, 1)]), 2)
                    - Fraction(len(x)*len(y), 4))
                for x in ((), (0,), (1,), (0, 1)) for y in ((), (0,), (1,), (0, 1)))
    hist = Counter()
    for bits in product((0, 1), repeat=6):
        k = cut(bits, physical)
        hist[k] += 1
        choices = [cut([bits[2*i+pick[i]] for i in range(3)], base)
                   for pick in product((0, 1), repeat=3)]
        assert Fraction(sum(choices), 8*3) >= Fraction(k, 6) - 2*delta
        actual = sum(all(len({bits[a], bits[b], leaf}) > 1
                         for (a, b), leaf in zip(physical, leaves))
                     for leaves in product((0, 1), repeat=6))
        assert actual == 2**k
    z = sum(count*2**k for k, count in hist.items())
    optimum = max(hist)
    for threshold in range(optimum+1):
        lower = sum(count*2**k for k, count in hist.items() if k <= threshold)
        assert Fraction(lower, z) <= Fraction(64 * 2**threshold, 2**optimum)
    return sum(hist.values()), len(hist)


if __name__ == '__main__':
    print('Occurrence words folded against exact signed loss:', logical_controls())
    print('Skipped edges, degree-preserving switches, rectangle checks:', *repair_controls())
    print('Clone cuts, occupied cut shells:', *cut_bounds())
