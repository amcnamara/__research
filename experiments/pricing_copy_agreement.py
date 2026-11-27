"""Exact controls for free-color forests, compensated prices and duplicate scopes."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import gcd, prod


def square_colors(scopes, n):
    neigh = [set() for _ in range(n)]
    for scope in scopes:
        for a, b in combinations(scope, 2):
            neigh[a].add(b)
            neigh[b].add(a)
    square = [(v | set().union(*(neigh[j] for j in v)))-{i} for i, v in enumerate(neigh)]
    assert max(map(len, square)) <= 12
    colors = []
    for i, near in enumerate(square):
        forbidden = {colors[j] for j in near if j < i}
        colors.append(next(c for c in range(13) if c not in forbidden))
    return [tuple(j for j in range(n) if colors[j] == c) for c in range(1+max(colors))]


def take_edge(parents, a, b):
    x, y = a, b
    while x != parents[x]:
        x = parents[x]
    while y != parents[y]:
        y = parents[y]
    if x == y:
        return None
    result = parents[:]
    result[x] = y
    return result


def pair_forest(scopes, free, n):
    trimmed = [tuple(v for v in scope if v not in free) for scope in scopes]
    assert all(len(s) in (2, 3) for s in trimmed)
    parents = list(range(n))
    for s in trimmed:
        if len(s) == 2:
            parents = take_edge(parents, *s)
            assert parents is not None

    def extend(i, parents):
        if i == len(trimmed):
            return ()
        for a, b in combinations(trimmed[i], 2):
            new = take_edge(parents, a, b)
            if new is not None:
                tail = extend(i+1, new)
                if tail is not None:
                    return ((a, b),)+tail
        return None

    found = extend(0, list(range(n)))
    assert found is not None
    return found


def background(scopes, signs, free, n, edges):
    adj = [[] for _ in range(n)]
    for scope, polarity, (x, y) in zip(scopes, signs, edges):
        diff = 1 ^ ((polarity >> scope.index(x)) & 1) ^ ((polarity >> scope.index(y)) & 1)
        adj[x].append((y, diff))
        adj[y].append((x, diff))
    val = {}
    for u in range(n):
        if u in val:
            continue
        val[u] = 0
        frontier = [u]
        while frontier:
            site = frontier.pop()
            for v, d in adj[site]:
                if v in val:
                    assert val[v] == val[site] ^ d
                else:
                    val[v] = val[site] ^ d
                    frontier.append(v)
    return sum(val[u] << u for u in range(n) if u not in free)


def literal_count(word, scope, polarity):
    return sum(((word >> v) ^ (polarity >> i)) & 1 for i, v in enumerate(scope))


def cube(scopes, signs, free, n):
    bg = background(scopes, signs, free, n, pair_forest(scopes, free, n))
    free_mask = sum(1 << v for v in free)
    other = ((1 << n)-1) ^ free_mask
    words = {t ^ sum(b << v for v, b in zip(free, bits))
             for t in (bg, bg ^ other) for bits in product(range(2), repeat=len(free))}
    assert all(((1 << n)-1) ^ w in words for w in words)
    assert all(1 <= literal_count(w, s, sig) <= 2 for w in words for s, sig in zip(scopes, signs))
    return bg, other, words


def exact_mixture(scopes, signs, means):
    n = len(means)
    colors = square_colors(scopes, n)
    k = len(colors)
    support = Counter()
    for free in colors:
        target = [F(1, 2)+k*(means[v]-F(1, 2)) for v in free]
        assert all(0 <= t <= 1 for t in target)
        cutpoints = sorted({F(0), F(1), *target})
        bg, other, _ = cube(scopes, signs, free, n)
        for lo, hi in zip(cutpoints, cutpoints[1:]):
            pattern = sum(1 << v for v, t in zip(free, target) if lo < t)
            for w in (bg | pattern, (bg ^ other) | pattern):
                support[w] += (hi-lo)/(2*k)
    assert sum(support.values()) == 1
    assert len(support) <= 2*(n+k)
    for i, mean in enumerate(means):
        assert sum(p for w, p in support.items() if (w >> i) & 1) == mean
    return support


def small_hypergraphs():
    n = 6
    triples = list(combinations(range(n), 3))
    counts = Counter()
    for size in range(2, 5):
        for scopes in combinations(triples, size):
            deg = Counter(i for s in scopes for i in s)
            if len(deg) != n or max(deg.values()) > 2:
                continue
            for free in square_colors(scopes, n):
                selected = pair_forest(scopes, free, n)
                assert len(selected) == size
                counts["forests"] += 1
            counts["graphs"] += 1
    # Exact all 8^3 signings of a shared three-row proper input.
    scopes = ((0, 1, 2), (1, 3, 4), (2, 4, 5))
    for signs in product(range(8), repeat=3):
        for free in square_colors(scopes, n):
            _, _, words = cube(scopes, signs, free, n)
            counts["signed_words"] += len(words)
    return counts


def pricing_control():
    scopes = [(2*j, 2*j+1, (2*j+2) % 10) for j in range(5)]
    n = 10
    signs = (1, 3, 6, 4, 5)
    # Old variables alternate along the join sites, with an extra old color
    # at the odd cycle's last vertex. Satellite positions share a fourth old bit.
    labels = (0, 3, 1, 3, 0, 3, 1, 3, 2, 3)
    assert all(len({labels[i] for i in s}) == 3 for s in scopes)
    prices = (-3, 3, 4, -5, 3, 2, -4, 1, 0, -1)
    assert all(sum(u for i, u in enumerate(prices) if labels[i] == old) == 0 for old in set(labels))
    cost = lambda w: sum(u for i, u in enumerate(prices) if w & (1 << i))
    supplies = [w for w in range(1 << n) if all(literal_count(w, s, p) for s, p in zip(scopes, signs))]
    consistent = [w for w in supplies if all(len({(w >> i) & 1 for i, lab in enumerate(labels)
                                                  if lab == old}) == 1 for old in set(labels))]
    assert consistent and all(cost(w) == 0 for w in consistent)
    summary = []
    for denominator in (34, 26):
        corner = [F(1, 2) - F((u > 0)-(u < 0), denominator) for u in prices]
        mixture = exact_mixture(scopes, signs, corner)
        expected = -F(sum(map(abs, prices)), denominator)
        assert sum(cost(w)*p for w, p in mixture.items()) == expected
        rounded = min(mixture, key=lambda w: (cost(w), w))
        assert cost(rounded) <= expected and rounded not in consistent
        summary.append((denominator, expected, rounded, cost(rounded), len(mixture)))
    arbitrary = [F(1, 2)+F(i-5, 170) for i in range(n)]
    exact_mixture(scopes, signs, arbitrary)
    optimum = min(cost(w) for w in supplies)
    assert (len(consistent), optimum) == (10, -10)
    assert summary == [(34, F(-13, 17), 840, -10, 26), (26, F(-1), 840, -10, 26)]
    return len(consistent), optimum, summary


def global_corner_examples():
    # Old a,b are each split into two groups. Local adjacent-corner components
    # enforce a0+b0>=1 and a1+b1<=1. Nonzero compensated fields can tie here.
    feasible = [w for w in range(64) if (w & 3) and (w & 24) != 24]
    consistent = [w for w in feasible if (w & 3) == ((w >> 3) & 3)]
    assert len(consistent) == 8
    for a, b in product(range(-4, 5), repeat=2):
        price = (a, b, 0, -a, -b, 0)
        costs = {w: sum(p for i, p in enumerate(price) if (w >> i) & 1) for w in feasible}
        assert all(costs[w] == 0 for w in consistent)
        assert (min(costs.values()) == 0) == (a == b and a >= 0)
    # All eight old corners are forbidden. Pair its occurrences along the three
    # different cube directions, yielding eight distinct relaxed ternary scopes.
    grouped = {}
    scopes = []
    for w in range(8):
        scope = []
        for j in range(3):
            label = (j, min(w, w ^ (1 << j)))
            scope.append(grouped.setdefault(label, len(grouped)))
        scopes.append(tuple(scope))
    assert len(grouped) == 12 and len(set(scopes)) == 8
    assert all(any(not literal_count(w, (0, 1, 2), s) for s in range(8)) for w in range(8))
    mix = exact_mixture(scopes, tuple(range(8)), [F(1, 2)]*12)
    assert all(all(literal_count(w, sc, sg) for sc, sg in zip(scopes, range(8))) for w in mix)
    return len(consistent), 81, len(mix)


CUBE = list(product(range(2), repeat=3))


def hull(allowed):
    planes = set()
    for p, q, r in combinations(allowed, 3):
        a = tuple(x-y for x, y in zip(q, p))
        b = tuple(x-y for x, y in zip(r, p))
        normal = tuple(a[(i+1) % 3]*b[(i+2) % 3]-a[(i+2) % 3]*b[(i+1) % 3] for i in range(3))
        if not any(normal):
            continue
        level = sum(i*j for i, j in zip(normal, p))
        ys = [sum(i*j for i, j in zip(normal, s))-level for s in allowed]
        if min(ys) < 0 < max(ys):
            continue
        sign = 1 if min(ys) >= 0 else -1
        denom = gcd(*normal)
        planes.add((tuple(sign*i//denom for i in normal), sign*level//denom))
    return planes


def repeated_corner_hulls():
    counts = Counter()
    for p, q in product(CUBE, repeat=2):
        dist = sum(x != y for x, y in zip(p, q))
        words = [w for w in CUBE if w not in (p, q)]
        facets = hull(words)
        tight_at_fair = [normal for normal, level in facets if sum(normal) == 2*level]
        if dist == 1:
            direction = tuple(0 if a != b else 1-2*a for a, b in zip(p, q))
            assert tight_at_fair == [direction]
            counts["adjacent"] += 1
        else:
            assert not tight_at_fair
            for trial in product((1, 2), repeat=3):  # actual point trial/3
                assert all(sum(i*j for i, j in zip(normal, trial)) >= 3*level
                           for normal, level in facets)
            counts["interior"] += 1
        for price in product(range(-3, 4), repeat=3):
            ties = 2*min(sum(i*j for i, j in zip(price, w)) for w in words) == sum(price)
            in_cone = not any(price) or (dist == 1 and any(
                price == tuple(k*d for d in direction) for k in (1, 2, 3)))
            assert ties == in_cone
            counts["directions"] += 1
    return counts


def pairings(items):
    if not items:
        yield ()
        return
    a, *rest = items
    for more in pairings(rest):
        yield ((a,),)+more
    for j, b in enumerate(rest):
        for more in pairings(rest[:j]+rest[j+1:]):
            yield ((a, b),)+more


def complementary_controls():
    # One signed NAE on three original bits, each complementary OR duplicated twice.
    partition = list(pairings(list(range(4))))
    signs = (1, 6, 1, 6)
    tested = 0
    large = 0
    weighted_checks = 0
    for idx, chosen in enumerate(product(partition, repeat=3)):
        scopes = [[] for _ in range(4)]
        n = 0
        price = []
        for groups in chosen:
            part = [i-(len(groups)-1) for i in range(len(groups)-1)]
            part.append(-sum(part))
            price.extend(part)
            for row in groups:
                for i in row:
                    scopes[i].append(n)
                n += 1
        distinct = {}
        for s, sig in zip(scopes, signs):
            s = tuple(s)
            if s in distinct:
                assert sig in (distinct[s], distinct[s] ^ 7)
            distinct[s] = sig
        reduced, sign = tuple(distinct), tuple(distinct.values())
        colors = square_colors(reduced, n)
        free = max(colors, key=len)
        _, _, words = cube(reduced, sign, free, n)
        assert 13*len(free) >= n
        large = max(large, len(free))
        for w in words:
            counts = [literal_count(w, sc, sg) for sc, sg in zip(scopes, signs)]
            assert all(v in (1, 2) for v in counts)
            mate = ((1 << n)-1) ^ w
            m = prod((0, 1, 4, 6)[v] for v in counts)
            other = prod((0, 1, 4, 6)[literal_count(mate, sc, sg)] for sc, sg in zip(scopes, signs))
            assert m*other == 4**4
            u = sum(p for i, p in enumerate(price) if (w >> i) & 1)
            v = sum(p for i, p in enumerate(price) if (mate >> i) & 1)
            assert u == -v and m*F(2)**u + other*F(2)**v >= 2*2**4
            weighted_checks += 1
        tested += 1
    return tested, large, weighted_checks


if __name__ == "__main__":
    print("simple hypergraphs, forest choices and valid signed cube words", dict(small_hypergraphs()))
    print("consistent words, relaxed optimum, radius denominators and exact rounding", pricing_control())
    print("duplicate corner pairs and price directions", dict(repeated_corner_hulls()))
    print("adjacent-facet consistent words, global price tests, UNSAT fair-support words",
          global_corner_examples())
    print("complementary NAE pairings, largest free color and matching checks", complementary_controls())
