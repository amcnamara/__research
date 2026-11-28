"""Exact slot matching, native losses, and the two-layer coefficient obstruction."""

from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import sqrt
from random import Random

from learning_pfaffian_signs_on_actual_matchings import mul8
from optimizing_parity_joins_on_nonplanar_comparisons import Group, pfaffian, power


def score_row(word, sites, gauge):
    local = sum(((word >> v) & 1) << i for i, v in enumerate(sites)) ^ gauge
    return int(local in (0, 7))


def cost(word, fields, linear):
    return sum(g[((word ^ signs) & sites).bit_count()] for sites, signs, g in fields) + sum(
        c for i, c in enumerate(linear) if (word >> i) & 1)


def split(fields):
    neighbors = [set() for _ in fields]
    for i, (s, u, _) in enumerate(fields):
        for j in range(i):
            t, v, _ = fields[j]
            overlap = s & t
            different = (u ^ v) & overlap
            if overlap and (overlap not in (s, t) or different not in (0, overlap)):
                neighbors[i].add(j)
                neighbors[j].add(i)
    color = {}
    for root in range(len(fields)):
        if root in color:
            continue
        color[root] = 0
        todo = [root]
        while todo:
            i = todo.pop()
            for j in neighbors[i]:
                if j in color:
                    if color[j] == color[i]:
                        return None
                else:
                    color[j] = 1-color[i]
                    todo.append(j)
    return [[f for i, f in enumerate(fields) if color[i] == k] for k in (0, 1)]


def slot_matching(layers, linear):
    """Exact tiny matching oracle; permutable slots at a node use one counter."""
    n = len(linear)
    full = (1 << n)-1
    caps, incidences, arcs, offset = [], [[] for _ in range(n)], [], 0
    for fields in layers:
        by_scope = {}
        for scope, signs, profile in fields:
            by_scope.setdefault(scope, []).append((signs & scope, profile))
        by_scope.setdefault(full, [])
        keys = sorted(by_scope, key=lambda s: -s.bit_count())
        signs, nodes = {}, {}
        for s in keys:
            parent = min((t for t in nodes if t & s == s), key=int.bit_count, default=None)
            # An artificial root has no gauge. Infer at each maximal listed set.
            containing = [t for t in signs if t & s == s]
            gauge = signs[min(containing, key=int.bit_count)] & s if containing else None
            profile = [0]*(s.bit_count()+1)
            for candidate, table in by_scope[s]:
                if gauge is None:
                    gauge = candidate
                assert candidate ^ gauge in (0, s)
                for j, value in enumerate(table if candidate == gauge else table[::-1]):
                    profile[j] += value
            if gauge is not None:
                signs[s] = gauge
            u = nodes[s] = len(caps)
            caps.append(s.bit_count())
            offset += profile[0]
            for j in range(s.bit_count()):
                arcs.append((u, 1, nodes[parent] if parent is not None else -1, 0,
                             profile[j+1]-profile[j], -1))
        for i in range(n):
            s = min((t for t in nodes if (t >> i) & 1), key=int.bit_count)
            incidences[i].append((nodes[s], (signs.get(s, 0) >> i) & 1))
    decisions = [(*ends[0], *ends[1], linear[i], i) for i, ends in enumerate(incidences)]
    # Children first; each slot in a node is mandatory. Exterior slots are free.
    decisions += sorted(arcs, key=lambda a: -a[0])
    remaining = [[0]*len(caps) for _ in range(len(decisions)+1)]
    for j in reversed(range(len(decisions))):
        remaining[j] = remaining[j+1][:]
        for u in (decisions[j][0], decisions[j][2]):
            if u >= 0:
                remaining[j][u] += 1

    @lru_cache(None)
    def best(j, needs):
        if any(x < 0 or x > r for x, r in zip(needs, remaining[j])):
            return float('inf'), 0
        if j == len(decisions):
            return 0, 0
        u, a, v, b, price, original = decisions[j]
        choices = []
        for label in (0, 1):
            rest = list(needs)
            # Same literals: paired tokens take both slots or match each other.
            # Opposite literals: one token takes exactly one slot.
            rest[u] -= label ^ a
            if v >= 0:
                rest[v] -= label ^ b
            value, suffix = best(j+1, tuple(rest))
            choices.append((value+label*price, suffix | (label << original if original >= 0 else 0)))
        return min(choices)

    answer, word = best(0, tuple(caps))
    return offset+answer, word


def peel(rows):
    counts = {}
    for scope, gauge in rows:
        counts.setdefault(scope, Counter())[min(gauge, gauge ^ 7)] += 1
    fields, base = [], 0
    for sites, classes in counts.items():
        low = min(classes[u] for u in range(4))
        base += low
        classes = {u: classes[u]-low for u in range(4) if classes[u] > low}
        while len(classes) >= 2:
            a, b, *_ = sorted(classes)
            mass = min(classes[a], classes[b])
            i, j = next((i, j) for i, j in combinations(range(3), 2)
                        if ((a ^ b) >> i ^ (a ^ b) >> j) & 1 == 0)
            mask = (1 << sites[i]) | (1 << sites[j])
            gauge = (((a >> i) & 1) << sites[i]) | (((a >> j) & 1) << sites[j])
            fields.append((mask, gauge, [mass, 0, mass]))
            for u in (a, b):
                classes[u] -= mass
                if classes[u] == 0:
                    del classes[u]
        for u, mass in classes.items():
            fields.append((sum(1 << i for i in sites),
                           sum(((u >> j) & 1) << i for j, i in enumerate(sites)),
                           [mass, 0, 0, mass]))
    return base, fields


def native_fixture(rng):
    # K_3,3 edge site (u,v) has color u+v mod 3.
    stars = [[3*u+v for v in range(3)] for u in range(3)]
    stars += [[3*u+v for u in range(3)] for v in range(3)]
    stars = [tuple(sorted(s)) for s in stars]
    checked = 0
    for _ in range(5):
        switches = rng.randrange(512)
        rows = []
        for sites in stars:
            twist = sum(((switches >> i) & 1) << j for j, i in enumerate(sites))
            free = next(j for j, i in enumerate(sites) if (i//3+i%3) % 3 == 2)
            rows += [(sites, twist)]*9+[(sites, twist ^ (1 << free))]
        base, fields = peel(rows)
        layers = split(fields)
        assert layers is not None
        for w in range(512):
            assert sum(score_row(w, s, u) for s, u in rows) == base+cost(w, fields, [0]*9)
        # SDP with off-diagonal literal pair moment -7/16.
        assert 8*(1-3*7/16)/4+(1-7/16)/2 == -11/32
        value, word = slot_matching(layers, [0]*9)
        assert base+value == 0 == sum(score_row(word, s, u) for s, u in rows)
        checked += 512
    return checked


def profile(rng, size):
    result = [rng.randrange(-3, 4)]
    for d in sorted(rng.randrange(-4, 5) for _ in range(size)):
        result.append(result[-1]+d)
    return result


def random_fields(rng):
    checked = 0
    for n in range(3, 7):
        full = (1 << n)-1
        for _ in range(12):
            layers = []
            for __ in range(2):
                perm = rng.sample(range(n), n)
                sets = [full, full ^ (1 << perm[0]), (1 << perm[1]) | (1 << perm[2])]
                gauge = rng.randrange(1 << n)
                layer = []
                for s in set(sets):
                    table = profile(rng, s.bit_count())
                    u = gauge & s
                    if rng.randrange(2):
                        u ^= s
                        table.reverse()
                    layer.append((s, u, table))
                layers.append(layer)
            linear = [rng.randrange(-5, 6) for _ in range(n)]
            value, word = slot_matching(layers, linear)
            scores = [cost(w, layers[0]+layers[1], linear) for w in range(1 << n)]
            assert scores[word] == value == min(scores)
            checked += len(scores)
    return checked


def three_layers():
    total = 0
    for selected in range(1, 16):
        scopes = [u for u in range(4) if selected >> u & 1]
        m = len(scopes)
        old = min(sum(score_row(w, (0, 1, 2), u) for u in scopes) for w in range(8))
        paths = [[3*j+i for j in range(m)] for i in range(3)]
        for parity in range(2):
            matching = [(p[j], p[j+1]) for p in paths for j in range(parity, m-1, 2)]
            assert 2*len(matching) == len({v for edge in matching for v in edge})
        best = 7*m
        for w in range(1 << (3*m)):
            a = sum(score_row(w, (3*j, 3*j+1, 3*j+2), u) for j, u in enumerate(scopes))
            b = sum(((w >> i) ^ (w >> j)) & 1 for p in paths for i, j in zip(p, p[1:]))
            majority = sum((sum(w >> i & 1 for i in p) > len(p)//2) << h
                           for h, p in enumerate(paths))
            assert sum(score_row(majority, (0, 1, 2), u) for u in scopes) <= a+m*b
            best = min(best, a+b)
            total += 1
        assert best <= old <= m*best
    for local in range(8):
        assert score_row(local, (0, 1, 2), 2)+score_row(local, (0, 1, 2), 6) == (
            (local ^ (local >> 1)) & 1)
    return total


def sparse_graph(rng):
    n = 600
    target = 820
    neighbors = [set() for _ in range(n)]
    edges = {}
    for _ in range(50000):
        s = rng.sample(range(n), 3)
        def separate(i, j):
            if j in neighbors[i] or neighbors[i] & neighbors[j]:
                return False
            return all(not neighbors[k] & neighbors[j] for k in neighbors[i])
        if all(separate(i, j) for i, j in combinations(s, 2)):
            gauge = rng.randrange(8)
            for a, b in combinations(range(3), 2):
                i, j = sorted((s[a], s[b]))
                neighbors[i].add(j)
                neighbors[j].add(i)
                edges[i, j] = -1 if ((gauge >> a) ^ (gauge >> b)) & 1 else 1
            if len(edges) == 3*target:
                break
    assert len(edges) == target*3 and len(edges) > 29*n/8
    assert all(len(neighbors[i] & neighbors[j]) <= 1 for i, j in combinations(range(n), 2))
    return n, edges


def coefficient_check(rng):
    n, edges = sparse_graph(rng)
    trials = 0
    for _ in range(6):
        layers = []
        for __ in range(2):
            order = rng.sample(range(n), n)
            signs = [rng.choice((-1, 1)) for j in range(n)]
            clusters = {size: [0]*n for size in (3, 9, 27)}
            for j, i in enumerate(order):
                for size in clusters:
                    clusters[size][i] = j//size
            layers.append((signs, clusters))
        error = 0
        bad = [0]*n
        norms2 = [0]*n
        for i, j in combinations(range(n), 2):
            predicted = 0
            for signs, clusters in layers:
                for size, labels in clusters.items():
                    if labels[i] == labels[j]:
                        predicted += signs[i]*signs[j]*(3 if size == 3 else 1)
            scaled_residual = edges.get((i, j), 0)*4-predicted
            error += abs(scaled_residual)
            for v in (i, j):
                norms2[v] += scaled_residual**2
                bad[v] += 3*abs(scaled_residual) >= 4
        assert error/4 >= len(edges)-29*n/8
        degrees = Counter(i for pair in edges for i in pair)
        d = max(degrees.values())
        u = {i for i in range(n) if bad[i] <= d}
        assert sum(i in u and j in u for i, j in edges) <= 29*len(u)/8+sum(bad[i] for i in u)
        assert len(edges)-29*n/8 <= sqrt(d)*sum(sqrt(v) for v in bad)
        assert sum(sqrt(v) for v in bad) <= 3*sum(sqrt(v) for v in norms2)/4
        trials += 1
    assert all(1+sqrt(4*s-3)/2-s/4 <= 29/16 for s in range(1, n+1))
    return len(edges)//3, trials


def oscillation_controls(rng):
    comparisons = 0
    for n in range(2, 8):
        for _ in range(6):
            e = {(i, j): rng.randrange(-8, 9) for i, j in combinations(range(n), 2)}
            grams = {i: sum(v*v for edge, v in e.items() if i in edge) for i in range(n)}
            words = [[1-2*((w >> i) & 1) for i in range(n)] for w in range(1 << n)]
            quadratic = [2*sum(v*x[i]*x[j] for (i, j), v in e.items()) for x in words]
            best_bilinear = max(sum(abs(sum(e.get(tuple(sorted((i, j))), 0)*x[j]
                                           for j in range(n))) for i in range(n)) for x in words)
            assert sum(sqrt(t) for t in grams.values())/sqrt(3) <= best_bilinear + 1e-12
            assert best_bilinear <= max(quadratic)-min(quadratic)
            linear = [rng.randrange(-15, 16) for _ in range(n)]
            values = [v+sum(a*b for a, b in zip(linear, x)) for x, v in zip(words, quadratic)]
            assert max(values)-min(values) >= max(quadratic)-min(quadratic)
            comparisons += len(words)
    return comparisons


def marked_matching(rng):
    # Three data decisions, two singleton-root count profiles, with both types
    # of token. Edges carry (cost, first count, second count).
    n = 3
    flips = [(0, 1), (0, 0), (1, 1)]
    steps = [[0, 2, 4], [1, 2, 3]]
    slots = [list(range(3)), list(range(3, 6))]
    edges, next_free = [], 6
    def add(u, v, price, i=None, label=0):
        t = int(i in (0, 1) and label == 1)
        h = int(i in (1, 2) and label == int(i == 1))
        edges.append((u, v, (price, t, h)))
    for i, (a, b) in enumerate(flips):
        token = next_free
        next_free += 1
        if a == b:
            other = next_free
            next_free += 1
            add(token, other, 0, i, a)
            for j in range(n):
                add(token, slots[0][j], steps[0][j], i, 1-a)
                add(other, slots[1][j], steps[1][j])
        else:
            for side in (0, 1):
                for j in range(n):
                    add(token, slots[side][j], steps[side][j], i, 1-flips[i][side])
    optional = slots[0]+slots[1]
    if next_free % 2:
        optional.append(next_free)
        next_free += 1
    for u, v in combinations(optional, 2):
        add(u, v, 0)
    direct = {}
    for word in range(1 << n):
        counts = [sum(((word >> i) & 1) ^ flips[i][side] for i in range(n)) for side in (0, 1)]
        key = ((word & 3).bit_count(), ((word ^ 4) & 6).bit_count())
        direct[key] = min(direct.get(key, 99), sum(sum(s[:k]) for s, k in zip(steps, counts)))
    seen = set()
    mats = Group(0)
    for _ in range(4):
        activities = [rng.randrange(1, 256) for _ in edges]
        adjacency = [[] for _ in range(next_free)]
        for (u, v, d), weight in zip(edges, activities):
            adjacency[u].append((v, d, weight))
            adjacency[v].append((u, d, weight))
        @lru_cache(None)
        def polynomial(mask):
            if not mask:
                return {(0, 0, 0): 1}
            u = (mask & -mask).bit_length()-1
            terms = {}
            for v, deg, weight in adjacency[u]:
                if mask >> v & 1:
                    for tail, coeff in polynomial(mask ^ (1 << u) ^ (1 << v)).items():
                        key = tuple(a+b for a, b in zip(deg, tail))
                        terms[key] = terms.get(key, 0) ^ mul8(coeff, weight)
            return {key: val for key, val in terms.items() if val}
        coeffs = polynomial((1 << next_free)-1)
        seen.update(coeffs)
        for _ in range(3):
            point = [rng.randrange(1, 256) for j in range(3)]
            def monomial(d):
                return mul8(power(point[0], d[0]), mul8(power(point[1], d[1]), power(point[2], d[2])))
            mat = [[mats.zero]*next_free for j in range(next_free)]
            for (u, v, d), a in zip(edges, activities):
                mat[u][v] = mat[v][u] = (mul8(a, monomial(d)),)
            val = 0
            for d, coeff in coeffs.items():
                val ^= mul8(coeff, monomial(d))
            assert pfaffian(mats, mat) == (val,)
    decoded = {}
    for value, a, b in seen:
        decoded[a, b] = min(decoded.get((a, b), 99), value)
    assert decoded == direct
    return len(direct), len(seen)


if __name__ == '__main__':
    random = Random(930711)
    print('signed nested matching:', random_fields(random), 'direct Boolean costs')
    print('K3,3 packet recovery:', native_fixture(random), 'native words')
    print('three-layer compiler:', three_layers(), 'cloned words and majority repairs')
    print('C4-free obstruction (rows, full hidden models):', coefficient_check(random))
    print('actual quadratic oscillation:', oscillation_controls(random), 'full-sign evaluations')
    print('marked Pfaffian (count slices, joint coefficients):', marked_matching(random))
