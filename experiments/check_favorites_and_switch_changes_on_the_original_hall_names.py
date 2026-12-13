"""Check original Hall reports by local menus and raw permission bitsets.

This file grants the earlier ordinary mixed-payment refutation.
"""
from itertools import combinations, product
from collections import Counter
from functools import cache

P, Q, D, F = 510, 509, 508, 511
guards = (506, 502, 381)


def req(points):
    return sum(1 << (3 * x + y - 3) for x in points if x < 3 for y in points if y >= 3)


required = {sum(1 << x for x in s): req(s) for k in (4, 5, 6) for s in combinations(range(6), k)}
words = [{word for word, need in required.items() if need & g == need} for g in range(512)]
game = [0]
for g in range(1, 512):
    def forced_changes(w):
        return 1 + max(game[g ^ (1 << i)] for i in range(9) if required[w] >> i & 1)
    game.append(min(map(forced_changes, words[g]), default=0))

axes = range(6)
palette = tuple(product(axes, range(3)))
unpaid = (P, P, P, Q, P)
retained = tuple(p for p in product((P, Q), repeat=5) if p[:4] != (P,) * 4)


def menus():
    assert [game[x] for x in (F, P, Q, D, *guards)] == [5, 4, 4, 4, 4, 4, 4]
    for x, w in ((P, 54), (Q, 46)):
        tests = [u for u in range(512) if (u & x) == u and game[u] >= 4]
        assert len(tests) == 5 and set.intersection(*(words[g] for g in tests)) == {w}
        print('symbol, restrictions, common', x, tests, w)
    available = words[P] | words[Q]
    assert len(available) == 15 and sum(w.bit_count() == 4 for w in available) == 12
    for w in available:
        first = sum(1 << j for j in [i for i in range(6) if w >> i & 1][:4])
        assert required[first] & required[w] == required[first]
        assert all(required[first] & g == required[first] for g in (P, Q) if w in words[g])
        assert any(first not in words[g] for g in guards)
    options = [set.intersection(*(words[g] for g in (P, Q, D, *guards) if g != lost)) for lost in guards]
    assert options == [{39}, {46, 58}, {54, 60}]
    return options


def number(i, w):
    # Complete with the later rows and earlier columns in the two cliques.
    width = 1 if i == 6 else 3
    out = {a for a in range(19) if a // 3 > i} | {19 + b for b in range(19) if b // 3 < i}
    out.update(3 * i + j for j in range(width) if w >> j & 1)
    out.update(19 + 3 * i + j for j in range(width) if w >> (j + width) & 1)
    assert len(out) == 20
    return tuple(sorted(out))


@cache
def needed(names):
    assert len(set(names)) == 20 and all(0 <= i < 38 for i in names)
    bits = 0
    for u, v in combinations(names, 2):
        if u < 19 <= v:
            i, r = divmod(u, 3)
            j, c = divmod(v - 19, 3)
            assert i >= j
            if i == j:
                bits |= 1 << (9 * i + 3 * r + c)
    return bits


S = number(6, 3)
H = number(5, 57)
R = number(5, 46)


def pack(point):
    return sum(x << (9 * i) for i, x in enumerate(point))


def contains(point, name):
    return pack(point) & needed(name) == needed(name)


def charts():
    for positions in combinations(axes, 3):
        for guard in (None, *(c for c in palette if c[0] not in positions)):
            chart = []
            for choices in product((P, Q), repeat=3):
                face = [D] * 6
                for j, c in zip(positions, choices):
                    face[j] = c
                if guard is not None:
                    i, j = guard
                    face[i] = guards[j]
                chart.append(tuple(face))
            yield guard, tuple(chart)


def under(m):
    return all(x & y == x for x, y in zip(m, unpaid, strict=True))


def at(g, C):
    m, z, s = g[:5], g[5], g[6]
    if z == F:
        if not under(m):
            return 28, H
        return 26 + s + (m == unpaid), S if s else R
    if not under(m):
        return 26 + int(s or z == Q), C
    if s:
        return 26 + int(m == unpaid and z == P), C
    return 25 + int(m == unpaid), C


def changes(data):
    # A bitset per physical permission records which of the legal inputs
    # grants it. The intersection gives all possible predecessors at once.
    n = len(data)
    packed = [pack(point) for point in data]
    assert len(set(packed)) == n
    records = list(data.values())
    classes = Counter()
    bags = {}
    for j, p in enumerate(packed):
        level, name = records[j]
        assert p & needed(name) == needed(name)
        key = (level, name)
        bags[key] = bags.get(key, 0) | (1 << j)
    enabled = []
    for bit in range(55):
        a = 0
        for j, p in enumerate(packed):
            if p >> bit & 1:
                a |= 1 << j
        enabled.append(a)
    for j, p in enumerate(packed):
        k, w = records[j]
        prior = (1 << n) - 1
        v = p
        while v:
            e = v & -v
            prior &= enabled[e.bit_length() - 1]
            v -= e
        for (r, name), indexes in bags.items():
            q = (prior & indexes).bit_count()
            if q:
                assert k + int(name != w) <= r
                classes['comparable'] += q
                if name != w:
                    classes['changes'] += q
                    if p & needed(name) == needed(name):
                        classes['voluntary'] += q
    return classes


def compare(skip, C):
    tests = [chart for guard, chart in charts() if guard != skip]
    prefixes = [m for m in product((P, Q, D), repeat=5) if m[:4] != (P,) * 4]
    points = {m + (z,) for m, z in product(prefixes, (F, P, Q, D))}
    points.update(g for chart in tests for g in chart)
    data = {g + (s,): at(g + (s,), C) for g, s in product(points, (0, 1))}
    assert len(data) == 4640 and len(tests) == 190
    for g, (v, w) in data.items():
        floor = sum(game[m] for m in g[:6]) + g[-1]
        assert floor + (g[5] == F) <= v <= floor + 3
    for switch in (0, 1):
        for chart in tests:
            assert sum(data[g + (switch,)][0] >= 26 + switch for g in chart) >= 6
    for m in ((D,) * 5, unpaid[:4] + (D,)):
        assert data[m + (F, 1)] == (27, S) and data[m + (F, 0)] == (26, R)
    for a, b in combinations(range(5), 2):
        q = tuple(Q if c in (a, b) else D for c in range(5))
        assert data[q + (F, 1)] == (28, H)
        assert unpaid[a] != Q or unpaid[b] != Q
    for m, z in product(retained, (P, Q)):
        a, b, c, d = [data[m + t] for t in ((F, 1), (F, 0), (z, 1), (z, 0))]
        assert a == ((28, H) if m != unpaid else (28, S))
        assert b == ((28, H) if m != unpaid else (27, R))
        assert c == (27 - int(m == unpaid and z == Q), C)
        assert d == (26 + int(m != unpaid and z == Q), C)
        assert not contains(m + (z, 1), H) and not contains(m + (z, 0), S)
        for via in (b, c):
            assert a[0] - d[0] >= (a[1] != via[1]) + (via[1] != d[1])
    return changes(data)


def missing(options):
    chosen = Counter()
    total = Counter()
    for skip in palette:
        for w in sorted(options[skip[1]]):
            counts = compare(skip, number(skip[0], w))
            total.update(counts)
            if w == min(options[skip[1]]):
                chosen.update(counts)
    print("one reply per omitted guard", chosen)
    print("all ordinary constant replies", total)
    assert chosen == dict(comparable=2675718, changes=1028845, voluntary=85913)
    assert total == dict(comparable=4459146, changes=1715461, voluntary=144189)


def projections():
    # A possible unpaid set cannot contain all four readings on any old
    # pair of positions. Enumerate sets directly without selecting witnesses.
    result = []
    pairs = tuple(combinations(range(5), 2))
    pieces = [[1 << (2 * (v[i] == Q) + (v[j] == Q)) for i, j in pairs] for v in retained]

    def go(start, mask, maps):
        result.append(mask)
        for j in range(start, len(retained)):
            new = [a | b for a, b in zip(maps, pieces[j], strict=True)]
            if 15 not in new:
                go(j + 1, mask | 1 << j, new)
    go(0, 0, [0] * len(pairs))
    assert len(result) == len(set(result))
    print('unpaid prefix sets', Counter(mask.bit_count() for mask in result))
    return result


def extensions(t):
    return [(i, z) for i, v in enumerate(retained) for z in (P, Q)
            if all(x & y == x for x, y in zip(t, v + (z,), strict=True))]


def mixed():
    a = (D,) * 5 + (F, 1)
    assert sum(game[g] for g in a[:6]) + 1 == 26
    roles = Counter()
    flags = Counter()
    masks = projections()
    for guard, group in charts():
        charge = 0
        for t in group:
            I = extensions(t)
            if guard is not None:
                i, j = guard
                for v, z in I:
                    assert (retained[v] + (z,))[i] == (P if j < 2 else Q)
            if not I:
                charge += 1
            flags[sum(1 << v for v in {i for i, z in I})] += 1
            for (i, z), (j, w) in combinations(I, 2):
                if i == j:
                    continue
                r = tuple(x & y for x, y in zip(retained[i], retained[j])) + (F, 1)
                assert pack(a) & pack(r) == pack(a)
                assert pack(t + (1,)) & pack(r) == pack(t + (1,))
                assert not contains(retained[i] + (z, 1), H)
                assert not contains(retained[j] + (w, 1), H)
        assert charge <= 1
    print("distinct prefix sets", len(flags))
    for e, count in flags.items():
        if not e:
            roles["empty"] += count * len(masks)
            continue
        part = Counter((e & m).bit_count() for m in masks)
        size = e.bit_count()
        roles['unpaid'] += count * part[size]
        roles['paid'] += count * part[0]
        roles['mixed'] += count * (len(masks) - part[0] - part[size])
        roles['one paid prefix mixed'] += count * part[size - 1] * (size > 1)
    assert sum(roles[k] for k in ('empty', 'paid', 'unpaid', 'mixed')) == 1600 * len(masks)
    print("face classifications", roles)
    assert [
        roles[s] for s in (
            "paid",
            "unpaid",
            "mixed",
            "empty",
            "one paid prefix mixed")] == [
        32654856,
        818340,
        19791940,
        267664,
        4662260]
    # The possible classes are tested by their relation to H and S only.
    # Retain equality of the two physical reports whenever heights agree.

    def allowed(x, y):
        return x[0] + int(x[1] != y[1]) <= y[0]
    low = tuple(product((27, 28), range(4)))  # 0=H, 1=S, 2 and 3 ordinary
    high = [x for x in low if x[1] != 0]
    earlier = tuple(product(range(25, 29), range(4)))
    cases = 0
    for y, x in product(earlier, low):
        if x[0] != 28 or x[1] == 0 or (y[0] > 27 and y[1] != 0):
            continue
        for r in low:
            if not (allowed(r, x) and allowed(r, y)):
                continue
            for b, t in product(low, high):
                if not (allowed(b, r) and allowed(t, r)):
                    continue
                for j in high:
                    if allowed(j, y) and allowed(t, j):
                        cases += 1
                        assert b == t == j == r and t[0] == 27
    assert cases == 18
    print("mixed height projections", cases)


def controls():
    a = (D,) * 5 + (F, 1)
    v = unpaid[:4] + (Q,)
    b = unpaid[:4] + (D, F, 1)
    t = (P, P, P, D, D, 506)
    i, j = retained.index(unpaid), retained.index(v)
    assert set(extensions(t)) == {(i, P), (j, P)}
    assert projections_ok({unpaid})
    # Legal mixed comparison. Both enabled terminal reports and the
    # virtual one are switch reports. H is available only before the last puncture.
    for name in (S, R):
        points = {unpaid + (F, 1): (28, S), v + (F, 1): (28, H), b: (27, name),
                  unpaid + (P, 1): (28, S), v + (P, 1): (27, name), t + (1,): (27, name), a: (27, name)}
        changes(points)
        if name == R:
            points[a] = (26, S)
            changes(points)
            points[a] = (27, S)
            assert points[a][0] == points[b][0] and points[a][1] != points[b][1]
    # An unpaid or empty guarded face does not impose a guard exclusion.
    u = (P, P, P, 381, D, D)
    empty = (P, P, P, 506, D, D)
    assert not extensions(empty)
    assert set(extensions(u)) == {(v, z) for v in (i, j) for z in (P, Q)}
    assert projections_ok({unpaid, v})
    cases = {a: (27, S), b: (28, S), u + (1,): (27, R), empty + (1,): (27, R)}
    cases.update({p + (z, 1): (28, S) for p in (unpaid, v) for z in (F, P, Q)})
    changes(cases)
    # Replacing S virtually on the fourth axis by that guard's own
    # color can give an illegal actual answer. Guard waiver is essential.
    assert not contains(u + (1,), number(3, 54))
    assert not contains(empty + (1,), number(3, 39))
    print("mixed, weakened floor, unpaid and empty checks passed")


def projections_ok(vs):
    return all(len({(v[i], v[j]) for v in vs}) < 4 for i, j in combinations(range(5), 2))


def guard_choices():
    children = [g for g in range(512) if game[g] == 4 and g.bit_count() ==
                7 and g != D and any(g & b == g for b in (P, Q))]
    assert children == [381, 446, 493, 502, 505, 506]
    tops = {g: next(b for b in (P, Q) if g & b == g) for g in children}
    legal = words[P] | words[Q]
    assert all(legal & words[a] & words[b] for a, b in combinations(children, 2))
    covers = []
    for a, b, c in combinations(children, 3):
        if not legal & words[a] & words[b] & words[c]:
            covers.append(tuple(sorted((a, b, c), key=lambda g: (-tops[g], -g))))
    # Order by P before Q within each covering triple.
    assert set(covers) == {(506, 502, 381), (506, 446, 493), (502, 505, 381), (446, 505, 493)}
    print('all local covering triples', covers)
    # Use a P/Q swap only if the retained terminal set and the
    # partition into the two endings of each prefix are preserved.
    terminal = {p + (bit,) for p in retained for bit in (P, Q)}
    testable = set()
    for i in axes:
        def change(v):
            return v[:i] + (v[i] ^ 3,) + v[i + 1:]
        dual = {change(v) for v in terminal} == terminal
        assert dual == (i >= 4)
        if dual:
            for p in retained:
                assert change(p + (P,))[:5] == change(p + (Q,))[:5]
        for t in covers:
            if sum(tops[x] == P for x in t) == 2 or dual:
                testable.update((i, x) for x in t)
    assert len(testable) == 32 and all((i, 505) not in testable for i in range(4))


if __name__ == "__main__":
    options = menus()
    controls()
    mixed()
    guard_choices()
    missing(options)
