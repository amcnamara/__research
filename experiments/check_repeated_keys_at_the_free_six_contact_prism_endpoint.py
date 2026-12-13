"""Count the two endpoint sectors directly, then audit the contact interval by two-row mixtures."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import permutations, product
from math import isqrt

import networkx as nx

from check_vacancy_ratios_at_four_prism_orbits import paths
from six_contacts_with_an_untouched_closed_prism_endpoint import Untouched, Unit, compare, ratio
from vacancy_intervals_with_an_untouched_prism_endpoint import XC, YC, SCALE, R, spread, WIDTH


def extremal(h, cap, i0, j0, z):
    """All rational two-row upper checks and one close witness in the relaxation."""
    forced = ((F(0), F(0)),) if h == 5 else ()
    k = spread(h)
    assert R**h * F(SCALE + 8, SCALE - 8)**2 <= k
    rows = []
    for (p, q), (l, u) in product(XC, YC + forced):
        a, b = 1 + q * l, 1 + p * u
        rows.append((q / a, p / b, a / b))
    assert max(x - y for x, y, _ in rows) <= cap
    count = 0
    for i, (x, y, s) in enumerate(rows):
        for j, (u, v, t) in enumerate(rows):
            if x <= u or y <= v:
                continue
            zeta = k * s / t
            d = x - u
            e = y - v
            if (i, j) == (i0, j0):
                near = u - v + d * zeta * z / (1 + zeta * z) - e * z / (1 + z)
                assert cap - F(1, 10**8) < near <= cap
            c = cap - u + v
            b = c * (1 + zeta) - d * zeta + e
            a = zeta * (cap - x + y)
            assert min(c, a) >= 0 and (b >= 0 or b * b <= 4 * a * c)
            count += 1

    print(h, "corners, interior cases, witness row indices, upper", len(rows), count, (i0, j0), cap)


def pricing(model, ports, weights, masks):
    contacts = model.contacts
    v, w = sorted(ports, key=lambda v: v in contacts)

    def Z(gone):
        return sum(s.isdisjoint(gone) for s in masks)
    unit = Unit(model.ratios.adj)
    end = frozenset((w,))
    M2 = Z(end) * Z(contacts | end)
    data = {}
    for f in weights:
        D = f | end
        l, u = unit.removed(end, D - end)
        p, q = unit.removed(D, contacts - D)
        assert l <= F(Z(D), Z(end)) <= u
        assert p <= F(Z(contacts | end), Z(D)) <= q
        a = isqrt((l * SCALE**2) // q)
        b = isqrt((u * SCALE**2) // p)
        x, y = F(a, SCALE), F(b + int(b * b * p < u * SCALE**2), SCALE)
        assert x * x <= F(Z(D)**2, M2) <= y * y
        data[f] = l, u, x, y

    exact = all(l == u for l, u, x, y in data.values())
    cost = []
    for high in (False, True):
        records = []
        for f, n in weights.items():
            l, u, x, y = data[f]
            if exact:
                x, y = l, u
            A = Z(f | {v, w})
            B = Z(f | {w}) - A
            C = Z(f | {v}) - A
            assert A + B + C == Z(f)
            p, q = unit.probe(v, f | end, 'free')
            a, b = unit.probe(w, f | {v}, 'other')
            assert p <= F(A, A + B) <= q and a <= F(C, A) <= b
            assert (b == 0) == (w in f)
            r, s = (q, a) if high else (p, b)
            records.append((r, 1 + r * s, n * x, n * y))
        # Keep every path key separately to challenge the mask compression.
        expanded = [(a, b, l / n, u / n)
                    for (a, b, l, u), n in zip(records, weights.values()) for _ in range(n)]

        def evaluate(bits):
            ws = [row[2 + j] for row, j in zip(expanded, bits)]
            return sum(w * r[0] for w, r in zip(ws, expanded)) / sum(w * r[1]
                                                                     for w, r in zip(ws, expanded))
        best = (max if high else min)(map(evaluate, product(range(2), repeat=len(expanded))))
        assert best == ratio(records, high)
        cost.append(best)
    assert tuple(cost) == compare(unit, contacts, ports, weights)
    return tuple(cost)


def covers(triples):
    """Algorithm X after eliminating disjoint 3 by 3 left and right names."""
    at = {}
    atom = []
    for i, (x, y, color) in enumerate(triples):
        assert (x, y) == (i // 3, 3 * (i // 9) + i % 3)
    for b in range(len(triples) // 9):
        for order in permutations(range(3)):
            edges = [9 * b + 3 * i + order[i] for i in range(3)]
            labels = [triples[i][2] for i in edges]
            if len(set(labels)) != 3:
                continue
            for v in [(0, b)] + [(1, x) for x in labels]:
                at[v] = at.get(v, 0) | (1 << len(atom))
            atom.append(sum(1 << i for i in edges))
    assert len(at) == 4 * (len(triples) // 9)
    names = tuple(at.values())
    bits = [0] * len(atom)
    clashes = [0] * len(atom)
    for j, mask in enumerate(names):
        w = mask
        while w:
            z = w & -w
            k = z.bit_length() - 1
            bits[k] |= 1 << j
            clashes[k] |= mask
            w -= z

    def walk(owed, available, selected):
        if not owed:
            yield sum(atom[k] for k in range(len(atom)) if selected >> k & 1)
            return
        v = owed
        best = 99
        while v:
            c = v & -v
            allow = names[c.bit_length() - 1] & available
            t = allow.bit_count()
            if not t:
                return
            if t < best:
                best = t
                values = allow
                if t == 1:
                    break
            v -= c
        while values:
            b = values & -values
            i = b.bit_length() - 1
            yield from walk(owed ^ bits[i], available & ~clashes[i], selected | b)
            values -= b
    yield from walk((1 << len(names)) - 1, (1 << len(bits)) - 1, 0)


def test(ids):
    g = nx.cycle_graph(8)
    h = paths(g, ids)
    j = 9 * (h.n + 24)
    touch = sum(ids, ())
    rows = defaultdict(Counter)
    for word in covers(h.triples):
        selected = [t for i, t in enumerate(h.triples) if word >> i & 1]
        assert len(selected) == 288
        assert all(set(column) == set(range(288)) for column in zip(*selected))

        def active(i):
            return (word >> (9 * (h.n + i) + 2)) & 1
        i = active(25) + 2 * active(26)
        assert i < 3 and word >> j & 1 == (i == 0) and word >> (j + 1) & 1 == (i != 0)
        p = tuple(i for i in range(len(touch)) if active(4 + 3 * i))
        rows[p][i] += 1

    assert len(touch) == 7 and len(h.triples) == 864
    legal = [frozenset(i for i in g if x >> i & 1) for x in range(256)
             if not any((x >> a) & (x >> b) & 1 for a, b in g.edges)]
    keys = [()] + [p + tuple(range(i, 7)) for p in ((0, 1), (2, 3)) for i in range(4, 8)]
    assert set(keys) == set(rows)
    blocked = [frozenset(touch[i] for i in key) for key in keys]
    assert len(set(blocked)) == 7
    for key, ban in zip(keys, blocked):
        tooth = Counter(int(0 in z) + 2 * int(1 in z) for z in legal if z.isdisjoint(ban))
        assert rows[key] == tooth
    totals = tuple(sum(v[i] for v in rows.values()) for i in range(3))
    assert totals == ((90, 50, 28) if touch[0] == 1 else (66, 52, 50))
    T = F(totals[0], sum(totals))
    dropped = [rows[key] for key in dict(zip(blocked, keys)).values()]
    wrong = F(sum(x[0] for x in dropped), sum(sum(x.values()) for x in dropped))
    assert T != wrong
    ids = {v: k for k, v in enumerate(dict.fromkeys((*touch, *g)))}

    def remap(z):
        return frozenset(ids[v] for v in z)
    weights = Counter(map(remap, blocked))
    masks = list(map(remap, legal))
    for sign in range(2):
        m = Untouched(h.triples, j + sign)
        assert m.ratios.adj == {ids[v]: set(remap(g[v])) for v in g}
        assert m.ports == (ids[0], ids[1]) and m.contacts == remap(touch) and m.keys == weights
        for order in (m.ports, m.ports[::-1]):
            l, u = pricing(m, order, weights, masks)
            assert l <= T <= u and u - l <= WIDTH
            if order == m.ports:
                assert (l, u) == m.absence
                assert m.interval == ((1 - u, 1 - l) if sign else (l, u))
    print("totals, vacancy, deduplicated, double vacancy", totals, T, wrong, F(T, 1 + T))


if __name__ == '__main__':
    for ids in [((1, 2), (3, 4), (5, 6, 6)), ((2, 3), (4, 5), (6, 7, 7))]:
        test(ids)
    extremal(5, F(49910891, 10**8), 65, 37, F(2746, 37843))
    extremal(6, F(49712663, 10**8), 63, 36, F(3349, 62585))
    assert F(49910891, 2 * 10**8) + F(2, 1 << 24) < F(249555, 10**6)
