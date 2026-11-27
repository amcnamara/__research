"""Exact rational controls for splitting planar pairs and strong apex fields."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import prod


def pair_edges(clause):
    return tuple(combinations(clause, 2))


def cut(word, edge):
    u, v = edge
    return (word >> u ^ word >> v) & 1


def weight(rows, word):
    return prod(value ** cut(word, edge) for edge, value in rows)


def test_identities(a, b):
    z0 = sum(v * v for v in a)
    z1 = sum(v * v for v in b)
    w = [p * h for p, h in zip(a, b)]
    z = sum(w)
    moment = sum((v / z) ** 2 / (u * u / z0) for u, v in zip(a, w))
    assert moment == z0 * z1 / z ** 2
    for u, v, target in zip(a, b, w):
        p, q = u * u / z0, v * v / z1
        mix = (p + q) / 2
        acc_square = p * q / mix ** 2
        assert 0 < acc_square <= 1
        assert mix ** 2 * acc_square == target ** 2 / (z0 * z1)
    return moment


def test_grid():
    whole = [(i, i + 1) for i in (0, 1, 3, 4)] + [(i, i + 3) for i in range(3)]
    diagonals = [(0, 4), (1, 5)]
    n = 6
    for U in (2, 5, 23):
        p, h = [], []
        for word in range(1 << n):
            k = sum(cut(word, e) for e in whole)
            d = sum(cut(word, e) for e in diagonals)
            assert d <= 2 * k
            p.append(F(U) ** (d - 3 * k))
            h.append(F(U) ** word.bit_count())
        moment = test_identities(p, h)
        bound = 2 * (1 + F(1, U * U)) ** (n + len(whole))
        assert moment <= bound
    return 3


def test_forest_padding():
    edges = pair_edges((0, 1, 2))
    mu = F(31)
    probe = [F(5), F(28, 13) * 2]
    word_count = 1 << 3
    p = [mu ** sum(cut(x, e) for e in edges) for x in range(word_count)]
    h = [mu ** x.bit_count() for x in range(word_count)]
    tested = 0
    for size in (0, 1, 2):
        for forest in combinations(edges, size):
            path = forest
            for e in edges:
                if len(path) < 2 and e not in path:
                    path += (e,)
            mid = next(iter(set(path[0]) & set(path[1])))
            leaves = set(range(3)) - {mid}
            first = [1 << v for v in leaves]
            second = [7, 7 ^ (1 << mid)]
            assert sum(sum(cut(x, e) for e in edges) for x in first) == 4
            assert sum(x.bit_count() for x in second) == 5
            assert all(sum(cut(x, e) for x in first) == sum(cut(x, e) for x in second) == 1
                       for e in forest)
            for activities in product((F(1, 311), F(1, 7), F(1), F(31), F(311)), repeat=size):
                moved = [weight(zip(forest, activities), x) for x in range(word_count)]
                a = [p[x] / moved[x] for x in range(word_count)]
                b = [h[x] * moved[x] for x in range(word_count)]
                z = sum(u * v for u, v in zip(a, b))
                z0 = sum(u ** 2 for u in a)
                z1 = sum(v ** 2 for v in b)
                assert z0 * z1 >= mu ** 9
                assert z <= 8 * mu ** 4
                test_identities(a, b)
                # Prepend a nontrivial source triangle and its guard-probe.
                old_a = p
                old_b = [h[x] * probe[x & 1] for x in range(word_count)]
                dummy = 3  # Two old data vertices opposite the apex.
                old_z0 = sum(x ** 2 for x in old_a)
                old_z1 = sum(x ** 2 for x in old_b)
                old_z = sum(u * v for u, v in zip(old_a, old_b))
                assert old_z0 * old_z1 >= (mu ** 5 * probe[1]) ** 2
                assert old_z <= 5 * 8 * mu ** 4
                assert old_z0 * old_z1 * z0 * z1 >= (old_a[dummy] * old_b[dummy]) ** 2 * mu ** 9
                tested += 1
    return tested


def test_transfer():
    edges = pair_edges((0, 1, 2))
    p = [F(11) ** sum(cut(x, e) for e in edges) for x in range(8)]
    h = [F(7) ** x.bit_count() for x in range(8)]
    previous = None
    data = []
    for t in (F(1, 32), F(1, 8), F(1, 2), F(1), F(2), F(4), F(32)):
        chi = [cut(x, edges[0]) for x in range(8)]
        a = [u / t ** g for u, g in zip(p, chi)]
        b = [v * t ** g for v, g in zip(h, chi)]
        grad = (sum(v ** 2 * g for v, g in zip(b, chi)) / sum(v ** 2 for v in b)
                - sum(u ** 2 * g for u, g in zip(a, chi)) / sum(u ** 2 for u in a))
        if previous is not None:
            assert grad >= previous
        previous = grad
        data.append((grad, sum(u ** 2 for u in a) * sum(v ** 2 for v in b)))
    assert data[0][0] < 0 < data[-1][0]
    assert min(z for _, z in data) < data[3][1]
    return len(data)


def test_guard_influence():
    """Exact influence for the integrated physical probe on true L=3 bundles."""
    core = ((2, 3, 4), (2, 4, 5), (2, 5, 3), (0, 1, 3))
    n = 18
    copies = (n + 8) * 27
    up, down = 14 ** copies, 13 ** copies
    counts = []
    for yes, base in ((True, core), (False, core + ((0, 2, 3),))):
        # The six guard-complement petals have independent private bit pairs.
        # Sum the actual shared core bits, then convolve the four local
        # configurations at each petal.
        m = len(base) + 6
        census = Counter()
        for x in product((0, 1), repeat=6):
            occupied = [sum(x[v] for v in e) for e in base]
            planar = sum(k * (3 - k) for k in occupied)
            fields = sum(3 - k for k in occupied)
            local = Counter({(planar, fields): 1})
            for _ in range(6):
                following = Counter()
                for s, t in product((0, 1), repeat=2):
                    k = x[1] + s + t
                    for (a, b), mult in local.items():
                        following[a + k * (3 - k), b + 3 - k] += mult
                local = following
            for (a, b), mult in local.items():
                census[x[0], a, b] += mult
        assert sum(census.values()) == 2 ** n
        optima = [sum(v for (guard, a, b), v in census.items()
                      if guard == sector and a + b == 4 * m) for sector in (0, 1)]
        assert optima == ([1, 64] if yes else [1, 0])
        pa = [up ** a * down ** (2 * m - a) for a in range(2 * m + 1)]
        hb = [up ** b * down ** (3 * m - b) for b in range(3 * m + 1)]
        z0 = 0
        z1 = [0, 0]
        raw = [0, 0]
        for (t, a, b), mult in census.items():
            # 13 times the respective compensated probe factors.
            field = (65 if t else 56) * hb[b]
            z0 += mult * pa[a] ** 2
            z1[t] += mult * field ** 2
            raw[t] += mult * pa[a] * field
        z = sum(raw)
        q1 = sum(z1)
        dt = sum(0 in row for row in base)
        # The product-field guard probability in an independently enumerated sum.
        assert z1[1] * (65 ** 2 * down ** (2 * dt) + 56 ** 2 * up ** (2 * dt)) == (
            q1 * 65 ** 2 * down ** (2 * dt))
        probe_tenths = [5, 2]
        mean10_num = sum(v * g for v, g in zip(raw, probe_tenths))
        if yes:
            assert 100 * mean10_num < 215 * z
        else:
            assert 100 * mean10_num > 490 * z and dt < m
        # Variance numerator, with denominator 100 z^4, obtained after planar
        # proposal weighting. The two separated terms are nonnegative.
        pieces = [z0 * v * (g * z - mean10_num) ** 2 for v, g in zip(z1, probe_tenths)]
        squared_z = z * z
        dominant = pieces[0 if yes else 1]
        # Conservative explicit constant for the proved asymptotic lower bound.
        power = 2 * (m if yes else m - dt)
        assert dominant * 100 * 4 ** n * down ** power >= squared_z ** 2 * up ** power
        assert dominant <= sum(pieces)
        counts.append(tuple(optima))
    return counts


if __name__ == '__main__':
    print(test_grid(), 'frustrated grid strengths with exact moment and overlap bounds')
    print(test_forest_padding(), 'forest/transfer choices checked on padding and joined core')
    print(test_transfer(), 'transfer settings with monotone exact gradients and improved overlap')

    print(test_guard_influence(), 'amplified optimum sectors, with exponential integrated-probe variance in each instance')
