"""Hostile checks on named prime rows and exact transfer constants."""

from collections import Counter
from fractions import Fraction as F
from itertools import pairwise, product

from joint_cover_on_reindexed_demand_checks import basis, representatives
from linear_support_by_two_recovered_evaluation_spaces import Layer, certify, dot, units


def stats(q, gen, m):
    h = basis(q, gen, 3 * m)
    profiles = Counter(
        tuple(sum(bool(x) for x in row[i : i + m]) for i in range(0, 3 * m, m))
        for row in representatives(q, h, 3 * m)
    )
    return h, profiles


def prototype(q):
    # Direct evaluation at 0,1,alpha over alpha^2=2.
    for broken in (False, True):
        gen = [[int(i == j // 3) for j in range(9)] for i in range(3)]
        for a, b, c, d in units(4):
            gen.append((a, b, 0, a + c, b + d, 0, a + 2 * d, 0 if broken else b + c, 0))
        h, s = stats(q, gen, 3)
        assert len(h) == 2 and sum(s.values()) == q + 1
        assert min(map(sum, s)) == (2 if broken else 6)
        assert s[0, 0, 2] == int(broken)
        print("Single", q, broken, min(map(sum, s)))


def rotation_test(q):
    # Every multiplier triple up to a common extension scalar.
    u = Layer(q, 3, units(3)[:2], 2)
    base = [[int(i == j // 3) for j in range(9)] for i in range(3)]
    trials = Counter()
    for a, b in product(range(1, q * q), repeat=2):
        actual = (u.vector(1), u.vector(a), u.vector(b))
        gen = base + u.generate(actual)
        h, s = stats(q, gen, 3)
        found = u.recover(h)
        assert all(any(x) for x in found)
        assert tuple(u.mul(x, found[0]) for x in actual) == found
        assert all(min(t) >= 2 for t in s)
        trials[min(map(sum, s))] += 1
    assert sum(trials.values()) == (q * q - 1) ** 2 and min(trials) == 6
    print("Rotations", q, trials)

    # Two groups of repeated positions. The coefficient system has
    # dimension two over the extension and no individual RREF generator
    # hits all four places.  A linear combination is necessary.
    joined = Layer(q, 4, units(2), 1)
    kernel = []
    for i in range(2):
        for w in units(2):
            kernel.append((0,) * 4 * i + w + w + (0,) * 4 * (1 - i))
    r = joined.recover(basis(q, kernel, 8))
    assert r and r[0] == r[1] and r[2] == r[3]
    assert not joined.recover(basis(q, kernel[:2], 8))
    # Check the equal-alphabet endpoint by forcing the first field-1
    # coordinates proportional and differing nonzero slopes.
    line = Layer(q, q, ((1,),), 1)
    coeffs = [(1,) * (q - 1) + (0,), tuple(range(1, q)) + (1,)]
    assert line.recover(basis(q, coeffs, q)) is not None


def two_layers(q):
    base = ((1,) * 5,)
    lower = ((0, 1, 0, 1, 2), (0, 0, 1, 1, 2))
    upper = units(5)[3:]
    u = Layer(q, 3, lower, 2)
    v = Layer(q, 3, upper, 1)
    low = u.generate([u.vector(i) for i in range(1, 4)])
    high = v.generate([v.vector(i) for i in range(2, 5)])
    for broken in ("none", "low", "high", "base", "extra"):
        gen = [[int(i == j // 5) for j in range(15)] for i in range(3)]
        if broken == "base":
            gen.pop()
        for label, layer in (("low", low), ("high", high)):
            gen.extend([row[:10] + (0,) * 5 if broken == label else row for row in layer])
        if broken == "extra":
            # One old-coordinate row, independent of the protected part.
            gen.append(units(15)[6])
        h, s = stats(q, gen, 5)
        rows = h + tuple(
            tuple((a + b) % q for a, b in zip(x, y, strict=True)) for x, y in pairwise(h)
        )
        answer = certify(q, rows, 3, base, lower, upper, 2, 1)
        if broken in ("none", "extra"):
            assert answer and answer[0] == 6 and min(map(sum, s)) >= 6
            branches = Counter()
            for check in representatives(q, h, 15):
                hs = [check[i : i + 5] for i in range(0, 15, 5)]
                visible = [any(dot(t, l) % q for l in lower) for t in hs]
                if any(visible):
                    assert all(visible)
                    assert all(sum(bool(a) for a in t) >= 2 for t in hs)
                    branches["low"] += 1
                else:
                    assert sum(any(t) for t in hs) >= 2
                    assert all(sum(bool(a) for a in t) >= 3 for t in hs if any(t))
                    branches["high"] += 1
            assert len(branches) == 2
            print("Both", q, broken, len(h), min(map(sum, s)), branches)
        else:
            assert answer is None and min(map(sum, s)) < 6
            print("Broken", q, broken, len(h), min(map(sum, s)))


def constants():
    # m a multiple of 4000, D=256d, N=mD.
    assert F(15, 8192) + F(8, 32768) + F(1, 1250) < F(3, 1000)
    assert F(12, 1024) + F(8, 4096) + F(1, 1250) < F(15, 1000)
    assert F(1, 8192 * 32) == F(1, 1024 * 256) == F(1, 2**18)
    for q, p in ((3, 5), (5, 10)):
        assert q**10 * 2 ** (1000 // p) * F(2 * q - 1, 2 * q) ** 1000 < F(1, 4)
    assert 15**10 * F(14, 15) ** 1000 < F(1, 4)
    assert F(1, 500) + F(1, 125 * 32) == F(9, 4000)
    assert F(9, 4000) + F(31, 4000) == F(1, 100)
    assert F(99, 100 * 256) + F(2, 256 * 4000) < F(31, 4000) < F(99, 10000)
    assert F(9, 4000) + F(2, 256 * 4000) <= F(23, 10000)
    assert F(1, 100) + F(2, 256 * 4000) <= F(101, 10000)
    active = F(127, 256) - F(1, 100)
    assert active * F(9, 100) > F(43, 1000)
    assert active * F(19, 100) > F(92, 1000)
    # Distinct pivot sets can leave only 98 percent of the positions
    # shared, even inside a block at which both polynomials are active.
    assert (1 - F(2, 100)) * F(98, 100) > F(96, 100)
    # Per ten thousand coordinates, losses including conditioning.
    u = 2**5 * 15**101 * F(14, 15) ** 9600
    v = 2**5 * 3**101 * 5**23 * F(2, 3) ** 430
    w = 2**5 * 5**101 * 3**23 * F(4, 5) ** 920
    assert max(u, v, w) < F(1, 512)
    print("Per 10000", *(float(x) for x in (u, v, w)))


if __name__ == "__main__":
    constants()
    for q in (3, 5):
        prototype(q)
        rotation_test(q)
        two_layers(q)
