"""Exact transporter ball sizes and coupled public-challenge record laws."""

from collections import Counter
from fractions import Fraction
from itertools import permutations, product


def transform(table, g, bit=0):
    return tuple(table[u] ^ bit for u in g)


def distance(x, y):
    return Fraction(sum(a != b for a, b in zip(x, y)), len(x))


def variation(p, q):
    return Fraction(sum(abs(p[x] - q[x]) for x in p.keys() | q.keys()), 2 * p.total())


def record_distance(first, second, challenges, group):
    laws = []
    for table in (first, second):
        laws.append(Counter(tuple(table[g[u]] for u in challenges) for g in group))
    return variation(*laws)


def controls(base, group):
    orbit = set(transform(base, g) for g in group)
    delta = min(distance(base, transform(base, g, 1)) for g in group)
    ball = Counter(distance(base, transform(base, g)) for g in group)
    assert delta >= Fraction(1, 4)
    charts = [transform(base, group[j], bit) for j, bit in ((3, 1), (1, 0))]
    actual = list(charts)
    actual[1] = (actual[1][0] + 16,) + actual[1][1:]
    noise = distance(charts[1], actual[1])
    ideal_right = [Counter(distance(charts[0], transform(charts[1], g, b)) for g in group)
                   for b in (0, 1)]
    assert ideal_right[1] == ball
    assert min(ideal_right[0]) == delta
    for g in group:
        for b in (0, 1):
            da = distance(charts[0], transform(charts[1], g, b))
            db = distance(actual[0], transform(actual[1], g, b))
            assert abs(da - db) <= noise
    seen = 0
    domain = range(len(base))
    for k in (1, 2, 3):
        for b in (0, 1):
            first = actual[0]
            second = tuple(v ^ b for v in actual[1])
            ideal_second = tuple(v ^ b for v in charts[1])
            actual_tv = ideal_tv = Fraction(0)
            for challenges in product(domain, repeat=k):
                actual_tv += record_distance(first, second, challenges, group)
                ideal_tv += record_distance(first, ideal_second, challenges, group)
                seen += 1
            actual_tv /= len(base)**k
            ideal_tv /= len(base)**k
            assert abs(actual_tv - ideal_tv) <= k*noise
            if b == 1:
                assert ideal_tv == 0
            else:
                assert ideal_tv >= 1 - len(orbit)**2 * (1-delta)**k
    return seen, len(group) * 2


def approximate_cover():
    # Three tag-specific moves, 125 fixed tags. Input = (tag, bit).
    tags = 128
    group = [tuple(u ^ ((mask >> (u//2)) & 1) for u in range(2*tags))
             for mask in range(8)]
    base = tuple(2*(u//2) + ((u & 1) if u//2 < 3 else 0) for u in range(2*tags))
    orbit = [transform(base, g) for g in group]
    radius = max(min(distance(x, orbit[j]) for j in (0, 7)) for x in orbit)
    delta = min(distance(base, transform(base, g, 1)) for g in group)
    assert radius == Fraction(1, tags) and delta == Fraction(tags-3, tags)
    # Record TV is independent of each supplied seed bit, and all untouched tags
    # give the same TV. Weight the fourth representative by its multiplicity.
    opposite = tuple(x ^ 1 for x in base)
    count = 0
    for k in (1, 2, 5):
        tv = Fraction(0)
        for ts in product(range(4), repeat=k):
            challenges = tuple(2*t for t in ts)
            tv += (tags-3)**ts.count(3) * record_distance(base, opposite, challenges, group)
            count += 1
        tv /= tags**k
        assert tv == 1 - (1 - delta)**k
        assert tv >= 1 - 4 * (1-delta)**k - 2*k*radius
    assert 2*5*radius < Fraction(1, 8)
    return count


if __name__ == "__main__":
    group = [tuple([0] + list(g)) for g in permutations((1, 2, 3))]
    tested = [controls(base, group) for base in ((0, 0, 0, 0), (1, 1, 0, 0),
                                                  (0, 1, 3, 3), (1, 3, 4, 6),
                                                  (8, 4, 1, 0), (3, 2, 6, 2))]
    print("Public-record permutations and noisy transporter agreements:",
          sum(c for c, _ in tested), sum(c for _, c in tested))
    print("Public challenge classes on a strict two-prototype cover:", approximate_cover())
