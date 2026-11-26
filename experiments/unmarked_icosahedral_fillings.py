"""Check peripheral lift centralizers and both slopes on actual torus-knot groups."""

from collections import Counter
from itertools import product
from math import gcd


def mul(a, b):
    return ((a[0]*b[0] + a[1]*b[2]) % 5, (a[0]*b[1] + a[1]*b[3]) % 5,
            (a[2]*b[0] + a[3]*b[2]) % 5, (a[2]*b[1] + a[3]*b[3]) % 5)


def project(a):
    return min(a, tuple(-x % 5 for x in a))


def table():
    lifts = [a for a in product(range(5), repeat=4) if (a[0]*a[3]-a[1]*a[2]) % 5 == 1]
    elements = sorted({project(a) for a in lifts})
    ids = {a: i for i, a in enumerate(elements)}
    products = [[ids[project(mul(a, b))] for b in elements] for a in elements]
    identity = ids[project((1, 0, 0, 1))]
    return lifts, elements, products, identity


def powers(products, identity):
    answer = []
    for x in range(len(products)):
        cyclic = [identity]
        while True:
            u = products[cyclic[-1]][x]
            if u == identity:
                break
            cyclic.append(u)
        answer.append(cyclic)
    return answer


def verify_centralizers():
    lifts, elements, g, one = table()
    exps = powers(g, one)
    accepted = [0, 0]
    for m, t in enumerate(elements):
        if m == one:
            continue
        central = {project(a) for a in lifts if mul(a, t) == mul(t, a)}
        if len(exps[m]) == 2:
            assert central == {elements[one], t}
        for l, u in enumerate(elements):
            if u not in central:
                continue
            slope = [g[exps[m][a % len(exps[m])]][exps[l][15 % len(exps[l])]] == one
                     for a in (1, 2)]
            assert sum(slope) == (len(exps[m]) == 2)
            for i in (0, 1):
                accepted[i] += slope[i]
    assert accepted == [15, 15]
    return g, exps, one


def torus_pair(p, q, g, exps, one):
    i = next(x for x in range(p) if (1 - q*x) % p == 0)
    j = (1 - q*i) // p

    def power(x, k):
        return exps[x][k % len(exps[x])]

    colors = 0
    count_by_periphery = Counter()
    slope_counts = [0, 0]
    for a, b in product(range(len(g)), repeat=2):
        fiber = power(a, p)
        if fiber != power(b, q):
            continue
        meridian = g[power(a, i)][power(b, j)]
        longitude = g[fiber][power(meridian, -p*q)]
        assert g[meridian][longitude] == g[longitude][meridian]
        colors += len(exps[meridian]) == 2
        if len(exps[meridian]) == 2:
            count_by_periphery[meridian, longitude] += 1
            if (p,q) == (3,5) and longitude != one:
                generated = {one}
                todo = [one]
                while todo:
                    x = todo.pop()
                    for y in (g[x][a], g[x][b]):
                        if y not in generated:
                            generated.add(y)
                            todo.append(y)
                assert len(generated) == 60
        for k in (1, 2):
            slope_counts[k-1] += g[power(meridian, k)][power(longitude, 15)] == one
    assert sum(slope_counts) == 2 + colors
    return (colors, *slope_counts), count_by_periphery


def check_caps(case, cap, group, identity):
    for r in range(1, 5):
        table = case
        for _ in range(r):
            combined = Counter()
            for (m, l), count in table.items():
                for (t, h), weight in cap.items():
                    if m == t:
                        combined[m, group[l][h]] += count * weight
            table = combined
        odd = 1 + sum(c for (m, l), c in table.items() if l == m)
        even = 1 + sum(c for (_, l), c in table.items() if l == identity)
        a = sum(c for (_, l), c in case.items() if l == identity)
        b = sum(c for (m, l), c in case.items() if l == m)
        u, v = (9**r+(-7)**r)//2, (9**r-(-7)**r)//2
        assert (odd, even) == (1+v*a+u*b, 1+u*a+v*b)
        assert (2*(odd-1) - 9**r*sum(case.values())) % (7**r) == 0


if __name__ == "__main__":
    group, cyclics, identity = verify_centralizers()
    assert Counter(map(len, cyclics)) == {1: 1, 2: 15, 3: 20, 5: 24}
    cases = {}
    for p in range(2, 10):
        for q in range(p+1, 14):
            if gcd(p, q) == 1:
                cases[p, q] = torus_pair(p, q, group, cyclics, identity)
    cap = cases[3,5][1]
    for m, exps in enumerate(cyclics):
        if len(exps) == 2:
            assert (cap[m, identity], cap[m, m]) == (1, 8)
    for _, case in cases.values():
        check_caps(case, cap, group, identity)
    print("120 determinant-one lifts, 60 projective elements, 15 accepted peripheral pairs per slope")
    print(f"{len(cases)} torus presentations; (C, H1, H2) for T(3,5): {cases[3,5][0]}, "
          f"T(5,6): {cases[5,6][0]}")
    print(f"{4*len(cases)} cap gluings and modular recovery checks")
