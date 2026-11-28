"""Exhaust the data, physical leaves and affine selector charts on a small graph."""

from collections import Counter
from fractions import Fraction
from itertools import product
from random import Random


def parity(x):
    return x.bit_count() % 2


def evaluate(rows, value):
    return sum(parity(row & value) << i for i, row in enumerate(rows))


def span(generators):
    out = {0}
    for g in generators:
        out.update({v ^ g for v in out})
    return out


def one_system(n, edges, rows):
    size = len(edges)
    degree = max(sum(i in edge for edge in edges) for i in range(n))
    counts = Counter()
    possible = [set() for _ in range(1 << len(rows))]
    charts = [set() for _ in range(1 << len(rows))]
    walsh = Counter()
    for x in range(1 << n):
        cut = sum((1 & ((x >> i) ^ (x >> j))) << e for e, (i, j) in enumerate(edges))
        base = sum((1 ^ ((x >> i) & 1)) << e for e, (i, _) in enumerate(edges))
        data_base = evaluate(rows, x | (base << n))
        col = [evaluate(rows, 1 << (n + e)) for e in range(size)]
        group = span(col[e] for e in range(size) if cut >> e & 1)
        direct = Counter()
        for z in range(1 << size):
            if (z ^ base) & ~cut:
                continue
            b = evaluate(rows, x | (z << n))
            direct[b] += 1
            counts[b] += 1
            possible[b].add(x)
        for b in range(1 << len(rows)):
            affine = (b ^ data_base) in group
            assert direct[b] == ((1 << cut.bit_count()) // len(group) if affine else 0)
            failed_flat = any(
                parity(y & (b ^ data_base)) and
                all(not parity(y & col[e]) for e in range(size) if cut >> e & 1)
                for y in range(1 << len(rows)))
            assert failed_flat != affine
        for t in range(1 << size):
            b = evaluate(rows, x | ((base ^ (t & cut)) << n))
            charts[b].add((t, x))
            for y in range(1 << len(rows)):
                walsh[y] += 1 - 2 * parity(y & b)
    full = sum(counts.values())
    k = len(rows)
    for b, compatible in enumerate(possible):
        total_selectors = sum((1 - 2 * parity(y & b)) * walsh[y] for y in walsh) // (1 << k)
        assert total_selectors == len(charts[b])
        if not compatible:
            continue
        t = min(charts[b])[0]
        data = {x for selector, x in charts[b] if selector == t}
        point = min(data)
        assert span(x ^ point for x in data) == {x ^ point for x in data}
        assert len(data) * (1 << k) >= 1 << n and data <= compatible
        assert Fraction(counts[b], full) >= Fraction(1, 2 * (1 + (1 << degree))) ** k
    return sum(map(bool, possible))


def quadratic_sum(n, value):
    """Eliminate two variables of a cross term, recovering coefficients by queries."""
    constant = value(0)
    lin = [value(1 << i) ^ constant for i in range(n)]
    pairs = [(i, j) for i in range(n) for j in range(i)
             if value((1 << i) | (1 << j)) ^ constant ^ lin[i] ^ lin[j]]
    if not pairs:
        return 0 if any(lin) else (1 - 2 * constant) * (1 << n)
    i, j = pairs[0]
    rest = [k for k in range(n) if k not in (i, j)]

    def reduced(bits):
        x = sum(((bits >> a) & 1) << pos for a, pos in enumerate(rest))
        base = value(x)
        return base ^ ((base ^ value(x | (1 << i))) & (base ^ value(x | (1 << j))))

    return 2 * quadratic_sum(n - 2, reduced)


if __name__ == "__main__":
    rng = Random(53119)
    edges = [(0, 1), (1, 2), (2, 0), (2, 3)]
    evidence = sum(one_system(4, edges, [rng.randrange(256) for _ in range(k)])
                   for k in range(1, 5) for _ in range(12))
    checks = 0
    for n in range(1, 7):
        masks = [0] + [1 << i for i in range(n)]
        masks += [(1 << i) | (1 << j) for i in range(n) for j in range(i)]
        for _ in range(12):
            terms = [m for m in masks if rng.randrange(2)]
            def value(x):
                return sum((m & x) == m for m in terms) % 2
            assert quadratic_sum(n, value) == sum(1 - 2 * value(x) for x in range(1 << n))
            checks += 1
    print(f"{evidence} nonempty global evidence outcomes on 48 systems; "
          f"{checks} exact quadratic elimination controls")
