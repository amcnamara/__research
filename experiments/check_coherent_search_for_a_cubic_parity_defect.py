"""Exact Fourier averaging, odd-layer interpolation, and the two-query K4 measurement."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb
from random import Random


def walsh(values):
    values = list(values)
    stride = 1
    while stride < len(values):
        for start in range(0, len(values), 2 * stride):
            for j in range(start, start + stride):
                lo, hi = values[j], values[j + stride]
                values[j], values[j + stride] = lo + hi, lo - hi
        stride *= 2
    return values


def cut(subset, edges):
    return sum((((subset >> i) ^ (subset >> j)) & 1) << e
               for e, (i, j) in enumerate(edges))


def vertex_masks(n, edges, width):
    full = (1 << width) - 1
    return [sum(full << (e * width) for e, ends in enumerate(edges) if v in ends)
            for v in range(n)]


def syndrome(word, rows, charge):
    return charge ^ sum(((word & row).bit_count() % 2) << v for v, row in enumerate(rows))


def check_fibers(n, edges, width, stats):
    rows = vertex_masks(n, edges, width)
    size = 1 << (len(edges) * width)
    by_word = [syndrome(x, rows, 1) for x in range(size)]
    reps = {}
    h = min(F(cut(s, edges).bit_count(), s.bit_count())
            for s in range(1, 1 << n) if 2 * s.bit_count() <= n)
    for s in range(1 << n):
        if s.bit_count() * 2 <= n:
            outer = cut(s, edges)
            expanded = sum(((1 << width) - 1) << (width * e)
                           for e in range(len(edges)) if outer >> e & 1)
            reps.setdefault(expanded, s)
    for defect in set(by_word):
        spectrum = walsh([int(d == defect) for d in by_word])
        for support, value in enumerate(spectrum):
            if support not in reps:
                assert value == 0
            else:
                s = reps[support]
                assert h * width * s.bit_count() <= support.bit_count()
                assert value == spectrum[0] * (-1) ** ((s & (defect ^ 1)).bit_count())
            stats["complete fiber character means including canceled supports"] += 1
    return reps


def probe_circuit(word, stages):
    # Four coherent addresses, rational normalized Hadamard gates between calls.
    amplitudes = [F(1, 2)] * 4
    for addresses, permutation in stages:
        phased = [a * (-1 if j is not None and word >> j & 1 else 1)
                  for a, j in zip(amplitudes, addresses)]
        mixed = walsh(phased)
        amplitudes = [mixed[i] / 2 for i in permutation]
    probabilities = tuple(a * a for a in amplitudes)
    assert sum(probabilities) == 1
    return probabilities


def marked_character(n, size, vertex, subset):
    """Polynomial extension of E[1(vertex in D) chi_subset(D)] to size zero."""
    hit = subset >> vertex & 1
    order = subset.bit_count() - hit
    total = term = F(1)
    for j in range(1, order + 1):
        term *= F(size - j, n - j)
        total += (-2)**j * comb(order, j) * term
    return F(size, n) * (-1)**hit * total


def check_circuits(edges, reps, stats):
    n = 4
    rows = vertex_masks(n, edges, 1)
    rng = Random(3004)
    for cost in range(4):
        for trial in range(20):
            stages = [(rng.choices([None, *range(6)], k=4), rng.sample(range(4), 4))
                      for _ in range(cost)]
            tables = [probe_circuit(word, stages) for word in range(64)]
            coefs = [[v / 64 for v in walsh([prob[vtx] for prob in tables])]
                     for vtx in range(n)]
            for row in coefs:
                assert all(not coef or support.bit_count() <= 2 * cost
                           for support, coef in enumerate(row))
            charge = 1 if trial % 2 == 0 else 7
            values = []
            for size in range(n + 1):
                sym = sum(coefs[v][support] * (-1)**((subset & charge).bit_count())
                          * marked_character(n, size, v, subset)
                          for v in range(n) for support, subset in reps.items())
                values.append(sym)
                if size % 2:
                    layer = [(p, syndrome(word, rows, charge))
                             for word, p in enumerate(tables)
                             if syndrome(word, rows, charge).bit_count() == size]
                    actual = sum(p[v] for p, d in layer for v in range(n) if d >> v & 1)
                    assert sym == actual / len(layer)
                    stats["odd-layer probabilities from full coherent circuits"] += 1
            assert values[0] == 0
            degree = 1 + max((s.bit_count() for support, s in reps.items()
                              if any(row[support] for row in coefs)), default=0)
            differences = values
            for _ in range(degree + 1):
                differences = [b - a for a, b in zip(differences, differences[1:])]
            assert not any(differences)
            stats["exact formal zero and symmetrized degree checks"] += 1


def k4_optimum(edges, stats):
    rows = vertex_masks(4, edges, 1)
    cuts = {cut(subset, edges) for subset in range(16)}
    for budget, expected in ((0, [1]), (1, [1] * 7), (2, [1] + [3] * 7)):
        counts = Counter(min(mask ^ c for c in cuts) for mask in range(64)
                         if mask.bit_count() <= budget)
        assert sorted(counts.values()) == expected
    matchings = []
    halves = []
    for partner in (1, 2, 3):
        subset = 1 | (1 << partner)
        halves.append(subset)
        matchings.append(63 ^ cut(subset, edges))
    signs = [[(-1)**(half >> v & 1) for half in halves] for v in range(4)]
    for i, j in product(range(3), repeat=2):
        assert sum(row[i] * row[j] for row in signs) == 4 * (i == j)
    for charge in range(16):
        if charge.bit_count() % 2 == 0:
            continue
        for word in range(64):
            defects = syndrome(word, rows, charge)
            if defects.bit_count() != 1:
                continue
            vertex = defects.bit_length() - 1
            phases = [(-1)**((word & m).bit_count() + (charge & s).bit_count())
                      for m, s in zip(matchings, halves)]
            probabilities = [F(sum(a * b for a, b in zip(phases, row))**2, 12)
                             for row in signs]
            assert sum(probabilities) == 1 and probabilities[vertex] == F(3, 4)
            oracle = [F((-1)**(defects >> v & 1), 2) for v in range(4)]
            after_diffusion = [sum(oracle) / 2 - a for a in oracle]
            assert after_diffusion[vertex]**2 == 1
            stats["literal edge-word two- and three-query readouts"] += 1


def shared_masks(edges, stats):
    rng = Random(8093)
    for width in range(2, 11):
        rows = vertex_masks(4, edges, width)
        block = (1 << width) - 1
        for _ in range(12):
            base = rng.getrandbits(6 * width)
            for z in range(1 << (width // 2)):
                local = sum((3 << (2 * j)) for j in range(width // 2) if z >> j & 1)
                masked = base ^ sum(local << (e * width) for e in range(6))
                d = syndrome(masked, rows, 1)
                assert d == syndrome(base, rows, 1)
                for v in range(4):
                    if d >> v & 1:
                        edge = next(i for i, ends in enumerate(edges) if v in ends)
                        reported = (masked >> (edge * width)) & block
                        delta = reported ^ ((base >> (edge * width)) & block)
                        assert sum((delta >> (2*j) & 1) << j for j in range(width // 2)) == z
                        stats["valid named outputs recovering every shared mask bit"] += 1


def main():
    stats = Counter()
    edges = tuple(combinations(range(4), 2))
    reps = check_fibers(4, edges, 1, stats)
    check_fibers(4, edges, 2, stats)
    check_fibers(6, tuple((i, j) for i in range(3) for j in range(3, 6)), 1, stats)
    check_circuits(edges, reps, stats)
    k4_optimum(edges, stats)
    shared_masks(edges, stats)
    for name, count in stats.items():
        print(count, name)
    print("K4 unique vertex, optimal success at queries 0, 1, 2, 3: 1/4, 1/4, 3/4, 1")


if __name__ == "__main__":
    main()
