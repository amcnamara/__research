"""Finite checks for shortening masked torus encoders and their cut lists."""

from fractions import Fraction
from itertools import combinations, product
from math import comb
from random import Random


def xor_rows(rows):
    value = 0
    for row in rows:
        value ^= row
    return value


def span(rows):
    words = {0}
    for row in rows:
        words.update([word ^ row for word in words])
    return words


def project(row, columns):
    return sum(((row & col).bit_count() & 1) << j for j, col in enumerate(columns))


def short_seed(forms):
    remaining = set(forms) - {0}
    columns = []
    while remaining:
        best = 0
        for j in range(max(x.bit_length() for x in remaining)):
            # Only rows with no later coefficients contribute a preference.
            decided = [r for r in remaining if r >> j == 1]
            if sum((-1) ** ((r & best).bit_count()) for r in decided) > 0:
                best |= 1 << j
        missed = {r for r in remaining if (r & best).bit_count() % 2 == 0}
        assert 2 * len(missed) <= len(remaining)
        columns.append(best)
        remaining = missed
    assert len(columns) <= len(set(forms) - {0}).bit_length()
    return columns


def torus_rows(k):
    edges = []
    for i, j in product(range(k), repeat=2):
        v = k * i + j
        edges.append((v, k * ((i + 1) % k) + j))
        edges.append((v, k * i + (j + 1) % k))
    incident = [[e for e, ends in enumerate(edges) if v in ends] for v in range(k*k)]
    parent_edge = {}
    tree = [0]
    visited = {0}
    for v in tree:
        for e in incident[v]:
            u, w = edges[e]
            other = u ^ w ^ v
            if other not in visited:
                visited.add(other)
                tree.append(other)
                parent_edge[other] = e
    fixed = set(parent_edge.values())
    free = [e for e in range(len(edges)) if e not in fixed]
    rows = [0] * len(edges)
    for j, e in enumerate(free):
        rows[e] = 1 << j
    for v in tree[:0:-1]:
        rows[parent_edge[v]] = xor_rows(rows[e] for e in incident[v])
    assert all(xor_rows(rows[e] for e in star) == 0 for star in incident)
    return [[rows[e] for e in star] for star in incident], len(free)


def projection_controls(k):
    local_cycle, free_count = torus_rows(k)
    def shares(wire, i):
        if i == k - 1:
            return ((1 << (k - 1)) - 1) << ((k - 1) * wire)
        return 1 << ((k - 1) * wire + i)
    hosts = []
    for box in range(2):
        for i, j in product(range(k), repeat=2):
            local = ([shares(0, i), shares(1, j)]
                     if box == 0 else [shares(2, i), shares(3, j)])
            if box == 0 and i == j:
                local.append(shares(2, i))
            flows = [r << (box * free_count) for r in local_cycle[k * i + j]]
            hosts.append((local, flows))
    masks = [set(), set()]
    pairs = [(u, v) for u in range(len(hosts)) for v in range(u + 1)]
    for u, v in pairs:
        for kind in range(2):
            masks[kind].update(span(hosts[u][kind] + hosts[v][kind]))
    seeds = [short_seed(m) for m in masks]
    # Independently enumerate all local parity dependencies in the two
    # parametrizations, including shared flows and overlapping shares.
    n_masks = 0
    for u, v in pairs:
        for kind in range(2):
            raw = hosts[u][kind] + hosts[v][kind]
            short = [project(row, seeds[kind]) for row in raw]
            for mask in range(1 << len(raw)):
                r = xor_rows(x for j, x in enumerate(raw) if mask >> j & 1)
                s = xor_rows(x for j, x in enumerate(short) if mask >> j & 1)
                assert (r == 0) == (s == 0)
                n_masks += 1
    return len(pairs), [len(x) for x in seeds], n_masks


def quadratic_mean(poly):
    """Mean of (-1)^poly, where a polynomial is its squarefree monomial set."""
    pairs = sorted(t for t in poly if t.bit_count() == 2)
    if not pairs:
        return Fraction(0 if poly - {0} else (-1) ** (0 in poly))
    x = pairs[0] & -pairs[0]
    linear = {t ^ x for t in poly if t & x}
    y = min(t for t in linear if t)
    rest = {t for t in poly if not t & x}
    new = {t for t in rest if not t & y}
    for t in rest:
        if t & y:
            for a in linear - {y}:
                new.symmetric_difference_update({(t ^ y) | a})
    return quadratic_mean(new) / 2


def monomial_value(poly, word):
    return sum(term & word == term for term in poly) % 2


def restrict(poly, assigned, bits):
    out = set()
    for term in poly:
        if not term & assigned & ~bits:
            out.symmetric_difference_update({term & ~assigned})
    return out


def quadratic_controls():
    rng = Random(4472)
    checked = 0
    for n in range(2, 9):
        terms = [0] + [1 << i for i in range(n)] + [
            (1 << i) | (1 << j) for i, j in combinations(range(n), 2)]
        for _ in range(40):
            poly = {x for x in terms if rng.getrandbits(1)}
            depth = rng.randrange(n + 1)
            prefix = rng.randrange(1 << depth)
            pinned = restrict(poly, (1 << depth) - 1, prefix)
            completions = [prefix | (suffix << depth) for suffix in range(1 << (n-depth))]
            expected = Fraction(sum((-1)**monomial_value(poly, x) for x in completions),
                                len(completions))
            assert quadratic_mean(pinned) == expected
            checked += 1
    return checked


def additive_controls():
    rng = Random(196)
    cuts = [[0, 1] + [rng.getrandbits(1) for _ in range(4)] for _ in range(9)]
    pairs = list(combinations(range(6), 2))
    table = [tuple(c[i] ^ c[j] for i, j in pairs) for c in cuts]
    probability = [Fraction(sum(row[j] for row in table), len(table))
                   for j in range(len(pairs))]
    trials, tol = 24, Fraction(1, 3)
    def loss(r, count, p):
        return sum(comb(r, i)*p**i*(1-p)**(r-i) for i in range(r+1)
                   if abs(Fraction(count+i, trials)-p) > tol)
    counts = [0] * len(pairs)
    prior = sum(loss(trials, 0, p) for p in probability)
    assert prior < 1
    for remaining in range(trials-1, -1, -1):
        options = [[loss(remaining, c+b, p) for b in (0, 1)]
                   for c, p in zip(counts, probability)]
        error, selected = min((sum(pair[b] for pair, b in zip(options, row)), row)
                              for row in table)
        assert error <= prior
        counts = [c + b for c, b in zip(counts, selected)]
        prior = error
    assert all(abs(Fraction(c, trials)-p) <= tol for c, p in zip(counts, probability))
    return trials, max(abs(Fraction(c, trials)-p) for c, p in zip(counts, probability))


if __name__ == '__main__':
    pairs, widths, masks = projection_controls(4)
    print(f'{pairs} torus host pairs, {masks} projection masks, seed widths {widths}')
    print(f'{quadratic_controls()} conditional quadratic means')
    trials, error = additive_controls()
    print(f'{trials} deterministic equally weighted cuts, maximum entry error {error}')
