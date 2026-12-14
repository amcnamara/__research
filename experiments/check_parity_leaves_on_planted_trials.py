"""Compare per-row parity search with common affine leaves and sparse functions."""

from collections import Counter
from itertools import combinations, product
from random import Random

from affine_decisions_on_the_common_activation_factors import (
    affine_leaf,
    below,
    live,
    row_tree,
    scales,
    span,
    tutte,
)
from common_signs_after_a_conditional_cut_exposure import signed_rows
from degree_of_a_common_planted_column_factor import walsh
from visible_clauses_on_two_fixed_demand_matrices import Public
from weighted_cut_paths_in_a_planted_tseitin_test import bits, chi, graph


def leaves():
    n = 6
    all_spans = {span(pair): pair for pair in combinations(range(1, 1 << n), 2)}
    assert len(all_spans) == 651
    census = Counter()
    for family, pair in all_spans.items():
        for a in product((0, 1), repeat=2):
            words = affine_leaf(list(zip(pair, a, strict=True)), n)
            assert len(words) == 16
            for j in range(1 << n):
                keep, union = live(family, j)
                embed = [0]
                for i in bits(j):
                    embed += [z | (1 << i) for z in embed]
                projected = below(words, j, n)
                assert {embed[i] for i, v in enumerate(walsh(projected)) if v} == keep
                equal = {}
                for x, v in zip(embed, projected, strict=True):
                    assert equal.setdefault(x & union, v) == v
                census[len(keep), union.bit_count()] += 1
    assert sum(census.values()) == 651 * 4 * 64
    # Both generators disappear. Their xor survives and fixes the first bit.
    assert live(span((255, 254)), 127) == ({0, 1}, 1)
    assert below(affine_leaf([(255, 1), (254, 0)], 8), 127, 8) == [0, 1] * 64
    assert not affine_leaf([(255, 1), (254, 0), (1, 0)], 8)
    assert live(span((3, 6)), 7) == ({0, 3, 5, 6}, 7)
    print("affine marginals", sum(census.values()), sorted(census.items()))


def error(rows, word):
    return sum(all(int(y < 0) == (word >> (abs(y) - 1) & 1) for y in row) for row in rows)


def local():
    g = graph(split=True)
    public = Public(8)
    table = {}
    for j in range(2, 9):
        u, v = [i for i in range(2, 9) if i != j][:2]
        table[j] = [
            tuple((x if z else -x) for x, z in zip((j, u, v), (0, a, b), strict=True))
            for a, b in product((0, 1), repeat=2)
        ]
    owners = [public.mask(rows) for rows in table.values()]
    # Construct every maximal trial activation without using a selected witness.
    maxima = []
    for x in range(128):
        word = (x << 1) | 1
        permissions = sum(1 << i for i, c in enumerate(public.clauses) if error((c,), word))
        y = sum(((permissions & o).bit_count() % 2) << j for j, o in enumerate(owners))
        assert y == x
        maxima.append(permissions)
    # XOR of a single permission can have degree three over the binary field.
    bit = public.mask([(-2, -3, -4)])
    assert sum(bool(y & bit) for y in maxima[:8]) == 1
    for f in (0, 1, 37, 127):
        raw = public.mask(signed_rows(g, f))
        rows, pins = public.decode(public.trial(raw, 0, 1))
        assert pins == {1: 1}
        tally = Counter()
        outputs = set()
        files = set()
        for x in range(128):
            j, path = row_tree(g.stars, g.defect, x ^ f)
            costs = [chi(t, x ^ f) != (-1 if i == g.defect else 1) for i, t in enumerate(g.stars)]
            assert costs[j]
            assert (
                sum(c and i != j for i, c in enumerate(costs)) == (raw & maxima[x]).bit_count() - 1
            )
            assert sum(costs) == error(rows, 2 * x + 1)
            assert x ^ f in affine_leaf(path, 7)
            outputs.add(j)
            files.add(path)
            tally[1 + len(path)] += 1
        assert len(outputs) == len(files) == 5 and tally == {3: 96, 4: 32}
    print(
        "row-specific count minus one", len(maxima), "columns, four switches", sorted(tally.items())
    )


def sparse():
    stars = tutte()
    # Unswitched charges, public query good at zero, wrong at one.
    clauses = [
        tuple(i * (-1) ** j for i, j in zip(names, x, strict=True))
        for t in stars
        for names in [tuple(k + 2 for k in bits(t)) + ((1,) if t.bit_count() == 2 else ())]
        for x in product((0, 1), repeat=3)
        if sum(x) % 2
    ]
    p = Public(47)
    mask = p.mask(clauses)
    active, pins = p.decode(p.trial(mask, 0, 1))
    assert len(active) == 124 and pins == {1: 1}
    assert all(p.project(p.trial(mask, 0, 0), [0] * 47))
    assert not all(p.project(p.trial(mask, 0, 1), [1] + [0] * 46))
    # Walsh data of twice H-1 (the entire difference is doubled).
    coeff = {0: 29, **{t: 1 if t.bit_count() == 2 else -1 for t in stars}}
    assert len(coeff) == 32 and max(t.bit_count() for t in coeff) == 3
    assert sum(v * (1 if t.bit_count() != 2 else -1) for t, v in coeff.items()) == -2
    rng = Random(2111)
    words = (
        [0, (1 << 46) - 1]
        + [1 << j for j in range(46)]
        + [rng.randrange(1 << 46) for _ in range(256)]
    )
    for x in words:
        count = error(active, 2 * x + 1)
        assert count % 2 and sum(v * chi(t, x) for t, v in coeff.items()) == 2 * (count - 1)
        j, path = row_tree(stars, 30, x)
        assert len(path) <= 5 and chi(stars[j], x) != (-1 if j == 30 else 1)
    # A singleton star is not closed under XOR with the others.
    assert any((s ^ t) not in coeff for s, t in combinations(stars, 2))
    print(
        "sparse public count", len(active), "clauses", len(coeff), "characters", len(words), "words"
    )


if __name__ == "__main__":
    for b in (25, 300, 3000, 6000):
        m = 1 << b
        L = b * 2
        K = m * (b + 2400) // 2**13
        scales(b, 1020 + (4 * b + 2) // 3, L, K)
    local()
    sparse()
    leaves()
