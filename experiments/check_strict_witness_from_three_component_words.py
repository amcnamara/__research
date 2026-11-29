"""Literal three-choice checks, including a connected family that defeats the aligned cut pair."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from random import Random

import networkx as nx

from check_local_word_lists_at_balanced_pivots import pad
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import transformed
from high_girth_tables_for_balanced_pivot_sources import optimal_word
from conditioned_hyperplane_for_corrupted_ordinary_clauses import anchored_vectors, conditioned_gram
from mixed_nae_rounding_at_the_original_clause_cutoff import conditional_mixed_word, feasible_vectors, tri_bad_interval
from reconciling_local_words_at_balanced_pivots import best_cut_pairs
from strict_witness_from_three_component_words import (
    ExteriorComponents, ThreeMenus, independent_price, loss, moment_objective, native_three_word,
    row_clauses, select_three, unit_reduction,
)


def check_rows():
    exact = moments = 0
    alpha = {1: F(439, 500), 2: F(439, 500), 3: F(7, 8)}
    binary = tri_bad_interval(12)[1]
    robust_prices = {j: 1-v for j, v in alpha.items()}
    perfect_prices = {1: 0, 2: binary, 3: F(1, 8)}
    for mask in range(8):
        bad = {j for j in range(3) if mask >> j & 1}
        perfect = robust = F(0)
        for p, d in product((-1, 1), range(3)):
            rows = row_clauses(p, 2, 3, bad, d)
            perfect += sum(perfect_prices[len(r)] for r in rows)/F(6)
            robust += sum(robust_prices[len(r)] for r in rows)/F(6)
            coeff = moment_objective(rows, [1, 2, 3])
            base = sum(alpha[len(r)]/2**len(r) for r in rows)
            for bits in product((0, 1), repeat=3):
                b, u, v = bits
                j = [i for i in range(3) if i != d][v] if u else d
                word = dict(zip((1, 2, 3), bits))
                assert loss(rows, word) == int(j in bad and b == (p < 0))
                packed = sum(x << i for i, x in enumerate(bits))
                score = sum(c*(-1)**((m & packed).bit_count()) for m, c in coeff.items())
                assert base-score == sum(alpha[len(r)]*loss((r,), word) for r in rows)
                exact += 1
                moments += 1
        assert perfect <= len(bad)*(binary+F(1, 4))/3
        assert robust <= len(bad)*F(31, 250)
    T = F(3, 4)+F(54, 2**25)
    assert (binary + F(1, 4))*T/3 < F(84436, 10**6)
    gap = F(3, 32) - F(31, 250)*T - F(439, 500*1200)
    assert gap > F(18, 10**6)
    print(f"{exact} exact signed encoder rows and {moments} weighted Walsh scores; robust slack {float(gap):.12g}")


def check_rounding():
    rows = ((1, 2), (-1, 3), (1, -2, -3), (2, -3, 1))
    tests = [(*row, 4) for row in rows]
    vectors, _ = feasible_vectors(tests, F(1, 8))
    result = conditional_mixed_word(vectors, tests, (-2, -1, 1, 2))
    word = {v: result[v] ^ result[4] for v in (1, 2, 3)}
    assert not loss(rows, word)
    # Four-site suffix enumeration also supports the two-site anchored unit.
    rows = rows + ((1,),)
    tests = [(*row, 4) for row in rows]
    law = Counter({0: 1, 2: 3, 3: 5, 5: 7})
    mu = {m: F(sum(n*(-1)**((x & m).bit_count()) for x, n in law.items()), 16) for m in range(8)}
    vectors, root = anchored_vectors([1, 2, 3], conditioned_gram(mu, 3, (), 0), F(1, 8))
    atoms = (-2, -1, 1, 2)
    result = conditional_mixed_word(vectors, tests, atoms)
    def value(bits):
        return loss(rows, {v: bits[v] ^ bits[root] for v in (1, 2, 3)})
    scores = []
    for normal in product(atoms, repeat=4):
        bits = {v: int(sum(a*b for a, b in zip(vec, normal)) < 0) for v, vec in vectors.items()}
        scores.append(value(bits))
    assert value(result)*len(scores) <= sum(scores)
    for mask in range(32):
        clauses = [row for i, row in enumerate(rows) if mask >> i & 1]
        residual, pins = unit_reduction(clauses)
        for bits in product((0, 1), repeat=3):
            word = dict(zip(range(1, 4), bits))
            rebuilt = residual is not None and all(word[v] == b for v, b in pins.items()) and not loss(residual, word)
            assert rebuilt == (loss(clauses, word) == 0)
    assert unit_reduction([(1,), (-1, 2), (-2,)])[0] is None
    print(f"{len(scores)} joint Gaussian grid readouts and 257 unit-propagation controls")


def torus(side):
    if side < 1:
        raise ValueError("positive side required")
    rows = []
    cells = side**2
    for x, y in product(range(side), repeat=2):
        cell = x*side+y
        for i in range(68):
            pivot = 60*cells+68*cell+i+1
            for j in range(30):
                target = cell
                if i >= 32 and j == 0:
                    target = ((x+1) % side)*side+y
                if i >= 32 and j == 1:
                    target = x*side+(y+1) % side
                if i < 32:
                    first = second = ((i & (j+1)).bit_count() % 2)
                else:
                    h = (i < 48 and j < 15) or (48 <= i < 64 and j >= 15)
                    first, second = int(not h), int(h)
                a = 1+60*target+2*j
                rows.append((pivot if j < 15 else -pivot, (-1)**first*a, (-1)**second*(a+1)))
    return rows


def measured_menus(model):
    corners = tuple(product((0, 1), repeat=2))
    menus = {}
    for c, sites in model.sites.items():
        assert len(sites) == 2
        indexed = {v: j for j, v in enumerate(sites)}
        counts = Counter()
        for _, a, b in model.by_component[c]:
            corner = [0, 0]
            corner[indexed[abs(a)]] = int(a < 0)
            corner[indexed[abs(b)]] = int(b < 0)
            counts[tuple(corner)] += 1
        assert sorted(counts.values()) == [16, 16, 16, 20]
        menus[c] = tuple(sorted(corners, key=lambda w: (counts[w], w))[:3])
    return menus


def conditional_and_torus(rng):
    masks = 0
    for a, b in combinations(range(1, 31), 2):
        pairs = Counter((((a & r).bit_count() % 2), ((b & r).bit_count() % 2)) for r in range(32))
        assert list(sorted(pairs.values())) == [8]*4
        masks += 32
    # The eligible loss sum is at least 240-8 sqrt(30) per cell.
    assert (F(240)-F(3*2040, 32))**2 > 64*30
    outputs = []
    for side in (1, 2, 3):
        rows = torus(side)
        model = ExteriorComponents(rows)
        assert nx.is_connected(model.interaction)
        menus = measured_menus(model)
        pairs = best_cut_pairs(model, 2)
        instance = ThreeMenus(model, menus)
        assert all(set(words) == {(0, 0), (1, 1)} for words in pairs.values())
        assert instance.total_critical == 48*30*side**2
        # Every local corner is the only possible extension of some pivot boundary.
        for c, sites in model.sites.items():
            contacts = model.by_component[c]
            for word in product((0, 1), repeat=2):
                raw = dict(zip(sites, word))
                boundary = {abs(p): int(p > 0) if loss(((a, b),), raw) else int(p < 0) for p, a, b in contacts}
                compatible = [w for w in product((0, 1), repeat=2)
                              if not loss(contacts, boundary | dict(zip(sites, w)))]
                assert compatible == [word]
        for _ in range(12):
            bits = {c: rng.choice(pair) for c, pair in pairs.items()}
            ext = {v: b for c, word in bits.items() for v, b in zip(model.sites[c], word)}
            assert 32*loss(rows, optimal_word(rows, ext)) >= 3*len(rows)
        independent = sum(independent_price((0, 0), tuple(sorted(tuple(sorted(g)) for g in groups.values())))
                          for groups in instance.contacts.values())
        labels = instance.conditional_labels()
        cost, word = instance.named_word(labels)
        assert loss(rows, word) == cost <= independent < F(3*len(rows), 32)
        assert not loss(rows, optimal_word(rows, {v: int(v % 2 == 0) for sites in model.sites.values() for v in sites}))
        outputs.append((len(rows), cost))
    print(f"{masks} signed pair directions; original rows and conditional losses {outputs}")


def physical_controls(rows, menus, rng):
    source = ExteriorComponents(rows)
    counts = []
    for decorated in (False, True):
        _, _, blocks = print_native(rows, decorated)
        received, gauge = transformed([r for block in blocks for r in block], rng)
        given = {}
        for c, sites in source.sites.items():
            key = tuple(sorted(abs(gauge[v]) for v in sites))
            words = []
            for entry in menus[c]:
                physical = {abs(gauge[v]): b ^ (gauge[v] < 0) for v, b in zip(sites, entry)}
                words.append(tuple(physical[v] for v in key))
            rng.shuffle(words)
            given[key] = words
        cost, full = native_three_word(received, given, near=decorated)
        assert set(full) == {abs(v) for row in received for v in row}
        assert loss(received, full) == cost and 32*cost < 3*len(rows)
        assert all(tuple(full[v] for v in key) in entries for key, entries in given.items())
        counts.append((len(received), cost))
    print(f"shuffled microscopic rows and actual losses {counts}")


def padded_selection_control(rng):
    rows = []
    menus = {}
    fresh = 4
    for corner in range(8):
        sites = tuple(range(fresh, fresh+4))
        fresh += 4
        menus[-sites[0]] = ((0, 0, 1, 1), (1, 0, 0, 1), (1, 1, 0, 0))
        for i, (a, b) in enumerate(zip(sites, sites[1:])):
            rows.append(((-1)**((corner >> i) & 1)*(i+1), a, b))
    rows = pad(rows, (1, 2, 3), fresh)
    model = ExteriorComponents(rows)
    menus = {c: menus.get(c, [(1,)*len(sites)]) for c, sites in model.sites.items()}
    for bits in product((0, 1), repeat=3):
        boundary = dict(zip((1, 2, 3), bits))
        opt = sum(min(loss(model.by_component[c], boundary | dict(zip(sites, w))) for w in menus[c])
                  for c, sites in model.sites.items())
        assert opt == 1
    assert len(rows) == 90
    physical_controls(rows, menus, rng)


if __name__ == "__main__":
    rng = Random(294071)
    check_rows()
    check_rounding()
    conditional_and_torus(rng)
    rows = torus(1)
    physical_controls(rows, measured_menus(ExteriorComponents(rows)), rng)
    padded_selection_control(rng)
