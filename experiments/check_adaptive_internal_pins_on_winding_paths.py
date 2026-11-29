"""Exact checks of product-minimal adaptive winding leaves on native three-scope paths."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import prod
from random import Random

from adaptive_internal_pins_on_winding_paths import AdaptivePathWinding, leaf_costs
from check_affine_xor_path_evidence import direct_loss
from check_sat_loss_at_five_row_junctions import print_native
from degree_matching_for_three_junction_paths import minimum_cost_end_pairs
from parity_scores_at_five_row_junctions import COLD, thermal_table
from windable_table_exchange import fewest_interior_pins

BITS = (0, 1)
FIRST = ((0, 3, 5), (0,), (0, 5, 6))
MATCHED = ((0, 2, 4), (5,), (0, 1, 2))


def cost_order():
    value_pairs = labelings = 0
    for n in (*range(1, 27), 63, 128):
        costs = leaf_costs(n)
        assert costs[1] == 0 and costs[4] == 2*costs[2] and 0 < costs[2] <= 2*n
        totals = sorted((2**a * 3**b, a*costs[2] + b*costs[3])
                        for b in range(n+1) for a in range(2*(n-b)+1))
        assert all(x < y and i < j for (x, i), (y, j) in zip(totals, totals[1:]))
        value_pairs += len(totals) - 1
        if n <= 6:
            labels = {}
            for entries in product(range(1, 5), repeat=n):
                score = sum(costs[d] for d in entries)
                assert labels.setdefault(prod(entries), score) == score
                labelings += 1
            assert sorted(labels.items()) == totals
    return value_pairs, labelings


def matching_controls():
    rng = Random(2417)
    # Private end i and the two incident shared ends on a ring of centers.
    n = 7
    pairs = [list(map(frozenset, combinations((i, n+i, n+(i-1)%n), 2))) for i in range(n)]
    covers = [choice for choice in product(*pairs) if len(frozenset.union(*choice)) == 2*n]
    assert len(covers) == 2
    weights = leaf_costs(n)
    ties = 0
    for trial in range(196):
        counts = {i: {p: 1 if trial == 0 else rng.randrange(1, 5) for p in pairs[i]}
                  for i in range(n)}
        exact = [prod(counts[i][p] for i, p in enumerate(cover)) for cover in covers]
        costs = {i: {p: weights[d] for p, d in table.items()} for i, table in counts.items()}
        chosen, _ = minimum_cost_end_pairs(range(2*n), costs)
        actual = prod(counts[i][frozenset(chosen[i])] for i in range(n))
        assert actual == min(exact)
        ties += exact[0] == exact[1]
    return 196, ties


def tile_layout(k):
    """Disconnected ports for k=1, K3,3 for k=2, and a connected cubic amplifier."""
    if k == 1:
        return [((1, 2, 3), (3, 4, 5), (5, 6, 7))]
    if k != 2 and (k < 14 or k % 4 != 2):
        raise ValueError("use two tiles or k=2 mod 4 with k at least fourteen")
    names = {}
    def wire(x, y):
        return names.setdefault(tuple(sorted((x, y))), len(names)+1)
    tiles = []
    for i in range(k):
        left, center, right = ('L', i), ('C', i), ('R', i)
        u, v = wire(left, center), wire(center, right)
        middle = wire(center, ('C', (i+k//2) % k))
        if k == 2:
            outside = (('L', 1-i), ('R', 1-i))
            a, b = (wire(left, end) for end in outside)
            d, e = (wire(right, end) for end in outside)
        else:
            a, b = (wire(left, ('L', (i+j) % k)) for j in (-1, 1))
            d, e = (wire(right, ('R', (i+j) % k)) for j in (-3, 3))
        tiles.append(((a,b,u), (u,middle,v), (v,d,e)))
    incidences = Counter(site for tile in tiles for scope in tile for site in scope)
    assert len(incidences) == 9*k//2 and set(incidences.values()) == {2}
    owners = defaultdict(list)
    for i, tile in enumerate(tiles):
        for role, scope in enumerate(tile):
            for site in scope:
                owners[site].append((i, role))
    neighbors = defaultdict(set)
    contracted = Counter()
    for x, y in owners.values():
        assert y not in neighbors[x] and x != y
        neighbors[x].add(y)
        neighbors[y].add(x)
        if x[0] != y[0]:
            contracted[tuple(sorted((x[0], y[0])))] += 1
    reachable = {(0, 1)}
    while True:
        larger = reachable.union(*(neighbors[x] for x in reachable))
        if larger == reachable:
            break
        reachable = larger
    assert len(reachable) == 3*k and all(len(ns) == 3 for ns in neighbors.values())
    assert all(not neighbors[x] & neighbors[y] for x, ns in neighbors.items() for y in ns)
    for i in range(k):
        assert {x for x in neighbors[i, 1] if x[1] != 1} == {(i, 0), (i, 2)}
    if k == 2:
        assert list(contracted.values()) == [5]
    else:
        assert len(contracted) == 5*k//2 and set(contracted.values()) == {1}
        assert all((i-j) % 2 for i, j in contracted)
    return tiles


def clauses_for(tiles, masks, power=1, uniform=False, switches=()):
    rows = []
    for tile in tiles:
        for scope, forbidden in zip(tile, masks, strict=True):
            indices = list(forbidden)*power
            if uniform:
                indices.extend(list(range(8))*len(forbidden))
            for mask in indices:
                row = tuple(-v if ((mask >> (2-j)) & 1) ^ (v in switches) else v
                            for j, v in enumerate(scope))
                rows.append(row)
    return rows, [tile[1] for tile in tiles]


def native_total(rows, decorated, pins):
    """Sum over all named truth assignments using the actual signed rows."""
    hs = thermal_table(decorated, COLD)
    denominator = max(h.denominator for h in hs)
    integers = [int(h*denominator) for h in hs]
    sites = sorted({abs(v) for row in rows for v in row} - pins.keys())
    histogram = Counter()
    for bits in product(BITS, repeat=len(sites)):
        word = pins | dict(zip(sites, bits))
        profile = Counter(sum(word[abs(v)] ^ (v < 0) for v in row) for row in rows)
        histogram[tuple(profile[j] for j in range(4))] += 1
    total = sum(multiplicity * prod(x**k for x, k in zip(integers, counts))
                for counts, multiplicity in histogram.items())
    return F(total << (len(rows)+1), denominator**len(rows))


def check_tree(law):
    checked = 0
    for path, leaves in zip(law.paths, law.trees, strict=True):
        free = [v for v in path.internal if v not in law.pins]
        for bits in product(BITS, repeat=len(path.external)):
            exterior = law.pins | dict(zip(path.external, bits))
            assigned = Counter()
            for inner in product(BITS, repeat=len(free)):
                word = exterior | dict(zip(free, inner))
                eligible = [leaf for leaf, (setting, _) in enumerate(leaves)
                            if all(word[v] == bit for v, bit in setting)]
                assert len(eligible) == 1
                weight = 1
                for scope in path.scopes:
                    index = sum(word[v] << (2-i) for i,v in enumerate(scope))
                    weight *= law.signatures[scope][index]
                assigned[eligible[0]] += weight
                checked += 1
            assert all(table[bits] == assigned[j] for j, (_, table) in enumerate(leaves))
            assert sum(assigned.values()) == path.table[bits]
    return checked


def full_check(law, rows, rng):
    expected = native_total(rows, law.decorated, law.pins)
    exterior = sorted(set.union(set(), *(set(p.external) for p in law.paths)))
    total = 0
    factors = [law.good_tables + law.sector_factors(j) for j in range(law.sectors)]
    for bits in product(BITS, repeat=len(exterior)):
        word = dict(zip(exterior, bits))
        target = prod(p.table[tuple(word[v] for v in p.external)] for p in law.paths)
        reconstructed = sum(prod(t[tuple(word[v] for v in scope)] for scope,t in tables)
                            for tables in factors)
        assert target == reconstructed
        total += target
    assert total * law.full_scale() == expected
    assert law.relative_partition(F(1, 8), F(1, 10), rng) == expected
    sample = law.sample_exact(rng)
    _, last, blocks = print_native(rows, law.decorated)
    assert set(sample) == set(range(1, last+1)) and all(sample[v] == b for v, b in law.pins.items())
    original = direct_loss(rows, sample)
    printed = sum(direct_loss(block, sample) for block in blocks)
    assert printed >= original
    return 1 << len(exterior), last, sum(map(len, blocks))


def controls():
    rng = Random(83147)
    counts = Counter()
    tiles = tile_layout(1)
    for decorated, power in product(BITS, (1, 9)):
        rows, centers = clauses_for(tiles, FIRST, power)
        model = AdaptivePathWinding(rows, decorated, centers=centers)
        assert model.sectors == (4 if power == 9 and not decorated else 3)
        counts['first_fixture_terms'] += check_tree(model)
        rows, centers = clauses_for(tiles, MATCHED, power, uniform=(power == 1))
        for pins, desired in (({},3), ({3:0},1), ({5:0},1), ({3:1},2), ({5:1},2),
                              ({3:1,5:0},1), ({2:1,4:0,6:0},1)):
            model = AdaptivePathWinding(rows, decorated, pins, centers=centers)
            assert model.sectors == desired
            counts['matched_leaf_terms'] += check_tree(model)
            if not pins or (pins == {3:1} and power == 1):
                entries, names, native_rows = full_check(model, rows, rng)
                counts['native_partitions'] += 1
                counts['sector_sum_words'] += entries
                counts['sampled_named_bits'] += names
                counts['scored_printed_rows'] += native_rows
    for k in (2, 14):
        tiles = tile_layout(k)
        names = {v for tile in tiles for scope in tile for v in scope}
        switches = {v for v in names if v % 3 == 0}
        for decorated, far in product(BITS, repeat=2):
            rows, centers = clauses_for(tiles, MATCHED, 1 if far else 9, uniform=bool(far), switches=switches)
            rows = [tuple(rng.sample(row, 3)) for row in rng.sample(rows, len(rows))]
            model = AdaptivePathWinding(rows, decorated, centers=centers)
            assert len(rows) == 63*k and model.sectors == 3**k
            assert all(sorted(len(s) for s,_ in leaves) == [1,2,2] for leaves in model.trees)
            planted = {v: int(v not in switches) for v in names}
            assert direct_loss(rows, planted) == 7*k*far
            counts['amplifier_tiles'] += k
            if k == 2:
                counts['amplifier_terms'] += check_tree(model)
                static_sectors = prod(1 << len(fewest_interior_pins(p, {})[0]) for p in model.paths)
                assert static_sectors == 4**k
                counts['static_sector_comparisons'] += 1
                entries, size, native_rows = full_check(model, rows, rng)
                counts['native_partitions'] += 1
                counts['sector_sum_words'] += entries
                counts['sampled_named_bits'] += size
                counts['scored_printed_rows'] += native_rows
                # Each pinned interior independently leaves one or two sectors.
                sites = [tile[0][2] for tile in tiles]
                for indices in product(BITS, repeat=2):
                    pins = {v: b^(v in switches) for v, b in zip(sites, indices)}
                    pinned = AdaptivePathWinding(rows, decorated, pins, centers=centers)
                    assert pinned.sectors == prod(1+b for b in indices)
                    counts['mixed_pinned_covers'] += 1
            counts['max_sectors'] = max(counts['max_sectors'], model.sectors)
    return dict(counts)


if __name__ == '__main__':
    print('Strict product comparisons and exhaustive tie-preserving label scores', cost_order(), flush=True)
    print('Product-minimal integral matchings and equal-cost pairs of covers', matching_controls(), flush=True)
    print('Native adaptive paths, connected amplifiers and pinned controls', controls(), flush=True)
