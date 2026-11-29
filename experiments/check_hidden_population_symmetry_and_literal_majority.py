"""Independently test hidden-symmetry inequalities and discrepancy on literal sparse clone prints."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, sqrt
from random import Random

from hidden_population_symmetry_and_literal_majority import (
    certified_minimum, connecting_matchings, estimate_numbered_majority, floor_power, hidden_class_pass,
    lazy_torus_neighbors, majority_result, mean_independent_representatives, prefix_profile, promised_pass,
    promised_row_estimate, random_matchings, size_certifies_bound, sparse_clone_print, walk_matchings,
)
from native_reprint_of_robust_matching_losses import excess, raw_parity_rows
from preparing_biased_sections_through_random_cluster_bonds import coefficients
from robust_matching_repairs_on_four_row_lifts import RobustMatchingLift
from signed_population_classes_on_robust_row_inputs import loss


def slice_controls():
    rng = Random(958)
    sums = extract = 0
    worst = 0
    for n in range(3, 9):
        sites = tuple(range(n))
        for _ in range(8):
            table = {s: rng.randint(-4, 4) for k in range(1, 4) for s in combinations(sites, k)}
            def polynomial(spins):
                return sum(a*((-1)**sum(spins[i] for i in s)) for s, a in table.items())
            words = list(product((0, 1), repeat=n))
            sup = max(abs(polynomial(w)) for w in words)
            radii = [sqrt(sum(a*a for s, a in table.items() if i in s)) for i in sites]
            assert sum(radii) <= 216*sup
            worst = max(worst, sum(radii)/sup)
            for _ in range(12):
                u = {i for i in sites if rng.randrange(2)}
                w = rng.choice(words)
                sections = [sum(a*(-1)**sum(w[i] for i in s) for s, a in table.items() if set(s)&u == {j}) for j in u]
                assert sum(map(abs, sections)) <= 3*sup
                extract += 1
            sums += 1
    return sums, extract, worst


def exact_promise(clauses, groups, gauges):
    names = sorted(v for group in groups for v in group)
    words = [dict(zip(names, bits)) for bits in product((0, 1), repeat=len(names))]
    costs = [loss(clauses, w) for w in words]
    cells = defaultdict(list)
    for i, w in enumerate(words):
        population = tuple(sum(w[v]^gauges[v] for v in group) for group in groups)
        cells[population].append(i)
    bar = [F(0)]*len(words)
    for indices in cells.values():
        avg = F(sum(costs[i] for i in indices), len(indices))
        for i in indices:
            bar[i] = avg
    return words, costs, bar, max(abs(v-w) for v, w in zip(costs, bar))


def profile_controls():
    rng = Random(857)
    profiles = values = 0
    for n in (4, 6, 8):
        sites = list(range(1, n+1))
        groups = (sites[:n//2], sites[n//2:])
        for _ in range(9):
            rows = [tuple(v*rng.choice((-1, 1)) for v in rng.sample(sites, 3)) for _ in range(3*n)]
            masks = {v: rng.randrange(2) for v in sites}
            words, costs, bar, error = exact_promise(rows, groups, masks)
            lower, candidate = certified_minimum(rows, n//2, error)
            assert lower <= min(costs) <= candidate.loss
            degree = Counter(abs(v) for row in rows for v in row)
            order = sorted(degree, key=lambda v: (-degree[v], v))
            for h, contained, touch, cubics in prefix_profile(rows):
                prefix = set(order[:h])
                assert contained == sum(all(abs(v) in prefix for v in row) for row in rows)
                observed = [(k, a) for k, a in coefficients(rows).items() if any(i not in prefix for i in k)]
                assert touch == sum(abs(a) for k, a in observed if len(k) >= 2)
                assert cubics == sum(abs(a) for k, a in observed if len(k) == 3)
                oscillation = F(2*error+F(3*h*len(rows), n//2)) if h else 0
                assert candidate.loss-min(costs) <= oscillation+F(touch, 4)
                assert candidate.cubic_mass <= cubics+8*(min(costs)+oscillation)
                lookup = defaultdict(list)
                for word, cost in zip(words, costs):
                    lookup[tuple(word[i] for i in sites if i not in prefix)].append(cost)
                assert all(max(v)-min(v) <= oscillation for v in lookup.values())
                profiles += 1
            values += len(words)
    return profiles, values


def exact_box_error(size, addresses):
    """Optimize the third set after enumerating the first two; exponential in size for this check only."""
    weights = Counter(addresses)
    total = sum(weights.values())
    assert all(sum(w for key, w in weights.items() if key[j] == i)*size == total
               for j in range(3) for i in range(size))
    best = 0
    for a, b in product(range(1 << size), repeat=2):
        marg = a.bit_count()*b.bit_count()*total
        by_third = [-marg]*size
        for (i, j, k), value in weights.items():
            if (a >> i) & (b >> j) & 1:
                by_third[k] += size**3*value
        best = max(best, sum(max(0, x) for x in by_third), -sum(min(0, x) for x in by_third))
    return F(best, total*size**3)


def replication_controls():
    rng = Random(524)
    records = []
    base = [(1, 2, 3)]+[(1, -2, -3), (-1, 2, -3), (-1, -2, 3)]*2
    for size, rounds in ((2, 1), (3, 2), (4, 4), (5, 8), (5, 32), (6, 16)):
        addresses = list(random_matchings(size, rounds, rng))
        rows = tuple(sparse_clone_print(base, size, addresses))
        result = majority_result(rows)
        assert all(b == 0 for b in result.word.values()) and 7*result.loss == len(rows)
        assert result.cubic_mass == len(rows) and loss(rows, dict.fromkeys(result.word, 1)) == 0
        error = exact_box_error(size, addresses)
        for _ in range(40):
            bits = {v: [rng.randrange(2) for _ in range(size)] for v in (1, 2, 3)}
            word = {(v-1)*size+i+1: b for v, group in bits.items() for i, b in enumerate(group)}
            bar = mean_independent_representatives(base, bits)*len(addresses)
            assert abs(loss(rows, word)-bar) <= error*len(rows)
        records.append((size, rounds, str(error), len(rows), result.loss))
    return records


def deterministic_controls():
    records = []
    for side, depth in ((1, 2), (2, 1), (2, 2)):
        size = side**2
        for i in range(size):
            assert len(list(lazy_torus_neighbors(side, i))) == 16
        pattern = list(walk_matchings(side, depth))
        assert len(pattern) == size*16**(2*depth)
        records.append((side, depth, len(pattern), str(exact_box_error(size, pattern))))
    return records


def size_controls():
    checks = 0
    for m in range(1, 35):
        for p, q in product(range(7), range(1, 6)):
            ans = floor_power(m, F(p, q))
            assert ans**q <= m**p < (ans+1)**q
            checks += 1
    large = 1 << 240
    for estimate in (False, True):
        assert size_certifies_bound(large, F(3, 4), F(1, 3), 1, estimate=estimate)
        assert not size_certifies_bound(7, F(3, 4), F(1, 3), 1, estimate=estimate)
    for size in range(1, 12):
        adjacency = defaultdict(set)
        rows = sparse_clone_print([(1, 2, 3), (2, 4, 3)], size, connecting_matchings(size))
        for row in rows:
            for v in row:
                adjacency[v].update(row)
        seen, pending = {1}, [1]
        while pending:
            fresh = adjacency[pending.pop()]-seen
            seen.update(fresh)
            pending.extend(fresh)
        assert len(seen) == 4*size
    return checks, 4, 11


def literal_controls():
    raw = hits = 0
    for source in ([(-1, -2, -3)], [(1, 2, 3), (-1, 2, -3)],
                   [(1, 2, 3), (-1, -2, -3), (-1, 2, 4)]):
        lift = RobustMatchingLift(source, 13)
        center, parsed, result = estimate_numbered_majority(raw_parity_rows(lift))
        rebuilt = RobustMatchingLift(parsed, 13)
        assert excess(lift, rebuilt.encode(result.word)) == 2*result.loss
        good = hidden_class_pass(parsed, deterministic=True)
        assert good is not None and 16*excess(lift, rebuilt.encode(good)) < 3*len(parsed)
        assert center > F(4*len(lift.gates)+2*result.loss, 4*len(lift.base))
        final, recovered, word = promised_row_estimate(raw_parity_rows(lift), F(3, 4), F(1, 3), 1)
        assert set(word) == set(result.word) and final <= center
        assert 32*loss(recovered, promised_pass(recovered, F(2, 5), F(1, 2), 1)) < 3*len(parsed)
        raw += 4*len(lift.base)
        hits += 1
    # The high-degree selector is gauged within a full class. The pure linear terms are printed using two free pads.
    for size in (8, 16, 32, 64):
        source = []
        for i, j in product(range(size), repeat=2):
            h = 1 if ((i & j).bit_count() % 2) == 0 else -1
            source.append((h, size+1+i, 2*size+1+j))
        for h in range(1, size+1):
            for a, b in product((-1, 1), repeat=2):
                source.append((h, a*(size+1), b*(2*size+1)))
        candidate = majority_result(source)
        assert candidate.cubic_mass == size**2
        assert candidate.loss == 0 and len(candidate.word) == 3*size
        hits += 1
    return raw, hits


if __name__ == "__main__":
    print("Coefficient slices and signed linear extractions", slice_controls())
    print("Exact high-site profiles and original gauge words", profile_controls())
    print("Sparse matching box discrepancies and majority losses", replication_controls())
    print("Literal lazy-walk triples and exact discrepancies", deterministic_controls())
    print("Integer power bounds, size cutoffs and connected lifts", size_controls())
    print("Numbered physical rows and checked witnesses", literal_controls())
